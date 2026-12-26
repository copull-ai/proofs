/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Check an infeasibility report from integer inequalities alone. This
 * translation unit links without either the solver or the flight gate.
 */
#include "gfold_abort_gate.h"

#if GFOLD_N != 32
#error The endpoint constants require 32 intervals.
#endif

#define RADIX INT64_C(268435456)
#define WITNESS_LIMIT INT64_C(20000000000000000)

typedef struct {
    int64_t x, y, z;
} Vector;

typedef struct {
    int64_t low, mid, high;
} Difference;

static int valid(const GFoldProblem *p)
{
    int i;
    for (i = 0; i < 3; ++i) {
        if (p->r0[i] < -GFOLD_MAX_POSITION || p->r0[i] > GFOLD_MAX_POSITION ||
            p->v0[i] < -GFOLD_MAX_VELOCITY || p->v0[i] > GFOLD_MAX_VELOCITY) {
            return 0;
        }
    }
    return p->z_dry >= -GFOLD_MAX_LOG && p->z0 <= GFOLD_MAX_LOG &&
           p->z_dry <= p->z0 && p->z0 - p->z_dry <= GFOLD_MAX_BURN &&
           p->g0 > 0 && p->g0 <= GFOLD_MAX_GRAVITY &&
           p->amin > 0 && p->amin <= p->amax && p->amax <= GFOLD_MAX_LIMIT &&
           p->p_gs > 0 && p->p_gs <= GFOLD_MAX_RATIO &&
           p->q_gs > 0 && p->q_gs <= GFOLD_MAX_RATIO &&
           p->p_tilt > 0 && p->p_tilt < p->q_tilt && p->q_tilt <= GFOLD_MAX_RATIO;
}

/* Signed coefficients of x^2 at radix 2^28. Each digit of x has
 * magnitude below the radix, even for the largest accepted witness.
 */
static void accumulate(Difference *d, int64_t x, int sign)
{
    const int64_t a = x / RADIX;
    const int64_t b = x % RADIX;
    d->low += sign * b * b;
    d->mid += 2 * sign * a * b;
    d->high += sign * a * a;
}

static int64_t carry(int64_t x)
{
    return x / RADIX - (x % RADIX < 0);
}

/* Compare length(v) with t, returning -1, 0 or 1. Subtract the squares
 * digit by digit, carrying with floor division. Each coefficient of the
 * four-term difference has magnitude below 2^59 before the carries.
 */
static int compare(Vector v, int64_t t)
{
    Difference d;
    d.low = 0;
    d.mid = 0;
    d.high = 0;
    if (t < 0) {
        return 1;
    }
    accumulate(&d, v.x, 1);
    accumulate(&d, v.y, 1);
    accumulate(&d, v.z, 1);
    accumulate(&d, t, -1);
    d.mid += carry(d.low);
    d.high += carry(d.mid);
    if (d.high < 0) {
        return -1;
    }
    return d.high > 0 || d.mid % RADIX != 0 || d.low % RADIX != 0;
}

static uint32_t verify_ceiling(const GFoldSolverReport *r, uint32_t reason,
                               Vector v, int64_t bound)
{
    if (r->reason != reason) {
        return GFOLD_ABORT_GATE_REASON;
    }
    if (r->bound != bound) {
        return GFOLD_ABORT_GATE_BOUND;
    }
    if (compare(v, r->witness) > 0 || compare(v, r->witness - 1) <= 0) {
        return GFOLD_ABORT_GATE_WITNESS;
    }
    return GFOLD_ABORT_GATE_OK;
}

/* The tilt witness divided by p_tilt equals the larger of the rounded
 * down impulse norm and the minimum impulse implied by the lower limit.
 */
static uint32_t verify_tilt(const GFoldProblem *p, const GFoldSolverReport *r,
                            Vector impulse, int64_t minimum)
{
    const int64_t t = r->witness / p->p_tilt;
    if (r->reason != GFOLD_ABORT_TILT) {
        return GFOLD_ABORT_GATE_REASON;
    }
    if (r->bound != p->q_tilt * impulse.z) {
        return GFOLD_ABORT_GATE_BOUND;
    }
    if (r->witness % p->p_tilt || t < minimum || compare(impulse, t + 1) >= 0 ||
        (t > minimum && compare(impulse, t) < 0)) {
        return GFOLD_ABORT_GATE_WITNESS;
    }
    return GFOLD_ABORT_GATE_OK;
}

static uint32_t first_failure(const GFoldProblem *p, const GFoldSolverReport *r)
{
    const int64_t dry = p->z0 - p->z_dry;
    const int64_t base = 32 * p->amax;
    const int64_t extra = base * dry;
    const int64_t upper = base + extra / GFOLD_Z + (extra % GFOLD_Z != 0);
    const int64_t cap = dry < upper ? dry : upper;
    const int64_t need = 32 * p->amin;
    const int64_t height = p->p_gs * p->r0[2];
    const Vector start = {p->q_gs * p->r0[0], p->q_gs * p->r0[1], 0};
    const Vector impulse = {-p->v0[0], -p->v0[1], 160 * p->g0 - p->v0[2]};
    const Vector moment = {p->r0[0] + 160 * p->v0[0], p->r0[1] + 160 * p->v0[1],
                           p->r0[2] + 160 * p->v0[2]};
    if (compare(start, height) > 0) {
        return verify_ceiling(r, GFOLD_ABORT_INITIAL, start, height);
    }
    if (need > cap) {
        if (r->reason != GFOLD_ABORT_MIN_BURN) {
            return GFOLD_ABORT_GATE_REASON;
        }
        if (r->bound != cap) {
            return GFOLD_ABORT_GATE_BOUND;
        }
        return r->witness == need ? GFOLD_ABORT_GATE_OK : GFOLD_ABORT_GATE_WITNESS;
    }
    if (compare(impulse, 5 * cap) > 0) {
        return verify_ceiling(r, GFOLD_ABORT_IMPULSE, impulse, 5 * cap);
    }
    if (compare(moment, 775 * cap) > 0) {
        return verify_ceiling(r, GFOLD_ABORT_MOMENT, moment, 775 * cap);
    }
    return verify_tilt(p, r, impulse, 5 * need);
}

uint32_t gfold_abort_gate(const GFoldProblem *problem, uint32_t status,
                          const GFoldSolverReport *report)
{
    if (!problem || !report) {
        return GFOLD_ABORT_GATE_NULL;
    }
    if (status != GFOLD_INFEASIBLE) {
        return GFOLD_ABORT_GATE_STATUS;
    }
    if (!valid(problem)) {
        return GFOLD_ABORT_GATE_INPUT;
    }
    if (report->iterations || report->seed_gate != GFOLD_NOT_CHECKED ||
        report->last_gate != GFOLD_NOT_CHECKED || report->selected != GFOLD_NOT_CHECKED) {
        return GFOLD_ABORT_GATE_REPORT;
    }
    if (report->reason < GFOLD_ABORT_INITIAL || report->reason > GFOLD_ABORT_TILT) {
        return GFOLD_ABORT_GATE_REASON;
    }
    if (report->witness < 0 || report->witness > WITNESS_LIMIT ||
        report->witness <= report->bound) {
        return GFOLD_ABORT_GATE_WITNESS;
    }
    return first_failure(problem, report);
}

