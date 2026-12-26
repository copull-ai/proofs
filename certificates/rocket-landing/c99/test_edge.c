/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Public API comparison, replay, and rejected mutations. */
#include "gfold_moment.h"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    uint32_t checks, old_count, new_count, faults, errors;
} Results;

static void verify(Results *r, int ok, const char *label)
{
    ++r->checks;
    if (!ok) {
        ++r->errors;
        if (r->errors <= 5u) {
            printf("Check %" PRIu32 " failed at %s\n",r->checks,label);
        }
    }
}

static int equal(const GFoldAffinePacket *a, const GFoldAffinePacket *b)
{
    int j, k;
    for (j = 0; j < 3; ++j) {
        if (a->base.d[j] != b->base.d[j] ||
            a->direction.left[j] != b->direction.left[j] ||
            a->direction.right[j] != b->direction.right[j]) {
            return 0;
        }
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (a->base.sigma[k] != b->base.sigma[k]) {
            return 0;
        }
        for (j = 0; j < 3; ++j) {
            if (a->base.u[k][j] != b->base.u[k][j]) {
                return 0;
            }
        }
    }
    return 1;
}

static int64_t *field(GFoldAffinePacket *x, int i)
{
    if (i < 96) {
        return &x->base.u[i / 3][i % 3];
    }
    if (i < 128) {
        return &x->base.sigma[i - 96];
    }
    if (i < 131) {
        return &x->base.d[i - 128];
    }
    return i < 134 ? &x->direction.left[i - 131] : &x->direction.right[i - 134];
}

/* Each changed value is outside the protocol range. One changed copy
 * should lose the vote. Two changed copies must fail the recheck.
 */
static void mutations(Results *r, const GFoldProblem *p, const GFoldAffinePacket *x)
{
    int i, j;
    for (i = 0; i < 137; ++i) {
        for (j = 0; j < 2; ++j) {
            GFoldAffinePacket y = *x;
            uint32_t lane = GFOLD_NO_LANE;
            *field(&y,i) = j ? INT64_MAX : INT64_MIN;
            verify(r,gfold_flight_vote_affine_continuous(p,&y,x,x,&lane) == GFOLD_OK &&
                     lane == 1u,"single changed lane");
            verify(r,gfold_flight_vote_affine_continuous(p,&y,&y,x,&lane) != GFOLD_OK &&
                     lane == GFOLD_NO_LANE,"two changed lanes");
            ++r->faults;
        }
    }
}

static void rejected(Results *r, const GFoldProblem *p)
{
    const GFoldAffinePacket zero = {0};
    GFoldAffinePacket x;
    int i;
    for (i = 0; i < 137; ++i) {
        *field(&x,i) = INT64_MAX;
    }
    verify(r,gfold_edge_recover(p,&x) ==
           (p ? GFOLD_MOMENT_UNRESOLVED : GFOLD_MOMENT_NULL) &&
           equal(&x,&zero),"cleared output");
}

static void failures(Results *r)
{
    GFoldProblem p;
    int i, j;
    gfold_default_problem(&p);
    rejected(r,NULL);
    verify(r,gfold_edge_recover(&p,NULL) == GFOLD_MOMENT_NULL,"null output");
    p.v0[1] = 24024000;
    for (i = 0; i < 15; ++i) {
        for (j = 0; j < 2; ++j) {
            GFoldProblem q = p;
            int64_t *v[15] = {q.r0, q.r0 + 1, q.r0 + 2, q.v0, q.v0 + 1,
                              q.v0 + 2, &q.z0, &q.z_dry, &q.g0, &q.amin,
                              &q.amax, &q.p_gs, &q.q_gs, &q.p_tilt, &q.q_tilt};
            *v[i] = j ? INT64_MAX : INT64_MIN;
            rejected(r,&q);
        }
    }
    p.v0[1]++;
    rejected(r,&p);
    p.v0[1] += 4;
    rejected(r,&p);
    p.v0[1] -= 5;
    p.z_dry = -200 * GFOLD_S;
    rejected(r,&p);
}

static void boundary(Results *r, const GFoldProblem *p, const GFoldAffinePacket *x)
{
    int k, j;
    int64_t sum = 0, dual = 0;
    for (k = 0; k < GFOLD_N; ++k) {
        sum += x->base.sigma[k];
        for (j = 0; j < 3; ++j) {
            dual += ((31 - k) * x->direction.left[j] + k * x->direction.right[j])
                    * x->base.u[k][j];
        }
    }
    verify(r,sum == 374283127 && dual == INT64_C(11601616861888000) &&
           31 * GFOLD_S * sum - dual == INT64_C(1160075112000),"edge objective");
    verify(r,gfold_flight_gate_continuous(p,&x->base) == GFOLD_GAP,
           "constant comparison");
    mutations(r,p,x);
}

static void sweep(Results *r)
{
    const GFoldAffinePacket zero = {0};
    GFoldProblem p;
    int t;
    gfold_default_problem(&p);
    for (t = -7000; t <= 7000; ++t) {
        const int magnitude = t < 0 ? -t : t;
        GFoldAffinePacket a, b;
        uint32_t before, after;
        p.v0[1] = 4000 * t;
        before = gfold_moment_recover(&p,&a);
        after = gfold_edge_recover(&p,&b);
        if (before == GFOLD_MOMENT_FOUND) {
            ++r->old_count;
            verify(r,magnitude <= 6005 && equal(&a,&b),"original packet unchanged");
        } else {
            verify(r,magnitude > 6005 && before == GFOLD_MOMENT_UNRESOLVED &&
                   equal(&a,&zero),"original unavailable");
        }
        if (after == GFOLD_MOMENT_FOUND) {
            ++r->new_count;
            verify(r,magnitude <= 6006 &&
                   gfold_flight_gate_affine_continuous(&p,&b.base,&b.direction) == GFOLD_OK,
                   "full interval replay");
            if (magnitude == 6006) {
                boundary(r,&p,&b);
            }
        } else {
            verify(r,magnitude > 6006 && after == GFOLD_MOMENT_UNRESOLVED &&
                   equal(&b,&zero),"recorded undecided samples");
        }
    }
}

int main(void)
{
    Results r = {0, 0, 0, 0, 0};
    failures(&r);
    sweep(&r);
    verify(&r,r.old_count == 12011 && r.new_count == 12013 && r.faults == 548,
           "expected counts");
    printf("Accepted before %" PRIu32 ", after %" PRIu32 ", changed packets %" PRIu32 "\n",
           r.old_count,r.new_count,r.faults);
    printf("Edge search completed with %" PRIu32 " checks, %" PRIu32 " failures.\n",
           r.checks,r.errors);
    return r.errors != 0 || ferror(stdout);
}
