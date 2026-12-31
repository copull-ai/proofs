/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Finite verification of discrete powered-descent certificates.
 * The header fixes all scales. The time step is 5/4 seconds.
 */
#include "gfold_flight_gate.h"

typedef struct {
    uint64_t hi, lo;
} Wide;

typedef struct {
    int64_t r[3], v[3];
    int64_t fuel, dual;
} Flight;

static int within(int64_t x, int64_t limit)
{
    return -limit <= x && x <= limit;
}

static int vector_within(const int64_t x[3], int64_t limit)
{
    return within(x[0],limit) && within(x[1],limit) && within(x[2],limit);
}

/* Call only after checking all three magnitudes through 25 S. */
static int64_t norm2(const int64_t x[3])
{
    return x[0]*x[0] + x[1]*x[1] + x[2]*x[2];
}

/* |v| < 2^55, so twice the cross product fits in one word.
 * The low word uses unsigned arithmetic modulo 2^64. */
static Wide position_square(int64_t v)
{
    uint64_t x = (uint64_t)(v < 0 ? -v : v);
    uint64_t a = x >> 32;
    uint64_t b = x & UINT64_C(4294967295);
    uint64_t cross = 2u*a*b;
    uint64_t low = b*b;
    Wide w;
    w.lo = low + (cross << 32);
    w.hi = a*a + (cross >> 32) + (uint64_t)(w.lo < low);
    return w;
}

static uint32_t position_check(const GFoldProblem *p, const int64_t r[3])
{
    Wide x, y, z, sum;
    if (r[2] < 0) return GFOLD_GROUND;
    x = position_square(r[0] * p->q_gs);
    y = position_square(r[1] * p->q_gs);
    z = position_square(r[2] * p->p_gs);
    sum.lo = x.lo + y.lo;
    sum.hi = x.hi + y.hi + (uint64_t)(sum.lo < x.lo);
    if (sum.hi > z.hi || (sum.hi == z.hi && sum.lo > z.lo)) return GFOLD_GLIDE;
    return GFOLD_OK;
}

static uint32_t initial_check(const GFoldProblem *p, const GFoldCertificate *c)
{
    if (!vector_within(p->r0,GFOLD_MAX_POSITION) ||
        !vector_within(p->v0,GFOLD_MAX_VELOCITY)) return GFOLD_STATE_RANGE;
    if (!within(p->z0,GFOLD_MAX_LOG) || !within(p->z_dry,GFOLD_MAX_LOG) ||
        p->z_dry > p->z0 || p->z0 - p->z_dry > GFOLD_MAX_BURN) return GFOLD_LOG_RANGE;
    if (p->g0 <= 0 || p->g0 > GFOLD_MAX_GRAVITY ||
        p->amin <= 0 || p->amin > p->amax || p->amax > GFOLD_MAX_LIMIT)
        return GFOLD_PARAMETER_RANGE;
    if (p->p_gs <= 0 || p->p_gs > GFOLD_MAX_RATIO ||
        p->q_gs <= 0 || p->q_gs > GFOLD_MAX_RATIO ||
        p->p_tilt <= 0 || p->p_tilt >= p->q_tilt || p->q_tilt > GFOLD_MAX_RATIO)
        return GFOLD_RATIO_RANGE;
    if (!vector_within(c->d,GFOLD_S)) return GFOLD_DUAL_RANGE;
    if (norm2(c->d) > GFOLD_S*GFOLD_S) return GFOLD_DUAL_BALL;
    return position_check(p,p->r0);
}

/* Enclose 100 times the mass ratio over the entire burn range.
 * Equal endpoints recover the original left-endpoint comparison.
 */
static int64_t lower_factor(int64_t burn)
{
    if (burn <= 150*GFOLD_S) return 93;
    if (burn <= 300*GFOLD_S) return 88;
    if (burn <= 450*GFOLD_S) return 82;
    return 77;
}

static int64_t upper_factor(int64_t burn)
{
    if (burn <= 150*GFOLD_S) return 100;
    if (burn <= 300*GFOLD_S) return 94;
    if (burn <= 450*GFOLD_S) return 89;
    return 83;
}

static uint32_t force_check(const GFoldProblem *p, int64_t first, int64_t last,
                            int64_t energy)
{
    const int64_t lower = lower_factor(last);
    const int64_t upper = upper_factor(first);
    if (lower*lower*energy < 10000*p->amin*p->amin) return GFOLD_FORCE_MIN;
    if (upper*upper*energy > 10000*p->amax*p->amax) return GFOLD_FORCE_MAX;
    return GFOLD_OK;
}

static uint32_t control_check(const GFoldProblem *p, int64_t fuel,
                              const int64_t u[3], int64_t sigma)
{
    int64_t energy, mass;
    if (!vector_within(u,GFOLD_MAX_CONTROL)) return GFOLD_CONTROL_RANGE;
    if (sigma <= 0 || sigma > GFOLD_MAX_CONTROL) return GFOLD_SIGMA_RANGE;
    energy = norm2(u);
    if (energy > sigma*sigma) return GFOLD_CONE;
    if (energy <= (sigma-1)*(sigma-1)) return GFOLD_SLACK;
    if (p->q_tilt*u[2] < p->p_tilt*sigma) return GFOLD_TILT;
    mass = GFOLD_Z + fuel;
    if (sigma*GFOLD_Z < p->amin*mass) return GFOLD_LINEAR_MIN;
    if (sigma*GFOLD_Z > p->amax*mass) return GFOLD_LINEAR_MAX;
    return force_check(p,fuel,fuel,energy);
}

/* Exact integration in the declared integer scales. */
static void advance(Flight *f, const GFoldProblem *p, const GFoldCertificate *c, int k)
{
    int i;
    for (i = 0; i < 3; ++i) {
        int64_t a = c->u[k][i] - (i == 2 ? p->g0 : 0);
        f->r[i] += 10*f->v[i] + 25*a;
        f->v[i] += 5*a;
        f->dual += c->d[i]*c->u[k][i];
    }
    f->fuel += c->sigma[k];
}

/* The estimate from duality is compared to the unweighted sum of slacks.
 * Multiplying both by the positive time step preserves the ratio. */
static uint32_t terminal_check(const Flight *f)
{
    int64_t primal = GFOLD_S*f->fuel;
    if (!vector_within(f->r,0)) return GFOLD_TERMINAL_POSITION;
    if (!vector_within(f->v,0)) return GFOLD_TERMINAL_VELOCITY;
    if (f->dual <= 0 || f->dual > primal) return GFOLD_DUAL_SIGN;
    if (10000*(primal - f->dual) >= f->dual) return GFOLD_GAP;
    return GFOLD_OK;
}

static void initial_state(Flight *f, const GFoldProblem *p)
{
    int i;
    for (i = 0; i < 3; ++i) {
        f->r[i] = p->r0[i];
        f->v[i] = p->v0[i];
    }
    f->fuel = 0;
    f->dual = 0;
}

uint32_t gfold_flight_gate(const GFoldProblem *problem, const GFoldCertificate *cert)
{
    Flight f;
    uint32_t status;
    int k;
    if (!problem || !cert) return GFOLD_NULL;
    status = initial_check(problem,cert);
    if (status != GFOLD_OK) return status;
    initial_state(&f,problem);
    for (k = 0; k < GFOLD_N; ++k) {
        status = control_check(problem,f.fuel,cert->u[k],cert->sigma[k]);
        if (status != GFOLD_OK) return status;
        advance(&f,problem,cert,k);
        if (f.fuel > problem->z0 - problem->z_dry) return GFOLD_DRY;
        status = position_check(problem,f.r);
        if (status != GFOLD_OK) return status;
    }
    return terminal_check(&f);
}

/* Fieldwise equality avoids reading padding and requires no byte order. */
static int match(const GFoldCertificate *a, const GFoldCertificate *b)
{
    int k, i, same = 1;
    if (!a || !b) return 0;
    for (i = 0; i < 3; ++i) same &= a->d[i] == b->d[i];
    for (k = 0; k < GFOLD_N; ++k) {
        same &= a->sigma[k] == b->sigma[k];
        for (i = 0; i < 3; ++i) same &= a->u[k][i] == b->u[k][i];
    }
    return same;
}

uint32_t gfold_flight_vote(const GFoldProblem *problem, const GFoldCertificate *a,
                           const GFoldCertificate *b, const GFoldCertificate *c,
                           uint32_t *chosen)
{
    uint32_t lane, status;
    if (!chosen) return GFOLD_NULL;
    *chosen = GFOLD_NO_LANE;
    if (!problem) return GFOLD_NULL;
    if (match(a,b) || match(a,c)) lane = 0u;
    else if (match(b,c)) lane = 1u;
    else return GFOLD_NO_MAJORITY;
    status = gfold_flight_gate(problem, lane == 0u ? a : b);
    if (status == GFOLD_OK) *chosen = lane;
    return status;
}

/* Precondition: the immutable inputs passed the complete discrete gate.
 * The quadratic position control point is r+5v. The k preceding norms
 * lose at most k units relative to their upward-rounded slacks.
 */
static uint32_t interval_check(const GFoldProblem *p, const GFoldCertificate *c)
{
    Flight f;
    int k,i;
    initial_state(&f,p);
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t middle[3];
        const int64_t first = f.fuel > k ? f.fuel-k : 0;
        const int64_t last = f.fuel+c->sigma[k];
        uint32_t status;
        for (i = 0; i < 3; ++i) middle[i] = f.r[i]+5*f.v[i];
        status = position_check(p,middle);
        if (status != GFOLD_OK) return status;
        status = force_check(p,first,last,norm2(c->u[k]));
        if (status != GFOLD_OK) return status;
        advance(&f,p,c,k);
    }
    return GFOLD_OK;
}

uint32_t gfold_flight_gate_continuous(const GFoldProblem *problem,
                                      const GFoldCertificate *cert)
{
    uint32_t status = gfold_flight_gate(problem,cert);
    if (status != GFOLD_OK) return status;
    return interval_check(problem,cert);
}

uint32_t gfold_flight_vote_continuous(const GFoldProblem *problem,
                                      const GFoldCertificate *a,
                                      const GFoldCertificate *b,
                                      const GFoldCertificate *c,
                                      uint32_t *chosen)
{
    uint32_t lane, status;
    if (!chosen) return GFOLD_NULL;
    *chosen = GFOLD_NO_LANE;
    status = gfold_flight_vote(problem,a,b,c,&lane);
    if (status != GFOLD_OK) return status;
    status = interval_check(problem,lane == 0u ? a : b);
    if (status == GFOLD_OK) *chosen = lane;
    return status;
}

/* Compute both objectives with a common denominator of 31.
 * Full feasibility has already been checked when this function runs.
 * The strict comparison uses positive integer division to keep the
 * intermediate gap product out of the signed 64-bit calculation.
 */
static uint32_t affine_gap(const GFoldCertificate *c, const GFoldAffineDirection *d)
{
    int64_t primal = 0, dual = 0;
    int k,i;
    if (!vector_within(d->left,GFOLD_S) || !vector_within(d->right,GFOLD_S))
        return GFOLD_DUAL_RANGE;
    if (norm2(d->left) > GFOLD_S*GFOLD_S || norm2(d->right) > GFOLD_S*GFOLD_S)
        return GFOLD_DUAL_BALL;
    for (k = 0; k < GFOLD_N; ++k) {
        primal += 31*GFOLD_S*c->sigma[k];
        for (i = 0; i < 3; ++i) {
            const int64_t w = (31-k)*d->left[i]+k*d->right[i];
            dual += w*c->u[k][i];
        }
    }
    if (dual <= 0 || dual > primal) return GFOLD_DUAL_SIGN;
    if (primal-dual > (dual-1)/10000) return GFOLD_GAP;
    return GFOLD_OK;
}

uint32_t gfold_flight_gate_affine(const GFoldProblem *problem,
                                  const GFoldCertificate *cert,
                                  const GFoldAffineDirection *direction)
{
    uint32_t status;
    if (!direction) return GFOLD_NULL;
    status = gfold_flight_gate(problem,cert);
    if (status != GFOLD_OK && status != GFOLD_GAP) return status;
    return affine_gap(cert,direction);
}

uint32_t gfold_flight_gate_affine_continuous(const GFoldProblem *problem,
                                             const GFoldCertificate *cert,
                                             const GFoldAffineDirection *direction)
{
    uint32_t status = gfold_flight_gate_affine(problem,cert,direction);
    if (status != GFOLD_OK) return status;
    return interval_check(problem,cert);
}

static int affine_match(const GFoldAffinePacket *a, const GFoldAffinePacket *b)
{
    int i,agree;
    if (!a || !b) return 0;
    agree = match(&a->base,&b->base);
    for (i = 0; i < 3; ++i) {
        agree &= a->direction.left[i] == b->direction.left[i];
        agree &= a->direction.right[i] == b->direction.right[i];
    }
    return agree;
}

static uint32_t affine_vote(const GFoldProblem *problem, const GFoldAffinePacket *a,
                            const GFoldAffinePacket *b, const GFoldAffinePacket *c,
                            uint32_t *chosen, int continuous)
{
    const GFoldAffinePacket *winner;
    uint32_t lane,status;
    if (!chosen) return GFOLD_NULL;
    *chosen = GFOLD_NO_LANE;
    if (!problem) return GFOLD_NULL;
    if (affine_match(a,b) || affine_match(a,c)) lane = 0u;
    else if (affine_match(b,c)) lane = 1u;
    else return GFOLD_NO_MAJORITY;
    winner = lane == 0u ? a : b;
    status = gfold_flight_gate_affine(problem,&winner->base,&winner->direction);
    if (status == GFOLD_OK && continuous) status = interval_check(problem,&winner->base);
    if (status == GFOLD_OK) *chosen = lane;
    return status;
}

uint32_t gfold_flight_vote_affine(const GFoldProblem *problem,
                                  const GFoldAffinePacket *a,
                                  const GFoldAffinePacket *b,
                                  const GFoldAffinePacket *c,
                                  uint32_t *chosen)
{
    return affine_vote(problem,a,b,c,chosen,0);
}

uint32_t gfold_flight_vote_affine_continuous(const GFoldProblem *problem,
                                             const GFoldAffinePacket *a,
                                             const GFoldAffinePacket *b,
                                             const GFoldAffinePacket *c,
                                             uint32_t *chosen)
{
    return affine_vote(problem,a,b,c,chosen,1);
}
