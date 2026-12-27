/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Independent hosted ISO C99 comparisons using decimal limbs, exact
 * polynomial numerators and closed-form endpoint sums.
 */
#include "test_gfold_reference.h"
#include <stdio.h>
#include <stdlib.h>

enum { RADIX = 1000000, LIMBS = 20 };

typedef struct {
    uint32_t limb[LIMBS], length;
} Natural;

typedef struct {
    uint32_t polynomial, knots, continuous;
} Totals;

static void check(int ok, int line)
{
    if (!ok) {
        fprintf(stderr,"Reference comparison failed on line %d\n",line);
        exit(EXIT_FAILURE);
    }
}
#define REQUIRE(p) check((p),__LINE__)

static Natural number(uint64_t v)
{
    Natural n = {{0},0};
    uint32_t i;
    for (i = 0; i < 4u && v != 0; ++i) {
        n.limb[i] = (uint32_t)(v % RADIX);
        n.length = i+1u;
        v /= RADIX;
    }
    REQUIRE(v == 0);
    return n;
}

static int order(Natural x, Natural y)
{
    uint32_t i;
    if (x.length != y.length) return x.length < y.length ? -1 : 1;
    for (i = x.length; i > 0u; --i) {
        uint32_t u = x.limb[i-1u], v = y.limb[i-1u];
        if (u != v) return u < v ? -1 : 1;
    }
    return 0;
}

static Natural combine(Natural x, Natural y, int sign)
{
    Natural t = {{0},0};
    uint32_t i;
    int64_t carry = 0;
    REQUIRE(sign == 1 || sign == -1);
    for (i = 0; i < LIMBS; ++i) {
        int64_t v = carry + (int64_t)x.limb[i] + sign*(int64_t)y.limb[i];
        carry = v < 0 ? -1 : (v >= RADIX ? 1 : 0);
        t.limb[i] = (uint32_t)(v - RADIX*carry);
        if (t.limb[i]) t.length = i+1u;
    }
    REQUIRE(carry == 0);
    return t;
}

/* Each coefficient is bounded by 20 products below 10^12 plus carry. */
static Natural times(Natural x, Natural y)
{
    Natural t = {{0},0};
    uint32_t i,j;
    uint64_t a[2*LIMBS] = {0};
    for (i = 0; i < x.length; ++i) {
        for (j = 0; j < y.length; ++j) {
            a[i+j] += (uint64_t)x.limb[i]*y.limb[j];
        }
    }
    for (i = 0; i < LIMBS; ++i) {
        a[i+1u] += a[i]/RADIX;
        t.limb[i] = (uint32_t)(a[i]%RADIX);
        if (t.limb[i]) t.length = i+1u;
    }
    for (i = LIMBS; i < 2u*LIMBS; ++i) REQUIRE(a[i] == 0);
    return t;
}

static Natural squared(Natural x)
{
    return times(x,x);
}

static uint64_t magnitude(int64_t v)
{
    return v < 0 ? (uint64_t)(-(v+1))+1u : (uint64_t)v;
}

static Natural sq(int64_t v)
{
    return squared(number(magnitude(v)));
}

static Natural norm(const int64_t x[3])
{
    return combine(combine(sq(x[0]),sq(x[1]),1),sq(x[2]),1);
}

static void force_polynomial(const GFoldProblem *p, int64_t burn, uint64_t energy,
                             Totals *t)
{
    const uint64_t coeff[6] = {120,120,60,20,5,1};
    Natural term[6], low, high, den, e;
    uint32_t i,j;
    REQUIRE(burn >= 0 && burn <= 600000000);
    for (i = 0; i <= 5u; ++i) {
        term[i] = number(coeff[i]);
        for (j = 0; j < 5u; ++j) {
            uint64_t x = j < i ? (uint64_t)burn : UINT64_C(2400000000);
            term[i] = times(term[i],number(x));
        }
    }
    high = combine(combine(term[0],term[2],1),term[4],1);
    high = combine(high,combine(term[1],term[3],1),-1);
    low = combine(high,term[5],-1);
    den = squared(term[0]);
    e = number(energy);
    REQUIRE(order(times(squared(low),e),times(den,sq(p->amin))) >= 0);
    REQUIRE(order(times(squared(high),e),times(den,sq(p->amax))) <= 0);
    ++t->polynomial;
}

/* Compute the enclosure independently at both ends of a band j/16.
 * 120*16^5 is the common denominator for degrees four and five.
 */
static int64_t fourth(int64_t j)
{
    return 125829120 + j*(-7864320 + j*(245760 + j*(-5120 + 80*j)));
}

static void band(int64_t burn, int64_t *low, int64_t *high)
{
    const int64_t den = 125829120;
    int64_t j = (burn+149999999)/150000000;
    if (j == 0) j = 1;
    REQUIRE(j >= 1 && j <= 4);
    *low = 100*(fourth(j) - j*j*j*j*j)/den;
    *high = (100*fourth(j-1) + den-1)/den;
}

static uint32_t start(const GFoldProblem *p, const GFoldCertificate *c)
{
    int i;
    for (i = 0; i < 3; ++i) {
        if (magnitude(p->r0[i]) > UINT64_C(10000000000000) ||
            magnitude(p->v0[i]) > UINT64_C(40000000000)) return GFOLD_STATE_RANGE;
    }
    if (magnitude(p->z0) > UINT64_C(153600000000) ||
        magnitude(p->z_dry) > UINT64_C(153600000000)) return GFOLD_LOG_RANGE;
    if (p->z0 < p->z_dry || p->z0-p->z_dry > 600000000) return GFOLD_LOG_RANGE;
    if (p->g0 < 1 || p->g0 > 25000000 || p->amin < 1 ||
        p->amax < p->amin || p->amax > 20000000) return GFOLD_PARAMETER_RANGE;
    if (p->p_gs < 1 || p->q_gs < 1 || p->p_gs > 1000 || p->q_gs > 1000 ||
        p->p_tilt < 1 || p->q_tilt <= p->p_tilt || p->q_tilt > 1000)
        return GFOLD_RATIO_RANGE;
    for (i = 0; i < 3; ++i) {
        if (magnitude(c->d[i]) > 1000000u) return GFOLD_DUAL_RANGE;
    }
    if (order(norm(c->d),sq(1000000)) > 0) return GFOLD_DUAL_BALL;
    return GFOLD_OK;
}

static uint32_t command(const GFoldProblem *p, const GFoldCertificate *c,
                        int k, int64_t burn)
{
    const int64_t *u = c->u[k];
    int64_t s = c->sigma[k], z = INT64_C(2400000000), l,h;
    Natural e;
    int i;
    for (i = 0; i < 3; ++i) {
        if (magnitude(u[i]) > 25000000u) return GFOLD_CONTROL_RANGE;
    }
    if (s < 1 || s > 25000000) return GFOLD_SIGMA_RANGE;
    e = norm(u);
    if (order(e,sq(s)) > 0) return GFOLD_CONE;
    if (order(e,sq(s-1)) <= 0) return GFOLD_SLACK;
    if (p->q_tilt*u[2] - p->p_tilt*s < 0) return GFOLD_TILT;
    if (z*(s-p->amin) < burn*p->amin) return GFOLD_LINEAR_MIN;
    if (z*(s-p->amax) > burn*p->amax) return GFOLD_LINEAR_MAX;
    band(burn,&l,&h);
    if (order(times(e,sq(l)),sq(100*p->amin)) < 0) return GFOLD_FORCE_MIN;
    if (order(times(e,sq(h)),sq(100*p->amax)) > 0) return GFOLD_FORCE_MAX;
    return GFOLD_OK;
}

/* Evaluate each node directly from the initial data and all prior
 * controls. The weight of control j before node k is 25(2(k-j)-1). */
static uint32_t node(const GFoldProblem *p, const GFoldCertificate *c,
                     int k, Totals *t)
{
    int64_t r[3],v[3];
    int i,j;
    Natural left, right;
    for (i = 0; i < 3; ++i) {
        int64_t acc = 0, weighted = 0;
        for (j = 0; j < k; ++j) {
            int64_t x = c->u[j][i] - (i == 2 ? p->g0 : 0);
            acc += x;
            weighted += (2*(k-j)-1)*x;
        }
        v[i] = p->v0[i] + 5*acc;
        r[i] = p->r0[i] + 10*k*p->v0[i] + 25*weighted;
    }
    ++t->knots;
    if (r[2] < 0) return GFOLD_GROUND;
    left = times(combine(sq(r[0]),sq(r[1]),1),sq(p->q_gs));
    right = times(sq(r[2]),sq(p->p_gs));
    if (order(left,right) > 0) return GFOLD_GLIDE;
    if (k == 32 && (r[0] || r[1] || r[2])) return GFOLD_TERMINAL_POSITION;
    if (k == 32 && (v[0] || v[1] || v[2])) return GFOLD_TERMINAL_VELOCITY;
    return GFOLD_OK;
}

static uint32_t reference(const GFoldProblem *p, const GFoldCertificate *c, Totals *t)
{
    uint32_t code = start(p,c);
    int64_t f = 0,dual = 0, primal;
    int k;
    if (code) return code;
    code = node(p,c,0,t);
    if (code) return code;
    for (k = 0; k < 32; ++k) {
        code = command(p,c,k,f);
        if (code) return code;
        f += c->sigma[k];
        if (p->z0-f < p->z_dry) return GFOLD_DRY;
        code = node(p,c,k+1,t);
        if (code) return code;
    }
    for (k = 0; k < 3; ++k) {
        int64_t b = (k == 2 ? 160*p->g0 : 0) - p->v0[k];
        REQUIRE(b%5 == 0);
        dual += (b/5)*c->d[k];
    }
    primal = 1000000*f;
    if (dual < 1 || dual > primal) return GFOLD_DUAL_SIGN;
    if (primal-dual > (dual-1)/10000) return GFOLD_GAP;
    return GFOLD_OK;
}

/* Evaluate r[k]+5*v[k] from the fixed initial data and the first k
 * controls. The weight of control j is 25*(2*(k-j)-1)+25. */
static uint32_t middle(const GFoldProblem *p, const GFoldCertificate *c, int k)
{
    int64_t v[3];
    int j,i;
    Natural horizontal;
    for (i = 0; i < 3; ++i) {
        v[i] = p->r0[i]+(10*k+5)*p->v0[i];
        for (j = 0; j < k; ++j) {
            int64_t a = c->u[j][i]-(i == 2 ? p->g0 : 0);
            v[i] += 50*(k-j)*a;
        }
    }
    if (v[2] < 0) return GFOLD_GROUND;
    horizontal = combine(sq(v[0]),sq(v[1]),1);
    if (order(times(horizontal,sq(p->q_gs)),times(sq(v[2]),sq(p->p_gs))) > 0) {
        return GFOLD_GLIDE;
    }
    return GFOLD_OK;
}

static uint32_t interval(const GFoldProblem *p, const GFoldCertificate *c)
{
    int k;
    int64_t small = 0, large = 0;
    for (k = 0; k < 32; ++k) {
        uint32_t result = middle(p,c,k);
        Natural e = norm(c->u[k]);
        int64_t l,h,unused;
        if (result != GFOLD_OK) return result;
        large += c->sigma[k];
        band(large,&l,&unused);
        band(small,&unused,&h);
        if (order(times(e,sq(l)),sq(100*p->amin)) < 0) return GFOLD_FORCE_MIN;
        if (order(times(e,sq(h)),sq(100*p->amax)) > 0) return GFOLD_FORCE_MAX;
        small += c->sigma[k]-1;
    }
    return GFOLD_OK;
}

/* The fourth and fifth alternating sums both decrease on [0,1/4].
 * Their derivatives are the negatives of the third and fourth sums,
 * which are positive by pairing terms from consecutive degrees.
 * Check both polynomials at BOTH ends with their full integer numerator.
 */
static void entire(const GFoldProblem *p, const GFoldCertificate *c, Totals *t)
{
    int k;
    int64_t lower = 0, upper = 0;
    for (k = 0; k < 32; ++k) {
        const int64_t *u = c->u[k];
        int64_t e = u[0]*u[0]+u[1]*u[1]+u[2]*u[2];
        upper += c->sigma[k];
        REQUIRE(0 <= lower && lower <= upper && upper <= 600000000);
        force_polynomial(p,lower,(uint64_t)e,t);
        force_polynomial(p,upper,(uint64_t)e,t);
        lower += c->sigma[k]-1;
    }
    ++t->continuous;
}

/* A constant-direction gap rejection occurs only after the control,
 * node and terminal checks. The fixed affine examples still have to pass
 * the independent interval and polynomial checks below. */
void reference_check(const GFoldProblem *p, const GFoldCertificate *c, uint32_t expected)
{
    Totals t = {0, 0, 0};
    REQUIRE(reference(p,c,&t) == expected);
    if (expected == GFOLD_SIGMA_RANGE) {
        REQUIRE(t.knots == 1);
        return;
    }
    REQUIRE(expected == GFOLD_OK || expected == GFOLD_GAP);
    REQUIRE(t.knots == 33);
    REQUIRE(interval(p,c) == GFOLD_OK);
    entire(p,c,&t);
    REQUIRE(t.continuous == 1 && t.polynomial == 64);
}
