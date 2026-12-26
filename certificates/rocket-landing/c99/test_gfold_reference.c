/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Independent hosted ISO C99 comparisons using decimal limbs, exact
 * polynomial numerators and closed-form endpoint sums.
 */
#include "gfold_flight_gate.h"
#include "gfold_int_solver.h"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

enum { RADIX = 1000000, LIMBS = 20 };

typedef struct {
    uint32_t limb[LIMBS], length;
} Natural;

typedef struct {
    uint32_t packets, accepted, strict, polynomial, knots, solved, stopped;
    uint32_t reason[GFOLD_ABORT_RANGE+1], continuous, extra[GFOLD_FORCE_MAX+1];
    uint64_t seed;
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

/* After discrete acceptance, both terminal constraints hold. Recover the
 * middle control point independently, using only FUTURE accelerations.
 * In packet units it is 50 times the index-weighted remaining sum.
 */
static uint32_t middle(const GFoldProblem *p, const GFoldCertificate *c, int k)
{
    int64_t v[3] = {0,0,0};
    int j,i;
    Natural horizontal;
    for (j = k+1; j < 32; ++j) {
        for (i = 0; i < 3; ++i) {
            int64_t a = c->u[j][i]-(i == 2 ? p->g0 : 0);
            v[i] += 50*(j-k)*a;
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

static void ballot(const GFoldProblem *p, const GFoldCertificate *c,
                   uint32_t discrete, uint32_t full)
{
    GFoldCertificate twin = *c;
    uint32_t lane = 4;
    REQUIRE(gfold_flight_vote(p,c,NULL,&twin,&lane) == discrete);
    REQUIRE(lane == (discrete == GFOLD_OK ? 0u : GFOLD_NO_LANE));
    lane = 4;
    REQUIRE(gfold_flight_vote_continuous(p,NULL,c,&twin,&lane) == full);
    REQUIRE(lane == (full == GFOLD_OK ? 1u : GFOLD_NO_LANE));
}

static void compare(const GFoldProblem *p, const GFoldCertificate *c, Totals *t)
{
    uint32_t expect = reference(p,c,t);
    uint32_t actual = gfold_flight_gate(p,c);
    int64_t burn = 0;
    int k;
    ++t->packets;
    if (expect != actual) {
        fprintf(stderr,"Packet %" PRIu32 ", expected %" PRIu32 ", got %" PRIu32 "\n",
                t->packets,expect,actual);
        REQUIRE(expect == actual);
    }
    if (actual != GFOLD_OK) {
        REQUIRE(gfold_flight_gate_continuous(p,c) == expect);
        ballot(p,c,expect,expect);
        return;
    }
    {
        uint32_t full = interval(p,c);
        REQUIRE(gfold_flight_gate_continuous(p,c) == full);
        ballot(p,c,expect,full);
        REQUIRE(full <= GFOLD_FORCE_MAX);
        ++t->extra[full];
        if (full == GFOLD_OK) entire(p,c,t);
    }
    ++t->accepted;
    for (k = 0; k < 32; ++k) {
        const int64_t *u = c->u[k];
        int64_t energy = u[0]*u[0]+u[1]*u[1]+u[2]*u[2];
        force_polynomial(p,burn,(uint64_t)energy,t);
        burn += c->sigma[k];
    }
}

static uint64_t draw(Totals *t)
{
    t->seed = t->seed*UINT64_C(2862933555777941757) + UINT64_C(3037000493);
    return t->seed ^ (t->seed >> 28);
}

static int64_t pick(Totals *t, uint64_t limit)
{
    return (int64_t)(draw(t)%limit);
}

/* Propagate backwards from the exact endpoints with varying thrust
 * lengths. Sign changes and an axis permutation preserve the norm. */
static void construct(Totals *t, GFoldProblem *p, GFoldCertificate *c, int choice)
{
    int64_t a[3] = {584,255,15612}, total = 0;
    int i,k;
    if (choice % 2) {
        a[0] = 255;
        a[1] = 584;
    }
    if (choice % 4 >= 2) a[0] = -a[0];
    if (choice % 8 >= 4) a[1] = -a[1];
    gfold_default_problem(p);
    p->q_gs = p->p_gs = 1+pick(t,1000);
    p->z0 = pick(t,UINT64_C(200000000001))-INT64_C(100000000000);
    for (i = 0; i < 3; ++i) {
        p->v0[i] = p->r0[i] = 0;
        c->d[i] = 64*a[i];
    }
    for (k = 31; k >= 0; --k) {
        int64_t m = 665+pick(t,536);
        if (choice < 3) m = choice == 0 ? 665 : (choice == 1 ? 1200 : 960);
        c->sigma[k] = m*15625;
        total += c->sigma[k];
        for (i = 0; i < 3; ++i) {
            int64_t net = m*a[i] - (i == 2 ? p->g0 : 0);
            c->u[k][i] = m*a[i];
            p->v0[i] -= 5*net;
            p->r0[i] -= 10*p->v0[i]+25*net;
        }
    }
    p->z_dry = p->z0 - (choice % 2 == 0 ? total : 600000000);
}

static void perturb(GFoldProblem *p, GFoldCertificate *c, Totals *t, int n)
{
    int64_t *a[] = {&p->r0[0],&p->r0[1],&p->r0[2],&p->v0[0],&p->v0[1],&p->v0[2],
                    &p->z0,&p->z_dry,&p->g0,&p->amin,&p->amax,
                    &p->p_gs,&p->q_gs,&p->p_tilt,&p->q_tilt,
                    &c->d[0],&c->d[1],&c->d[2]};
    int i,k;
    for (i = 0; i < n; ++i) {
        int field = (int)pick(t,22);
        int64_t *x,save;
        k = (int)pick(t,32);
        if (field < 18) x = a[field];
        else if (field == 21) x = &c->sigma[k];
        else x = &c->u[k][field-18];
        save = *x;
        switch (i%8) {
        case 0: *x = INT64_MIN; break;
        case 1: *x = INT64_MAX; break;
        case 2: *x = -*x; break;
        case 3: *x = 0; break;
        case 4: *x = pick(t,50000001)-25000000; break;
        case 5: *x = pick(t,1001); break;
        case 6: ++*x; break;
        default: --*x; break;
        }
        compare(p,c,t);
        *x = save;
    }
}

/* Additional inputs target all four possible rejections after successful
 * discrete evaluation. For each, change a late field to ensure that the
 * complete discrete check continues to take priority over an interval error.
 */
static void check_interval_case(GFoldProblem *p, GFoldCertificate *c, Totals *t,
                                uint32_t reason)
{
    int i,k;
    for (i = 0; i < 3; ++i) {
        p->r0[i] = p->v0[i] = 0;
        for (k = 0; k < 32; ++k) {
            int64_t a = c->u[k][i]-(i == 2 ? p->g0 : 0);
            p->v0[i] -= 5*a;
            p->r0[i] += 25*(2*k+1)*a;
        }
    }
    REQUIRE(reference(p,c,t) == GFOLD_OK && interval(p,c) == reason);
    compare(p,c,t);
    c->d[2] = 0;
    REQUIRE(reference(p,c,t) == GFOLD_DUAL_SIGN);
    compare(p,c,t);
    c->d[2] = 1000000;
    c->sigma[31] = INT64_MIN;
    REQUIRE(reference(p,c,t) == GFOLD_SIGMA_RANGE);
    compare(p,c,t);
    c->u[31][0] = INT64_MAX;
    REQUIRE(reference(p,c,t) == GFOLD_CONTROL_RANGE);
    compare(p,c,t);
}

static void excursion(Totals *t, int i, int side)
{
    GFoldProblem p;
    GFoldCertificate c = {0};
    int k;
    const int64_t h = 1+29*i, x = side ? h : 0;
    gfold_default_problem(&p);
    p.g0 = 10000000;
    p.amin = 6000000;
    p.p_gs = p.q_gs = 1000-i;
    c.d[2] = 1000000;
    for (k = 0; k < 32; ++k) {
        int64_t z = 0;
        /* Include the case z = 12 h. At the first affected hold the
         * incorrect coefficient 4 in r+4v would give a zero margin,
         * while r+5v is strictly outside the cone. */
        if (k == 29) z = (4+i)*h;
        if (k == 30) z = -3*h;
        if (k == 31) z = h;
        c.u[k][0] = x;
        c.u[k][2] = p.g0+x+z;
        c.sigma[k] = c.u[k][2]+side;
    }
    check_interval_case(&p,&c,t,side ? GFOLD_GLIDE : GFOLD_GROUND);
}

static void changed_band(Totals *t, int i, int maximum)
{
    GFoldProblem p;
    GFoldCertificate c = {0};
    int k;
    gfold_default_problem(&p);
    p.g0 = 9000000;
    c.d[2] = 1000000;
    if (maximum) {
        p.amin = 6000000;
        p.amax = 11000000;
        for (k = 0; k < 32; ++k) {
            c.u[k][0] = k < 15 ? i+1 : 0;
            c.u[k][2] = k == 15 ? p.amax+i+1 : 10000000;
            c.sigma[k] = c.u[k][2]+(k < 15);
        }
    } else {
        const int64_t prefix = 141000001+i;
        /* On odd trials 88 times the slack equals 100 times the
         * lower limit. Only the actual vector detects the shortfall. */
        p.amin = i%2 ? 7920000 : 8370000;
        for (k = 0; k < 32; ++k) {
            int64_t a = prefix/14+(k < prefix%14);
            c.sigma[k] = k < 14 ? a : (k == 14 ? 9000000 : 16000000);
            c.u[k][0] = k == 14 ? i%2 : 0;
            c.u[k][2] = c.sigma[k]-c.u[k][0];
        }
    }
    check_interval_case(&p,&c,t,maximum ? GFOLD_FORCE_MAX : GFOLD_FORCE_MIN);
}

/* Verify a claimed integer upper rounding by the two defining squares. */
static void ceiling_check(Natural n, int64_t x)
{
    REQUIRE(x >= 0 && order(n,sq(x)) <= 0);
    if (x != 0) REQUIRE(order(n,sq(x-1)) > 0);
}

static void separation(const GFoldProblem *p, const GFoldSolverReport *r)
{
    int64_t dry = p->z0-p->z_dry, total[3], moment[3], x;
    int64_t cap = 32*p->amax*(INT64_C(2400000000)+dry);
    int64_t f = cap/INT64_C(2400000000) + (cap%INT64_C(2400000000) != 0);
    int i;
    if (f > dry) f = dry;
    for (i = 0; i < 3; ++i) {
        total[i] = (i == 2 ? 160*p->g0 : 0)-p->v0[i];
        moment[i] = p->r0[i]+160*p->v0[i];
    }
    REQUIRE(r->witness > r->bound);
    switch (r->reason) {
    case GFOLD_ABORT_INITIAL:
        total[0] = p->q_gs*p->r0[0];
        total[1] = p->q_gs*p->r0[1];
        total[2] = 0;
        ceiling_check(norm(total),r->witness);
        REQUIRE(r->bound == p->p_gs*p->r0[2]);
        break;
    case GFOLD_ABORT_MIN_BURN:
        REQUIRE(r->witness == 32*p->amin && r->bound == f);
        break;
    case GFOLD_ABORT_IMPULSE:
        ceiling_check(norm(total),r->witness);
        REQUIRE(r->bound == 5*f);
        break;
    case GFOLD_ABORT_MOMENT:
        ceiling_check(norm(moment),r->witness);
        REQUIRE(r->bound == 775*f);
        break;
    case GFOLD_ABORT_TILT:
        REQUIRE(r->witness%p->p_tilt == 0);
        x = r->witness/p->p_tilt;
        REQUIRE(x >= 160*p->amin && x < INT64_MAX);
        if (x > 160*p->amin) REQUIRE(order(sq(x),norm(total)) <= 0);
        REQUIRE(order(sq(x+1),norm(total)) > 0);
        REQUIRE(r->bound == p->q_tilt*total[2]);
        break;
    default:
        REQUIRE(0);
    }
}

/* A fixed-point search can exhaust its budget on a feasible problem.
 * The alternative certificate here attains the exact dual bound. */
static void feasible_instance(Totals *t)
{
    GFoldProblem p;
    GFoldCertificate c, proposal;
    GFoldSolverReport r;
    int64_t dir[3] = {584,255,15612};
    int i,k;
    uint32_t status;
    gfold_default_problem(&p);
    p.r0[0] = INT64_C(15940864000);
    p.r0[1] = INT64_C(6960480000);
    p.r0[2] = INT64_C(175009152000);
    p.v0[0] = -87132800;
    p.v0[1] = -38046000;
    p.v0[2] = -759710400;
    for (i = 0; i < 3; ++i) c.d[i] = 64*dir[i];
    for (k = 0; k < 32; ++k) {
        int64_t n = k < 16 ? 665 : 1200, dual = 0;
        c.sigma[k] = n*15625;
        for (i = 0; i < 3; ++i) {
            c.u[k][i] = n*dir[i];
            dual += c.d[i]*c.u[k][i];
        }
        REQUIRE(dual == 1000000*c.sigma[k]);
        REQUIRE(order(norm(c.u[k]),sq(c.sigma[k])) == 0);
    }
    REQUIRE(reference(&p,&c,t) == GFOLD_OK);
    compare(&p,&c,t);
    status = gfold_int_solve(&p,&proposal,&r);
    printf("Feasible instance with exact optimum, solver status %" PRIu32
           ", reason %" PRIu32 ", iterations %" PRIu32 "\n",status,r.reason,r.iterations);
    REQUIRE(status == GFOLD_NO_CERTIFICATE || status == GFOLD_SOLVED);
    if (status == GFOLD_SOLVED) {
#ifdef GFOLD_SELECTED_RAY
        REQUIRE(r.selected == GFOLD_SELECTED_RAY && r.last_gate == GFOLD_OK);
#endif
        REQUIRE(reference(&p,&proposal,t) == GFOLD_OK);
        compare(&p,&proposal,t);
    }
    else REQUIRE(r.reason == GFOLD_ABORT_BUDGET && r.iterations == GFOLD_SOLVER_ITERATIONS);
}

/* Check the exact obstruction before any grid division. The two
 * weighted sums must agree in parity since all centred weights are odd.
 */
static uint32_t grid_reason(const GFoldProblem *p)
{
    int i;
    for (i = 0; i < 3; ++i) {
        int64_t v = (i == 2 ? 160*p->g0 : 0)-p->v0[i];
        int64_t m = p->r0[i]+160*p->v0[i];
        if (v%5 != 0) return GFOLD_ABORT_V_GRID;
        if (m%25 != 0) return GFOLD_ABORT_R_GRID;
        if ((5*v-m)%50 != 0) return GFOLD_ABORT_PARITY;
    }
    return GFOLD_NO_ABORT;
}

static int cleared(const GFoldCertificate *c)
{
    int i,k;
    for (i = 0; i < 3; ++i) if (c->d[i]) return 0;
    for (k = 0; k < 32; ++k) {
        if (c->sigma[k]) return 0;
        for (i = 0; i < 3; ++i) if (c->u[k][i]) return 0;
    }
    return 1;
}

static void errors(void)
{
    GFoldProblem p;
    GFoldCertificate c = {0};
    GFoldSolverReport r;
    int64_t *f[] = {&p.r0[0],&p.r0[1],&p.r0[2],&p.v0[0],&p.v0[1],&p.v0[2],
                    &p.z0,&p.z_dry,&p.g0,&p.amin,&p.amax,
                    &p.p_gs,&p.q_gs,&p.p_tilt,&p.q_tilt};
    int i,j;
    for (i = 0; i < 15; ++i) {
        for (j = 0; j < 2; ++j) {
            uint32_t code;
            gfold_default_problem(&p);
            *f[i] = j == 0 ? INT64_MAX : INT64_MIN;
            c.u[31][1] = INT64_MIN;
            code = start(&p,&c);
            REQUIRE(code >= GFOLD_STATE_RANGE && code <= GFOLD_RATIO_RANGE);
            REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_INVALID_PROBLEM);
            REQUIRE(cleared(&c) && r.iterations == 0 && r.reason == GFOLD_NO_ABORT);
            REQUIRE(!r.witness && !r.bound && r.selected == GFOLD_NOT_CHECKED);
            REQUIRE(r.last_gate == code && r.seed_gate == GFOLD_NOT_CHECKED);
            REQUIRE(gfold_flight_gate(&p,&c) == code);
            REQUIRE(gfold_flight_gate_continuous(&p,&c) == code);
            ballot(&p,&c,code,code);
        }
    }
    gfold_default_problem(&p);
    c.d[2] = INT64_MAX;
    REQUIRE(gfold_int_solve(NULL,&c,&r) == GFOLD_SOLVER_NULL && cleared(&c));
    REQUIRE(r.last_gate == GFOLD_NOT_CHECKED && r.selected == GFOLD_NOT_CHECKED);
    REQUIRE(gfold_int_solve(&p,NULL,&r) == GFOLD_SOLVER_NULL);
    REQUIRE(r.seed_gate == GFOLD_NOT_CHECKED && !r.reason && !r.iterations);
    c.sigma[31] = INT64_MIN;
    REQUIRE(gfold_int_solve(&p,&c,NULL) == GFOLD_SOLVER_NULL && cleared(&c));
    REQUIRE(gfold_int_solve(NULL,NULL,NULL) == GFOLD_SOLVER_NULL);
}

static int valid_selection(const GFoldSolverReport *r)
{
    if (r->selected <= r->iterations) return 1;
    if (r->last_gate != GFOLD_OK) return 0;
#ifdef GFOLD_SELECTED_RAY
    if (r->selected == GFOLD_SELECTED_RAY) return 1;
#endif
#ifdef GFOLD_SELECTED_VARYING
    if (r->selected == GFOLD_SELECTED_VARYING) return 1;
#endif
#ifdef GFOLD_SELECTED_DIVERT
    if (r->selected == GFOLD_SELECTED_DIVERT) return 1;
#endif
    return 0;
}

static void solve(Totals *t, GFoldProblem p)
{
    GFoldCertificate c;
    GFoldSolverReport r;
    uint32_t status = gfold_int_solve(&p,&c,&r);
    REQUIRE(r.reason <= GFOLD_ABORT_RANGE && r.iterations <= GFOLD_SOLVER_ITERATIONS);
    ++t->reason[r.reason];
    if (status == GFOLD_SOLVED) {
        REQUIRE(r.reason == GFOLD_NO_ABORT && !r.witness && !r.bound);
        REQUIRE(valid_selection(&r));
        REQUIRE(reference(&p,&c,t) == GFOLD_OK);
        compare(&p,&c,t);
        ++t->solved;
        return;
    }
    ++t->stopped;
    REQUIRE(r.selected == GFOLD_NOT_CHECKED && cleared(&c));
    if (status == GFOLD_INFEASIBLE || status == GFOLD_OFF_GRID) {
        REQUIRE(!r.iterations && r.last_gate == GFOLD_NOT_CHECKED);
        REQUIRE(r.seed_gate == GFOLD_NOT_CHECKED);
    }
    if (status != GFOLD_INFEASIBLE) REQUIRE(!r.witness && !r.bound);
    if (status == GFOLD_INFEASIBLE) {
        separation(&p,&r);
        ++t->strict;
    } else if (status == GFOLD_OFF_GRID) {
        REQUIRE(r.reason == grid_reason(&p) && r.reason != GFOLD_NO_ABORT);
    } else if (status == GFOLD_NO_CERTIFICATE) {
        REQUIRE(r.reason == GFOLD_ABORT_BUDGET);
        REQUIRE(r.iterations == GFOLD_SOLVER_ITERATIONS && r.last_gate != GFOLD_OK);
    } else {
        REQUIRE(status == GFOLD_ITERATE_RANGE && r.reason == GFOLD_ABORT_RANGE);
        REQUIRE(r.iterations < GFOLD_SOLVER_ITERATIONS);
    }
}

static void recovery_inputs(Totals *t)
{
    GFoldProblem p;
    gfold_default_problem(&p);
    p.r0[2] = INT64_C(46400000000);
    p.v0[1] = 4000000;
    p.amin = 4749980;
    p.amax = 11874950;
    solve(t,p);
    gfold_default_problem(&p);
    p.r0[0] = INT64_C(16834150400);
    p.r0[1] = INT64_C(7350528000);
    p.r0[2] = INT64_C(198889267200);
    p.v0[0] = -90823680;
    p.v0[1] = -23657600;
    p.v0[2] = -858378240;
    solve(t,p);
    p.v0[1] = -55657600;
    solve(t,p);
    p.v0[1] = -39657600;
    solve(t,p);
    p.q_gs = 3;
    solve(t,p);
    p.q_gs = 4;
    solve(t,p);
    p.q_gs = 9;
    solve(t,p);
    gfold_default_problem(&p);
    p.r0[0] = INT64_C(15940864025);
    p.r0[1] = INT64_C(6960480000);
    p.r0[2] = INT64_C(175009152000);
    p.v0[0] = -87132805;
    p.v0[1] = -38046000;
    p.v0[2] = -759710400;
    solve(t,p);
    p.z_dry = -466250001;
    solve(t,p);
}

static void solver_inputs(Totals *t)
{
    GFoldProblem p;
    int i;
    gfold_default_problem(&p);
    p.r0[2] = INT64_C(46400000000);
    p.v0[1] = 4000000;
    p.amin = 4749600;
    p.amax = 11874000;
    solve(t,p);
    gfold_default_problem(&p);
    ++p.v0[0];
    solve(t,p);
    gfold_default_problem(&p);
    ++p.r0[0];
    solve(t,p);
    p.r0[0] += 24;
    solve(t,p);
    gfold_default_problem(&p);
    p.r0[0] = p.v0[0] = 0;
    p.r0[2] = INT64_C(519400000000);
    p.v0[2] = -340000000;
    p.g0 = 1000000;
    p.amin = p.p_tilt = 1;
    solve(t,p);
    for (i = -9; i <= 9; ++i) {
        gfold_default_problem(&p);
        p.v0[1] = 2000000*i;
        solve(t,p);
    }
    for (i = 0; i < 200; ++i) {
        gfold_default_problem(&p);
        p.p_gs = 1+pick(t,1000);
        p.q_gs = 1+pick(t,1000);
        p.r0[1] = pick(t,UINT64_C(20000000000001))-INT64_C(10000000000000);
        p.r0[2] = pick(t,UINT64_C(10000000000001));
        solve(t,p);
        gfold_default_problem(&p);
        p.z_dry = -pick(t,256000000);
        solve(t,p);
        gfold_default_problem(&p);
        p.v0[1] = pick(t,UINT64_C(40000000001));
        solve(t,p);
    }
}

int main(void)
{
    Totals t = {0};
    int i;
    t.seed = UINT64_C(417271283);
    for (i = 0; i < 128; ++i) {
        GFoldProblem p;
        GFoldCertificate c;
        construct(&t,&p,&c,i);
        REQUIRE(reference(&p,&c,&t) == GFOLD_OK);
        compare(&p,&c,&t);
        perturb(&p,&c,&t,16);
    }
    errors();
    for (i = 0; i < 16; ++i) {
        excursion(&t,i,0);
        excursion(&t,i,1);
        changed_band(&t,i,0);
        changed_band(&t,i,1);
    }
    feasible_instance(&t);
    solver_inputs(&t);
    recovery_inputs(&t);
    printf("Packets %" PRIu32 ", accepted %" PRIu32 ", nodes %" PRIu32 "\n",
           t.packets,t.accepted,t.knots);
    printf("Exact polynomial pairs %" PRIu32 ", solver successes %" PRIu32
           ", other exits %" PRIu32 ", strict witnesses %" PRIu32 "\n",
           t.polynomial,t.solved,t.stopped,t.strict);
    for (i = 0; i <= GFOLD_ABORT_RANGE; ++i) {
        REQUIRE(t.reason[i] != 0u);
        printf("Solver reason %d, count %" PRIu32 "\n",i,t.reason[i]);
    }
    printf("Continuous %" PRIu32 ", extra rejections %" PRIu32 " %" PRIu32
           " %" PRIu32 " %" PRIu32 "\n",t.continuous,t.extra[GFOLD_GROUND],
           t.extra[GFOLD_GLIDE],t.extra[GFOLD_FORCE_MIN],t.extra[GFOLD_FORCE_MAX]);
    REQUIRE(t.extra[GFOLD_OK] == t.continuous && t.continuous != 0u);
    REQUIRE(t.extra[GFOLD_GROUND] >= 16u && t.extra[GFOLD_GLIDE] >= 16u);
    REQUIRE(t.extra[GFOLD_FORCE_MIN] >= 16u && t.extra[GFOLD_FORCE_MAX] >= 16u);
    REQUIRE(t.polynomial == 32u*t.accepted+64u*t.continuous);
    REQUIRE(t.strict > 0 && t.solved > 0);
    return EXIT_SUCCESS;
}
