/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted test of the affine gate. Compute its bound independently from
 * initial data, then compare the strict gap in two decimal limbs.
 */
#include "gfold_flight_gate.h"
#include "gfold_example.h"
#include "gfold_symmetric.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void check(int ok, int line)
{
    if (!ok) {
        fprintf(stderr,"Affine test failed on line %d\n",line);
        exit(EXIT_FAILURE);
    }
}
#define REQUIRE(p) check((p),__LINE__)

static int64_t total(const GFoldCertificate *c)
{
    int64_t t = 0;
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        REQUIRE(0 < c->sigma[k] && c->sigma[k] <= GFOLD_MAX_CONTROL);
        t += c->sigma[k];
    }
    REQUIRE(t <= GFOLD_MAX_BURN);
    return t;
}

/* On a feasible trajectory, U = sum u and M = sum (2k-31)u.
 * Test fixtures meet the input bounds stated in the gate header.
 */
static int64_t endpoint(const GFoldProblem *p, const GFoldAffineDirection *d)
{
    int64_t twice = 0;
    int i;
    for (i = 0; i < 3; ++i) {
        int64_t a = d->left[i], b = d->right[i];
        int64_t u = (i == 2 ? 32*p->g0 : 0)-p->v0[i]/5;
        int64_t m = (p->r0[i]+160*p->v0[i])/25;
        REQUIRE(a >= -GFOLD_S && a <= GFOLD_S && b >= -GFOLD_S && b <= GFOLD_S);
        REQUIRE(p->v0[i]%5 == 0 && (p->r0[i]+160*p->v0[i])%25 == 0);
        REQUIRE(u >= -GFOLD_MAX_BURN && u <= GFOLD_MAX_BURN);
        REQUIRE(m >= -31*GFOLD_MAX_BURN && m <= 31*GFOLD_MAX_BURN);
        twice += 31*(a+b)*u+(b-a)*m;
    }
    REQUIRE(twice%2 == 0);
    return twice/2;
}

static int in_ball(const int64_t x[3])
{
    int64_t left = GFOLD_S*GFOLD_S;
    int i;
    for (i = 0; i < 3; ++i) left -= x[i]*x[i];
    return left >= 0;
}

static uint32_t reference(const GFoldProblem *p, const GFoldAffinePacket *x)
{
    const int64_t scale = INT64_C(1000000000);
    const int64_t d = endpoint(p,&x->direction);
    const int64_t primal = 31*GFOLD_S*total(&x->base);
    int64_t gap,high,low;
    if (!in_ball(x->direction.left) || !in_ball(x->direction.right))
        return GFOLD_DUAL_BALL;
    if (d <= 0 || d > primal) return GFOLD_DUAL_SIGN;
    gap = primal-d;
    low = 10000*(gap%scale);
    high = 10000*(gap/scale)+low/scale;
    low %= scale;
    if (high < d/scale || (high == d/scale && low < d%scale)) return GFOLD_OK;
    return GFOLD_GAP;
}

static void accepted_pair(const GFoldProblem *p, const GFoldAffinePacket *x,
                          uint32_t discrete, uint32_t interval)
{
    GFoldAffinePacket twin = *x, odd = *x;
    uint32_t lane;
    odd.direction.left[2] = odd.direction.left[2] == 0 ? 1 : 0;
    REQUIRE(gfold_flight_gate_affine(p,&x->base,&x->direction) == discrete);
    REQUIRE(gfold_flight_gate_affine_continuous(p,&x->base,&x->direction) == interval);
    REQUIRE(gfold_flight_vote_affine(p,x,&twin,&odd,&lane) == discrete);
    REQUIRE(lane == (discrete == GFOLD_OK ? 0u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_affine(p,&odd,x,&twin,&lane) == discrete);
    REQUIRE(lane == (discrete == GFOLD_OK ? 1u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_affine_continuous(p,&odd,x,&twin,&lane) == interval);
    REQUIRE(lane == (interval == GFOLD_OK ? 1u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_affine_continuous(p,x,&odd,&twin,&lane) == interval);
    REQUIRE(lane == (interval == GFOLD_OK ? 0u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_affine(p,x,&odd,NULL,&lane) == GFOLD_NO_MAJORITY);
    REQUIRE(lane == GFOLD_NO_LANE);
}

/* This integer family makes 10000(P-D)-D exactly t for t = -1, 0, 1.
 * Here P = 31 S sum sigma. Neither endpoint of the direction is rounded.
 */
static void threshold(int t)
{
    GFoldProblem p;
    GFoldAffinePacket x = {0};
    GFoldAffineDirection d = {{70,1400,999999},{71,1399,999999}};
    int64_t bound,primal;
    uint32_t wanted = t < 0 ? GFOLD_OK : GFOLD_GAP;
    int k;
    gfold_default_problem(&p);
    p.r0[0] = INT64_C(4344550400);
    p.r0[1] = 491500-INT64_C(1316200)*t;
    p.r0[2] = INT64_C(56064000000)+INT64_C(96300)*t;
    p.v0[0] = -27153440;
    p.v0[1] = -4060+230*t;
    p.v0[2] = -350400000-INT64_C(3210)*t;
    x.direction = d;
    x.base.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        x.base.u[k][0] = 169709;
        x.base.u[k][2] = 12000000+(k < 6 ? t*107 : 0);
        x.base.sigma[k] = x.base.u[k][2]+1200;
    }
    x.base.u[6][1] = 360*t;
    x.base.u[7][1] = 362*t;
    x.base.u[8][1] = 361*t;
    x.base.u[11][1] = 320;
    x.base.u[12][1] = 492;
    x.base.u[29][1] = -372*t;
    x.base.u[30][1] = -372*t;
    x.base.u[31][1] = -385*t;
    REQUIRE(total(&x.base) == 384038400+642*t);
    bound = endpoint(&p,&x.direction);
    primal = 31*GFOLD_S*total(&x.base);
    REQUIRE(bound == INT64_C(11904000000000000)+t*INT64_C(19900009999));
    REQUIRE(10000*(primal-bound)-bound == t);
    REQUIRE(reference(&p,&x) == wanted);
    REQUIRE(gfold_flight_gate(&p,&x.base) == (t > 0 ? GFOLD_OK : GFOLD_GAP));
    accepted_pair(&p,&x,wanted,wanted);
    printf("Residual %d, P %" PRId64 ", D %" PRId64 ", status %" PRIu32 "\n",
           t,primal,bound,wanted);
}

static void anchor(GFoldProblem *p, const GFoldCertificate *c)
{
    int i,k;
    for (i = 0; i < 3; ++i) {
        int64_t u = 0, m = 0;
        for (k = 0; k < GFOLD_N; ++k) {
            u += c->u[k][i];
            m += (2*k-31)*c->u[k][i];
        }
        p->v0[i] = -5*(u-(i == 2 ? 32*p->g0 : 0));
        p->r0[i] = 25*m-160*p->v0[i];
    }
}

/* Hit the maximum possible P and the least positive D simultaneously.
 * Here the product 10000(P-D) exceeds even an unsigned 64-bit word.
 */
static void small_bound(void)
{
    GFoldProblem p;
    GFoldAffinePacket x = {0};
    int k,sign;
    gfold_default_problem(&p);
    x.base.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        x.base.u[k][2] = 18750000-(k == 1);
        x.base.sigma[k] = 18750000;
    }
    x.base.u[1][0] = 1;
    anchor(&p,&x.base);
    REQUIRE(gfold_flight_gate_continuous(&p,&x.base) == GFOLD_OK);
    REQUIRE(total(&x.base) == GFOLD_MAX_BURN);
    REQUIRE((uint64_t)(31*GFOLD_S*total(&x.base)-1) > UINT64_MAX/10000u);
    for (sign = -1; sign <= 1; ++sign) {
        uint32_t wanted = sign > 0 ? GFOLD_GAP : GFOLD_DUAL_SIGN;
        x.direction.right[0] = sign;
        REQUIRE(endpoint(&p,&x.direction) == sign);
        REQUIRE(reference(&p,&x) == wanted);
        accepted_pair(&p,&x,wanted,wanted);
    }
    printf("Maximum P %" PRId64 ", D from -1 to 1\n",31*GFOLD_S*total(&x.base));
}

static void guards(void)
{
    GFoldProblem p;
    GFoldAffinePacket x = {0};
    int i,j,k;
    uint32_t lane = 0;
    const int64_t limits[4] = {INT64_MIN,-GFOLD_S-1,GFOLD_S+1,INT64_MAX};
    gfold_default_problem(&p);
    for (k = 0; k < GFOLD_N; ++k) {
        x.base.u[k][2] = 12*GFOLD_S;
        x.base.sigma[k] = 12*GFOLD_S;
    }
    x.base.d[2] = x.direction.left[2] = x.direction.right[2] = GFOLD_S;
    anchor(&p,&x.base);
    REQUIRE(gfold_flight_gate_affine(NULL,&x.base,&x.direction) == GFOLD_NULL);
    REQUIRE(gfold_flight_gate_affine(&p,NULL,&x.direction) == GFOLD_NULL);
    REQUIRE(gfold_flight_gate_affine(&p,&x.base,NULL) == GFOLD_NULL);
    REQUIRE(gfold_flight_vote_affine(NULL,&x,&x,&x,&lane) == GFOLD_NULL);
    REQUIRE(lane == GFOLD_NO_LANE);
    REQUIRE(gfold_flight_vote_affine_continuous(&p,&x,&x,&x,NULL) == GFOLD_NULL);
    accepted_pair(&p,&x,GFOLD_OK,GFOLD_OK);
    for (i = 0; i < 6; ++i) {
        int64_t *v = i < 3 ? &x.direction.left[i] : &x.direction.right[i-3];
        int64_t saved = *v;
        for (j = 0; j < 4; ++j) {
            *v = limits[j];
            accepted_pair(&p,&x,GFOLD_DUAL_RANGE,GFOLD_DUAL_RANGE);
        }
        *v = saved;
        if (saved == 0) {
            *v = 1;
            accepted_pair(&p,&x,GFOLD_DUAL_BALL,GFOLD_DUAL_BALL);
            *v = saved;
        }
    }
    x.base.d[2] = 0;
    accepted_pair(&p,&x,GFOLD_DUAL_SIGN,GFOLD_DUAL_SIGN);
    x.base.d[2] = GFOLD_S;
    x.base.sigma[31] += 1;
    accepted_pair(&p,&x,GFOLD_SLACK,GFOLD_SLACK);
    x.base.sigma[31] -= 1;
    p.r0[2] -= 1;
    accepted_pair(&p,&x,GFOLD_GROUND,GFOLD_GROUND);
    p.r0[2] += 2;
    accepted_pair(&p,&x,GFOLD_TERMINAL_POSITION,GFOLD_TERMINAL_POSITION);
}

/* A new dual comparison still requires the separate interval checks. */
static void hold(int mode)
{
    GFoldProblem p;
    GFoldAffinePacket x = {0};
    int k;
    uint32_t want = mode == 0 ? GFOLD_GROUND : (mode == 1 ? GFOLD_GLIDE : GFOLD_FORCE_MIN);
    gfold_default_problem(&p);
    p.g0 = mode == 2 ? 9*GFOLD_S : 10*GFOLD_S;
    p.amin = mode == 2 ? INT64_C(8712000) : 7*GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t *u = x.base.u[k];
        if (mode == 2) {
            u[2] = k < 16 ? 9375000 : (k < 31 ? 10000000 : 9900000);
        } else {
            u[0] = mode;
            u[2] = p.g0+mode+(k == 29 ? 7 : (k == 30 ? -3 : (k == 31 ? 1 : 0)));
        }
        x.base.sigma[k] = u[2]+u[0];
    }
    x.base.d[2] = x.direction.left[2] = x.direction.right[2] = GFOLD_S;
    anchor(&p,&x.base);
    accepted_pair(&p,&x,GFOLD_OK,want);
    x.base.d[2] /= 2;
    REQUIRE(gfold_flight_gate(&p,&x.base) == GFOLD_GAP);
    accepted_pair(&p,&x,GFOLD_OK,want);
}

/* Profile generation only supplies the feasible controls. Compare all
 * subsequent directions against the endpoint formula, including both
 * roles of the constant gap test and trajectories reflected in y. */
static void profiles(int sign, int index)
{
    const int64_t speeds[3] = {16000000,20000000,23200000};
    const int64_t bounds[3] = {INT64_C(11600507817320000),INT64_C(11601005562880000),
                               INT64_C(11601475368280000)};
    const int64_t sums[3] = {374227512,374253102,374277663};
    GFoldProblem p;
    GFoldAffinePacket x;
    GFoldAffineDirection saved;
    uint32_t counts[GFOLD_NO_MAJORITY+1] = {0};
    int i,j;
    gfold_default_problem(&p);
    p.v0[1] = sign*speeds[index];
    REQUIRE(gfold_symmetric_recover_affine(&p,&x.base,&x.direction) == GFOLD_SYMMETRIC_FOUND);
    REQUIRE(gfold_flight_gate(&p,&x.base) == (index == 0 ? GFOLD_OK : GFOLD_GAP));
    REQUIRE(total(&x.base) == sums[index]);
    REQUIRE(endpoint(&p,&x.direction) == bounds[index]);
    REQUIRE(reference(&p,&x) == GFOLD_OK);
    accepted_pair(&p,&x,GFOLD_OK,GFOLD_OK);
    saved = x.direction;
    for (i = 0; i < 3; ++i) {
        x.direction.left[i] = saved.right[i];
        x.direction.right[i] = saved.left[i];
    }
    REQUIRE(reference(&p,&x) == GFOLD_GAP);
    accepted_pair(&p,&x,GFOLD_GAP,GFOLD_GAP);
    for (i = -512; i <= 512; ++i) {
        for (j = 0; j < 6; ++j) {
            uint32_t want;
            int64_t *u;
            x.direction = saved;
            u = j < 3 ? &x.direction.left[j] : &x.direction.right[j-3];
            *u += i;
            want = reference(&p,&x);
            REQUIRE(want == GFOLD_OK || want == GFOLD_DUAL_BALL || want == GFOLD_GAP);
            REQUIRE(gfold_flight_gate_affine_continuous(&p,&x.base,&x.direction) == want);
            ++counts[want];
        }
    }
    REQUIRE(counts[GFOLD_OK] && counts[GFOLD_DUAL_BALL] && counts[GFOLD_GAP]);
    printf("Lateral %" PRId64 ", T %" PRId64 ", D %" PRId64
           ", accepted %" PRIu32 ", ball %" PRIu32 ", gap %" PRIu32 "\n",
           p.v0[1],sums[index],bounds[index],counts[GFOLD_OK],
           counts[GFOLD_DUAL_BALL],counts[GFOLD_GAP]);
}

int main(void)
{
    int i;
    for (i = -1; i <= 1; ++i) threshold(i);
    small_bound();
    guards();
    for (i = 0; i < 3; ++i) {
        hold(i);
        profiles(1,i);
        profiles(-1,i);
    }
    puts("PASS");
    return EXIT_SUCCESS;
}
