/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Tests of the constraints at knots and between them.
 */
#include "gfold_flight_gate.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void demand(int ok, int line)
{
    if (!ok) {
        fprintf(stderr,"Boundary check failed on line %d\n",line);
        exit(EXIT_FAILURE);
    }
}
#define REQUIRE(p) demand((p),__LINE__)

static int64_t dual_gap(const GFoldCertificate *c)
{
    int i,k;
    int64_t gap = 0;
    for (k = 0; k < GFOLD_N; ++k) {
        gap += GFOLD_S*c->sigma[k];
        for (i = 0; i < 3; ++i) gap -= c->d[i]*c->u[k][i];
    }
    return gap;
}

/* The extra checks on a selected pair must agree with the single-lane
 * result. A lane with different data need not be a valid certificate.
 */
static void voted(const GFoldProblem *p, const GFoldCertificate *c, uint32_t wanted)
{
    GFoldCertificate twin = *c, odd = *c;
    uint32_t lane;
    odd.d[2] = INT64_MIN;
    REQUIRE(gfold_flight_gate_continuous(p,c) == wanted);
    REQUIRE(gfold_flight_vote_continuous(p,c,&twin,&odd,&lane) == wanted);
    REQUIRE(lane == (wanted == GFOLD_OK ? 0u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_continuous(p,c,&odd,&twin,&lane) == wanted);
    REQUIRE(lane == (wanted == GFOLD_OK ? 0u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_continuous(p,&odd,c,&twin,&lane) == wanted);
    REQUIRE(lane == (wanted == GFOLD_OK ? 1u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_continuous(p,NULL,c,&twin,&lane) == wanted);
    REQUIRE(lane == (wanted == GFOLD_OK ? 1u : GFOLD_NO_LANE));
    REQUIRE(gfold_flight_vote_continuous(p,c,NULL,&odd,&lane) == GFOLD_NO_MAJORITY);
    REQUIRE(lane == GFOLD_NO_LANE);
    REQUIRE(gfold_flight_vote_continuous(NULL,c,c,c,&lane) == GFOLD_NULL);
    REQUIRE(lane == GFOLD_NO_LANE);
    REQUIRE(gfold_flight_vote_continuous(p,c,c,c,NULL) == GFOLD_NULL);
    REQUIRE(gfold_flight_gate_continuous(NULL,c) == GFOLD_NULL);
    REQUIRE(gfold_flight_gate_continuous(p,NULL) == GFOLD_NULL);
}

/* Subtract horizontal x from height. Here x is nonnegative, y is zero,
 * and the glide slope is one. The margin has acceleration sequence
 * 0,...,0,7,b,1. Four times the midpoint value needs no division.
 */
static void between_nodes(int64_t side, int64_t b)
{
    GFoldProblem p = {
        {25600*side, 0, 7325+1525*(b+3)+25600*side},
        {-160*side, 0, -5*(8+b)-160*side},
        0, -600000000, 10000000, 7000000, 20000000, 1, 1, 966, 1000
    };
    GFoldCertificate c = {0};
    int64_t x4, z4, margin, speed, a29, mid4;
    int k;
    uint32_t status;
    c.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t a = k == 29 ? 7 : (k == 30 ? b : (k == 31 ? 1 : 0));
        c.u[k][0] = side;
        c.u[k][2] = p.g0+side+a;
        c.sigma[k] = c.u[k][2]+side;
    }
    status = gfold_flight_gate(&p,&c);
    margin = p.r0[2]-p.r0[0]+290*(p.v0[2]-p.v0[0]);
    speed = p.v0[2]-p.v0[0];
    a29 = c.u[29][2]-p.g0-c.u[29][0];
    mid4 = 4*margin+20*speed+25*a29;
    x4 = 4*p.r0[0]+1180*p.v0[0]+25*59*59*side;
    z4 = x4+mid4;
    REQUIRE(x4 == 625*side && mid4 == 200*b+575);
    REQUIRE(margin == 25*(12+3*b) && speed == -5*(8+b));
    REQUIRE(margin+10*speed+25*a29 == 25*(b+3));
    voted(&p,&c,b == -2 ? GFOLD_OK : (side ? GFOLD_GLIDE : GFOLD_GROUND));
    if (b == -4) {
        REQUIRE(status == (side ? GFOLD_GLIDE : GFOLD_GROUND));
    } else {
        REQUIRE(status == GFOLD_OK && dual_gap(&c) == 32*side*GFOLD_S);
        if (b == -3) {
            REQUIRE(mid4 == -25 && (side ? z4 > 0 && z4 < x4 : z4 < 0));
        } else {
            REQUIRE(b == -2 && margin+5*speed == 0 && mid4 > 0);
        }
    }
    printf("Side %" PRId64 ", b %" PRId64 ", gate %" PRIu32
           ", 4x %" PRId64 ", 4z %" PRId64 "\n",side,b,status,x4,z4);
}

/* At the start of the final hold F/Z = 1/8. At its end F/Z = 1033/8000.
 * A fourth-degree Taylor upper bound on the latter mass ratio is < 88/100.
 */
static void end_force(void)
{
    const int64_t a = 1033, b = 8000;
    const int64_t den = 24*b*b*b*b;
    const int64_t high = den-24*a*b*b*b+12*a*a*b*b-4*a*a*a*b+a*a*a*a;
    GFoldProblem p = {
        {0, 0, INT64_C(21442500000)}, {0, 0, -109500000},
        0, -600000000, 9000000, 8712000, 20000000, 1, 1, 966, 1000
    };
    GFoldCertificate c = {0};
    int64_t f = 0;
    int k;
    c.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        c.sigma[k] = k < 16 ? 9375000 : (k < 31 ? 10000000 : 9900000);
        c.u[k][2] = c.sigma[k];
        if (k == 31) REQUIRE(f == 300*GFOLD_S);
        f += c.sigma[k];
    }
    REQUIRE(p.r0[2] == INT64_C(21442500000) && p.v0[2] == -109500000);
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_OK && dual_gap(&c) == 0);
    REQUIRE(88*c.sigma[31] == 100*p.amin && f*b == a*GFOLD_Z);
    REQUIRE(100*high < 88*den);
    voted(&p,&c,GFOLD_FORCE_MIN);
    ++p.amin;
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_FORCE_MIN);
    printf("End force, 100 E4 numerator %" PRId64 ", 88 denominator %" PRId64 "\n",
           100*high,88*den);
}

int main(void)
{
    int b;
    for (b = -4; b <= -2; ++b) {
        between_nodes(0,b);
        between_nodes(1,b);
    }
    end_force();
    puts("Knot and interval boundaries passed");
    return EXIT_SUCCESS;
}
