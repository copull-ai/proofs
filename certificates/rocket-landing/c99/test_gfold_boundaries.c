/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted ISO C99 regression tests. Distinguish the sampled problem from
 * continuous constraints, and bounded search from a decision procedure.
 */
#include "gfold_flight_gate.h"
#include "gfold_int_solver.h"
#include "gfold_exact_family.h"
#ifdef GFOLD_BENCHMARK
#include <time.h>
#endif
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

/* Recover the initial state by summing backward from rest at the origin.
 * Only the small, explicitly constructed sequences below reach this helper.
 */
static void anchor(GFoldProblem *p, const GFoldCertificate *c)
{
    int i,k;
    for (i = 0; i < 3; ++i) {
        int64_t r = 0, v = 0;
        for (k = GFOLD_N-1; k >= 0; --k) {
            int64_t a = c->u[k][i] - (i == 2 ? p->g0 : 0);
            r += 25*a - 10*v;
            v -= 5*a;
        }
        p->r0[i] = r;
        p->v0[i] = v;
    }
}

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

static int same(const GFoldCertificate *x, const GFoldCertificate *y)
{
    int i,k;
    for (i = 0; i < 3; ++i) if (x->d[i] != y->d[i]) return 0;
    for (k = 0; k < GFOLD_N; ++k) {
        if (x->sigma[k] != y->sigma[k]) return 0;
        for (i = 0; i < 3; ++i) if (x->u[k][i] != y->u[k][i]) return 0;
    }
    return 1;
}

static int same_report(const GFoldSolverReport *x, const GFoldSolverReport *y)
{
    return x->iterations == y->iterations && x->seed_gate == y->seed_gate
        && x->last_gate == y->last_gate && x->selected == y->selected
        && x->reason == y->reason && x->witness == y->witness && x->bound == y->bound;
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
    GFoldProblem p;
    GFoldCertificate c = {0};
    int64_t x4, z4, margin, speed, a29, mid4;
    int k;
    uint32_t status;
    gfold_default_problem(&p);
    p.g0 = 10*GFOLD_S;
    p.amin = 7*GFOLD_S;
    c.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t a = k == 29 ? 7 : (k == 30 ? b : (k == 31 ? 1 : 0));
        c.u[k][0] = side;
        c.u[k][2] = p.g0+side+a;
        c.sigma[k] = c.u[k][2]+side;
    }
    anchor(&p,&c);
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
    GFoldProblem p;
    GFoldCertificate c = {0};
    int64_t f = 0;
    int k;
    gfold_default_problem(&p);
    p.g0 = 9*GFOLD_S;
    p.amin = 8712000;
    c.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        c.sigma[k] = k < 16 ? 9375000 : (k < 31 ? 10000000 : 9900000);
        c.u[k][2] = c.sigma[k];
        if (k == 31) REQUIRE(f == 300*GFOLD_S);
        f += c.sigma[k];
    }
    anchor(&p,&c);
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

/* A fixed axis with exact norm 15625, and a nearby axis whose squared
 * norm equals 15626^2 - 26. The horizontal signs can change independently.
 */
static void make_jump(GFoldProblem *p, GFoldCertificate *c, int sx, int sy,
                      int64_t low, int64_t high, int irrational, int off_ray)
{
    const int64_t axis[3] = {584*sx,255*sy,15612+irrational};
    const int64_t n = 15625+irrational;
    int i,k;
    gfold_default_problem(p);
    for (i = 0; i < 3; ++i) c->d[i] = GFOLD_S*axis[i]/n;
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t t = k < 16 ? low : high;
        c->sigma[k] = n*t;
        for (i = 0; i < 3; ++i) c->u[k][i] = t*axis[i];
    }
    if (off_ray) {
        c->u[0][0] += sx;
        ++c->sigma[0];
    }
    anchor(p,c);
    REQUIRE(gfold_flight_gate(p,c) == GFOLD_OK);
    REQUIRE(irrational || off_ray || dual_gap(c) == 0);
}

static void jump(int sx, int sy, int64_t low, int64_t high, int irrational, int off_ray)
{
    GFoldProblem p;
    GFoldCertificate witness, u, v, zero = {0};
    GFoldSolverReport first, second;
    uint32_t status, lane;
    uint32_t method = GFOLD_NOT_CHECKED;
    make_jump(&p,&witness,sx,sy,low,high,irrational,off_ray);
    voted(&p,&witness,GFOLD_OK);
    u = witness;
    status = gfold_int_solve(&p,&u,&first);
    REQUIRE(gfold_int_solve(&p,&v,&second) == status);
    REQUIRE(same_report(&first,&second) && same(&u,&v));
    REQUIRE(first.iterations == GFOLD_SOLVER_ITERATIONS && first.seed_gate == GFOLD_FORCE_MIN);
#ifdef GFOLD_SELECTED_RAY
    if (low == 665 && !off_ray) method = GFOLD_SELECTED_RAY;
#endif
#ifdef GFOLD_SELECTED_VARYING
    if (low == 664 && !off_ray) method = GFOLD_SELECTED_VARYING;
#endif
#ifdef GFOLD_SELECTED_DIVERT
    if (off_ray) method = GFOLD_SELECTED_DIVERT;
#endif
    REQUIRE(first.selected == method);
    if (method != GFOLD_NOT_CHECKED) {
        REQUIRE(status == GFOLD_SOLVED && first.last_gate == GFOLD_OK);
        REQUIRE(first.reason == GFOLD_NO_ABORT);
        REQUIRE(gfold_flight_vote(&p,NULL,&u,&v,&lane) == GFOLD_OK && lane == 1u);
        voted(&p,&u,GFOLD_OK);
        REQUIRE(irrational || low != 665 || off_ray || same(&u,&witness));
        REQUIRE(irrational || off_ray || dual_gap(&u) == 0);
    } else {
        REQUIRE(status == GFOLD_NO_CERTIFICATE && first.reason == GFOLD_ABORT_BUDGET);
        REQUIRE(first.selected == GFOLD_NOT_CHECKED && same(&u,&zero));
        REQUIRE(gfold_flight_vote(&p,&witness,&u,&v,&lane) == GFOLD_SIGMA_RANGE);
        REQUIRE(lane == GFOLD_NO_LANE);
    }
    printf("Jump %d %d %" PRId64 " %" PRId64 " %d %d, status %" PRIu32
           ", reason %" PRIu32 ", selected %" PRIu32 ", witness gap %" PRId64 "\n",
           sx,sy,low,high,irrational,off_ray,status,first.reason,first.selected,
           dual_gap(&witness));
}

/* One-unit changes on opposite sides of a difficult, feasible input.
 * A grid obstruction is a statement only about integral commands.
 */
static void grid(int sign)
{
    GFoldProblem p;
    GFoldCertificate c, zero = {0};
    GFoldSolverReport r;
    int j;
    for (j = 0; j < 3; ++j) {
        make_jump(&p,&c,1,1,665,1200,0,0);
        p.v0[j] += sign;
        REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_OFF_GRID);
        REQUIRE(r.reason == GFOLD_ABORT_V_GRID && same(&c,&zero));
        p.v0[j] -= sign;
        p.r0[j] += sign;
        REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_OFF_GRID);
        REQUIRE(r.reason == GFOLD_ABORT_R_GRID && same(&c,&zero));
        p.r0[j] += 24*sign;
        REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_OFF_GRID);
        REQUIRE(r.reason == GFOLD_ABORT_PARITY && same(&c,&zero));
    }
}

static void stopped(void)
{
    GFoldProblem p;
    GFoldCertificate c, zero = {0};
    GFoldSolverReport r;
    make_jump(&p,&c,1,1,665,1200,0,0);
    gfold_default_problem(&p);
    p.r0[0] = p.v0[0] = 0;
    p.r0[2] = INT64_C(519400000000);
    p.v0[2] = -340000000;
    p.g0 = 1000000;
    p.amin = p.p_tilt = 1;
    REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_ITERATE_RANGE);
    REQUIRE(r.reason == GFOLD_ABORT_RANGE && r.iterations == 61u);
    REQUIRE(r.selected == GFOLD_NOT_CHECKED && same(&c,&zero));
    printf("Range exit after %" PRIu32 " iterations\n",r.iterations);
}

/* Hit each positive band boundary exactly at the end of one hold, then
 * cross by one unit. The original left-endpoint comparison still passes.
 */
static void lower_band(int j, int extra)
{
    const int64_t value[3] = {9000000,13000000,15000000};
    const int64_t factor[3] = {93,88,82};
    const int64_t boundary = (j+1)*150*GFOLD_S;
    const int k = 14+5*j;
    const int64_t t = value[j], first = boundary-t+extra;
    GFoldProblem p;
    GFoldCertificate c = {0};
    int i;
    gfold_default_problem(&p);
    p.g0 = 9*GFOLD_S;
    p.amin = factor[j]*t/100;
    c.d[2] = GFOLD_S;
    for (i = 0; i < GFOLD_N; ++i) {
        c.sigma[i] = i < k ? first/k+(i < first%k) : (i == k ? t : 16*GFOLD_S);
        c.u[i][2] = c.sigma[i];
    }
    anchor(&p,&c);
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_OK);
    voted(&p,&c,extra ? GFOLD_FORCE_MIN : GFOLD_OK);
    ++p.amin;
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_FORCE_MIN);
    voted(&p,&c,GFOLD_FORCE_MIN);
}

/* At hold k set F = boundary + k or F = boundary + k + 1. In the first
 * case subtracting k still selects the larger upper factor. The k earlier
 * slacks each exceed their true norm by strictly less than one unit.
 */
static void upper_band(int j, int extra, int raise)
{
    const int64_t value[3] = {10100000,16100000,20400000};
    const int64_t factor[3] = {100,94,89};
    const int64_t boundary = (j+1)*150*GFOLD_S;
    const int k = 15+5*j;
    const int64_t t = value[j];
    GFoldProblem p;
    GFoldCertificate c = {0};
    int i;
    gfold_default_problem(&p);
    p.g0 = 9*GFOLD_S;
    p.amin = 6*GFOLD_S;
    p.amax = factor[j]*t/100;
    c.d[2] = GFOLD_S;
    REQUIRE(boundary%k == 0);
    for (i = 0; i < GFOLD_N; ++i) {
        c.u[i][0] = i < k;
        c.u[i][2] = i == k ? t+raise : boundary/k+(i == 0 ? extra : 0);
        c.sigma[i] = c.u[i][2]+c.u[i][0];
    }
    anchor(&p,&c);
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_OK);
    voted(&p,&c,!extra && raise ? GFOLD_FORCE_MAX : GFOLD_OK);
}

static void accepted(const char *id, const GFoldProblem *p)
{
    GFoldCertificate c;
    GFoldSolverReport r;
    REQUIRE(gfold_int_solve(p,&c,&r) == GFOLD_SOLVED);
    REQUIRE(gfold_flight_gate(p,&c) == GFOLD_OK);
    voted(p,&c,GFOLD_OK);
    printf("%s, selected %" PRIu32 ", gap %" PRId64 "\n",id,r.selected,dual_gap(&c));
}

/* A tighter glide slope can exclude all remaining search profiles
 * despite a valid exact solution. Likewise for a tight dry limit on a
 * noncollinear profile. Reject a stale packet on either limit.
 */
static void undecided(const GFoldProblem *p, const GFoldCertificate *expected)
{
    GFoldCertificate output = *expected, zero = {0};
    GFoldSolverReport r;
    voted(p,expected,GFOLD_OK);
    REQUIRE(gfold_int_solve(p,&output,&r) == GFOLD_NO_CERTIFICATE);
    REQUIRE(r.iterations == GFOLD_SOLVER_ITERATIONS && r.reason == GFOLD_ABORT_BUDGET);
    REQUIRE(r.selected == GFOLD_NOT_CHECKED && same(&output,&zero));
    REQUIRE(!r.witness && !r.bound);
    printf("Undecided with accepted packet, slope 1/%" PRId64
           ", dry %" PRId64 ", witness gap %" PRId64 "\n",
           p->q_gs,p->z_dry,dual_gap(expected));
}

static void additional_profiles(void)
{
    GFoldProblem p;
    GFoldCertificate c, expected;
    GFoldSolverReport r;
    gfold_default_problem(&p);
    p.v0[1] = 4*GFOLD_S;
    p.r0[2] = INT64_C(46400000000);
    p.amin = 4749980;
    p.amax = 11874950;
    REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_SOLVED);
    REQUIRE(r.seed_gate == GFOLD_LINEAR_MAX && r.last_gate == GFOLD_LINEAR_MAX);
    REQUIRE(r.selected == 92u && c.sigma[0] == p.amax);
    voted(&p,&c,GFOLD_OK);
    printf("Binding, selected %" PRIu32 ", gap %" PRId64 "\n",r.selected,dual_gap(&c));
    make_jump(&p,&expected,1,1,664,1280,0,0);
#ifdef GFOLD_SELECTED_DIVERT
    for (int sign = -1; sign <= 1; sign += 2) {
        p.v0[1] = -39657600+sign*16*GFOLD_S;
        REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_SOLVED);
        REQUIRE(r.selected == GFOLD_SELECTED_DIVERT && r.last_gate == GFOLD_OK);
        voted(&p,&c,GFOLD_OK);
        printf("Transverse %d, selected %" PRIu32 ", gap %" PRId64 "\n",
               sign,r.selected,dual_gap(&c));
    }
    p.v0[1] = -39657600;
#endif
#ifdef GFOLD_SELECTED_VARYING
    p.q_gs = 3;
    voted(&p,&expected,GFOLD_OK);
    REQUIRE(gfold_int_solve(&p,&c,&r) == GFOLD_SOLVED);
    REQUIRE(r.selected == GFOLD_SELECTED_VARYING && dual_gap(&c) == 0);
    voted(&p,&c,GFOLD_OK);
    printf("Slope 1/3, selected %" PRIu32 ", gap %" PRId64 "\n",r.selected,dual_gap(&c));
#endif
    p.q_gs = 4;
    undecided(&p,&expected);
    p.q_gs = 9;
    undecided(&p,&expected);
    make_jump(&p,&expected,1,1,665,1200,0,1);
    p.z_dry = -466250001;
    undecided(&p,&expected);
}

static void examples(void)
{
    GFoldProblem p;
    GFoldCertificate c;
    int64_t coeff[GFOLD_N];
    int i,k;
    gfold_default_problem(&p);
    accepted("Reference",&p);
    for (i = 1; i <= 7; ++i) {
        p.v0[1] = 2*i*GFOLD_S;
        accepted("Lateral",&p);
    }
    p.v0[1] = 4*GFOLD_S;
    p.r0[2] = 32*GFOLD_S*1450;
    p.amin = 4749600;
    p.amax = 11874000;
    accepted("Active bound",&p);
    for (i = 0; i < 2; ++i) {
        for (k = 0; k < GFOLD_N; ++k) coeff[k] = 748+i*(2*k-31);
        REQUIRE(gfold_exact_example(coeff,&p,&c) == GFOLD_OK);
        voted(&p,&c,GFOLD_OK);
        accepted(i ? "Affine" : "Constant",&p);
    }
#ifdef GFOLD_SELECTED_RAY
    make_jump(&p,&c,1,1,665,1200,0,0);
    accepted("Jump",&p);
#endif
}

#ifdef GFOLD_BENCHMARK
enum { BATCHES = 9, CALLS = 32768 };

static void benchmark(int extended, int voting)
{
    GFoldProblem p;
    GFoldCertificate a,b,c;
    GFoldSolverReport r;
    uint32_t (*volatile single)(const GFoldProblem *, const GFoldCertificate *);
    uint32_t (*volatile triple)(const GFoldProblem *, const GFoldCertificate *,
                                const GFoldCertificate *, const GFoldCertificate *,
                                uint32_t *);
    uint64_t ns[BATCHES];
    int i;
    single = extended ? gfold_flight_gate_continuous : gfold_flight_gate;
    triple = extended ? gfold_flight_vote_continuous : gfold_flight_vote;
    gfold_default_problem(&p);
    REQUIRE(gfold_int_solve(&p,&b,&r) == GFOLD_SOLVED);
    c = a = b;
    a.d[2] = INT64_MIN;
    REQUIRE(CLOCKS_PER_SEC > 0 && (uint64_t)CLOCKS_PER_SEC <= UINT64_MAX/CALLS);
    for (i = 0; i < BATCHES; ++i) {
        int k;
        uint32_t status = 0;
        uint64_t ticks;
        clock_t begin = clock(), end;
        if (voting) {
            for (k = 0; k < CALLS; ++k) {
                uint32_t lane;
                status |= triple(&p,&a,&b,&c,&lane);
                status |= lane ^ UINT32_C(1);
            }
        } else {
            for (k = 0; k < CALLS; ++k) status |= single(&p,&b);
        }
        end = clock();
        REQUIRE(!status && begin != (clock_t)-1 && end != (clock_t)-1 && end > begin);
        ticks = (uint64_t)end-(uint64_t)begin;
        REQUIRE(ticks <= UINT64_MAX/UINT64_C(1000000000));
        ns[i] = ticks*UINT64_C(1000000000)/((uint64_t)CLOCKS_PER_SEC*CALLS);
        printf("Batch %d, %" PRIu64 " ticks, %" PRIu64 " ns/call\n",i+1,ticks,ns[i]);
        for (k = i; k > 0 && ns[k] < ns[k-1]; --k) {
            uint64_t t = ns[k];
            ns[k] = ns[k-1];
            ns[k-1] = t;
        }
    }
    printf("%s %s, %d calls/batch, %" PRIu64 " ticks/s, min/median/max %" PRIu64
           "/%" PRIu64 "/%" PRIu64 " ns/call\n",extended ? "Continuous" : "Discrete",
           voting ? "vote" : "gate",CALLS,(uint64_t)CLOCKS_PER_SEC,
           ns[0],ns[BATCHES/2],ns[BATCHES-1]);
}
#endif

int main(void)
{
    int b,sx,sy;
    for (b = -4; b <= -2; ++b) {
        between_nodes(0,b);
        between_nodes(1,b);
    }
    end_force();
    for (b = 0; b < 3; ++b) {
        lower_band(b,0);
        lower_band(b,1);
        upper_band(b,0,0);
        upper_band(b,0,1);
        upper_band(b,1,0);
        upper_band(b,1,1);
    }
    examples();
    additional_profiles();
    for (sx = -1; sx <= 1; sx += 2) {
        grid(sx);
        for (sy = -1; sy <= 1; sy += 2) {
            jump(sx,sy,665,1200,0,0);
            jump(sx,sy,665,1200,1,0);
            jump(sx,sy,665,1200,0,1);
            jump(sx,sy,664,1280,0,0);
            jump(sx,sy,665,1280,0,0);
        }
    }
    stopped();
    puts("Boundary comparisons passed");
#ifdef GFOLD_BENCHMARK
    benchmark(0,0);
    benchmark(1,0);
    benchmark(0,1);
    benchmark(1,1);
#endif
    return EXIT_SUCCESS;
}
