/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted ISO C99 test driver. Define GFOLD_WITH_SOLVER to add solver tests.
 * Define GFOLD_BENCHMARK for processor time on the host. GFOLD_TRACE emits
 * the complete numerical results for comparison across implementations.
 */
#include "gfold_flight_gate.h"
#include <inttypes.h>
#include <stdio.h>
#ifdef GFOLD_WITH_SOLVER
#include "gfold_int_solver.h"
#include "gfold_example.h"
#endif
#ifdef GFOLD_BENCHMARK
#include <time.h>
#endif

typedef struct {
    GFoldProblem p;
    GFoldCertificate c;
} Sample;

typedef struct {
    uint32_t checks, rejected, errors, seen;
} Counts;

static void expect(Counts *s, const char *name, uint32_t got, uint32_t want)
{
    ++s->checks;
    if (got != want) {
        printf("Failure %" PRIu32 " (%s), got %" PRIu32 ", expected %" PRIu32 "\n",
               s->checks,name,got,want);
        ++s->errors;
    }
#ifdef GFOLD_TRACE
    printf("%" PRIu32 " %s %" PRIu32 "\n",s->checks,name,got);
#endif
}

static void result(Counts *s, const char *name, uint32_t got, uint32_t want)
{
    expect(s,name,got,want);
    if (got != GFOLD_OK) ++s->rejected;
    if (got <= GFOLD_NO_MAJORITY) s->seen |= UINT32_C(1) << got;
}

static void trial(Counts *s, const char *name, const Sample *x, uint32_t want)
{
    result(s,name,gfold_flight_gate(&x->p,&x->c),want);
}

/* For constant net acceleration a the endpoint equations give
 * v0=-160 a, r0=25600 a in the input units. */
static Sample constant(int64_t ux, int64_t uz, int64_t slack, int64_t g,
                       int64_t dx, int64_t dz)
{
    Sample a = {0};
    int i;
    a.p.r0[0] = 25600*ux;
    a.p.r0[2] = 25600*(uz-g);
    a.p.v0[0] = -160*ux;
    a.p.v0[2] = -160*(uz-g);
    a.p.g0 = g;
    a.p.z_dry = -600*GFOLD_S;
    a.p.amin = 8*GFOLD_S;
    a.p.amax = 20*GFOLD_S;
    a.p.p_gs = 1;
    a.p.q_gs = 1;
    a.p.p_tilt = 966;
    a.p.q_tilt = 1000;
    for (i = 0; i < GFOLD_N; ++i) {
        a.c.u[i][0] = ux;
        a.c.u[i][2] = uz;
        a.c.sigma[i] = slack;
    }
    a.c.d[0] = dx;
    a.c.d[2] = dz;
    return a;
}

static Sample standard_case(void)
{
    return constant(437500,11685000,11693188,9810000,37414,999299);
}

static Sample vertical(int64_t speed_change)
{
    return constant(0,speed_change,speed_change,9810000,0,GFOLD_S);
}

static void ends(Counts *s, Sample *x, int64_t *value, uint32_t want)
{
    int64_t save = *value;
    *value = INT64_MIN;
    trial(s,"minimum signed input",x,want);
    *value = INT64_MAX;
    trial(s,"maximum signed input",x,want);
    *value = save;
}

static void extreme_inputs(Counts *s)
{
    Sample x = standard_case();
    int i, k;
    for (i = 0; i < 3; ++i) {
        ends(s,&x,&x.p.r0[i],GFOLD_STATE_RANGE);
        ends(s,&x,&x.p.v0[i],GFOLD_STATE_RANGE);
        ends(s,&x,&x.c.d[i],GFOLD_DUAL_RANGE);
    }
    ends(s,&x,&x.p.z0,GFOLD_LOG_RANGE);
    ends(s,&x,&x.p.z_dry,GFOLD_LOG_RANGE);
    ends(s,&x,&x.p.g0,GFOLD_PARAMETER_RANGE);
    ends(s,&x,&x.p.amin,GFOLD_PARAMETER_RANGE);
    ends(s,&x,&x.p.amax,GFOLD_PARAMETER_RANGE);
    ends(s,&x,&x.p.p_gs,GFOLD_RATIO_RANGE);
    ends(s,&x,&x.p.q_gs,GFOLD_RATIO_RANGE);
    ends(s,&x,&x.p.p_tilt,GFOLD_RATIO_RANGE);
    ends(s,&x,&x.p.q_tilt,GFOLD_RATIO_RANGE);
    for (k = 0; k < GFOLD_N; ++k) {
        for (i = 0; i < 3; ++i) ends(s,&x,&x.c.u[k][i],GFOLD_CONTROL_RANGE);
        ends(s,&x,&x.c.sigma[k],GFOLD_SIGMA_RANGE);
    }
}

static void invalid_parameters(Counts *s)
{
    Sample x = standard_case();
    result(s,"null problem",gfold_flight_gate(NULL,&x.c),GFOLD_NULL);
    result(s,"null packet",gfold_flight_gate(&x.p,NULL),GFOLD_NULL);
    x.p.z_dry = 1;
    trial(s,"dry above initial",&x,GFOLD_LOG_RANGE);
    x.p.z_dry = -GFOLD_MAX_BURN-1;
    trial(s,"burn above range",&x,GFOLD_LOG_RANGE);
    x = standard_case();
    x.p.g0 = 0;
    trial(s,"gravity sign",&x,GFOLD_PARAMETER_RANGE);
    x.p.g0 = GFOLD_MAX_GRAVITY+1;
    trial(s,"gravity bound",&x,GFOLD_PARAMETER_RANGE);
    x = standard_case();
    x.p.amin = 0;
    trial(s,"minimum thrust sign",&x,GFOLD_PARAMETER_RANGE);
    x.p.amin = x.p.amax+1;
    trial(s,"unordered limits",&x,GFOLD_PARAMETER_RANGE);
    x = standard_case();
    x.p.p_gs = 0;
    trial(s,"glide numerator",&x,GFOLD_RATIO_RANGE);
    x.p.p_gs = 1;
    x.p.q_gs = 0;
    trial(s,"glide denominator",&x,GFOLD_RATIO_RANGE);
    x = standard_case();
    x.p.p_tilt = x.p.q_tilt;
    trial(s,"empty tilt range",&x,GFOLD_RATIO_RANGE);
    x.p.p_tilt = 0;
    trial(s,"tilt sign",&x,GFOLD_RATIO_RANGE);
}

static void local_conditions(Counts *s)
{
    Sample x = standard_case();
    trial(s,"reference",&x,GFOLD_OK);
    --x.c.sigma[31];
    trial(s,"last slack too small",&x,GFOLD_CONE);
    x.c.sigma[31] += 2;
    trial(s,"last slack too large",&x,GFOLD_SLACK);
    x = vertical(12*GFOLD_S);
    trial(s,"exact cone",&x,GFOLD_OK);
    x.c.u[0][1] = 1;
    trial(s,"one squared unit beyond cone",&x,GFOLD_CONE);
    x.c.u[0][1] = 0;
    ++x.c.sigma[0];
    trial(s,"one unit beyond minimum slack",&x,GFOLD_SLACK);
    x.c.sigma[0] = 0;
    trial(s,"zero slack",&x,GFOLD_SIGMA_RANGE);
    x.c.sigma[0] = -1;
    trial(s,"negative slack",&x,GFOLD_SIGMA_RANGE);
    x = standard_case();
    x.p.amin = x.c.sigma[0]+1;
    trial(s,"linear minimum",&x,GFOLD_LINEAR_MIN);
    x.p.amin = 8*GFOLD_S;
    x.p.amax = x.c.sigma[0]-1;
    trial(s,"linear maximum",&x,GFOLD_LINEAR_MAX);
    x = standard_case();
    x.p.r0[2] = -1;
    trial(s,"negative altitude",&x,GFOLD_GROUND);
    x = standard_case();
    x.p.p_gs = 1;
    x.p.q_gs = 5;
    trial(s,"outside glide cone",&x,GFOLD_GLIDE);
}

static void equality_cases(Counts *s)
{
    Sample x = constant(3500000,12000000,12500000,8500000,280000,960000);
    x.p.p_tilt = 24;
    x.p.q_tilt = 25;
    trial(s,"glide and tilt equalities",&x,GFOLD_OK);
    x.p.r0[1] = 1;
    trial(s,"one squared unit beyond glide",&x,GFOLD_GLIDE);
    x.p.r0[1] = 0;
    x.p.p_gs = x.p.q_gs = 1000;
    trial(s,"scaled glide equality",&x,GFOLD_OK);
    --x.c.u[0][2];
    trial(s,"tilt short by one unit",&x,GFOLD_TILT);
    x = standard_case();
    x.p.z_dry = -32*x.c.sigma[0];
    trial(s,"dry limit equality",&x,GFOLD_OK);
    ++x.p.z_dry;
    trial(s,"dry limit short by one unit",&x,GFOLD_DRY);
    x = standard_case();
    x.p.z0 = GFOLD_MAX_LOG;
    x.p.z_dry = GFOLD_MAX_LOG-GFOLD_MAX_BURN;
    trial(s,"maximum initial log mass",&x,GFOLD_OK);
    x.p.z_dry = -GFOLD_MAX_LOG;
    x.p.z0 = -GFOLD_MAX_LOG+GFOLD_MAX_BURN;
    trial(s,"minimum dry log mass",&x,GFOLD_OK);
    x = standard_case();
    ++x.p.r0[2];
    trial(s,"terminal position residual",&x,GFOLD_TERMINAL_POSITION);
    x.p.r0[2] -= 321;
    ++x.p.v0[2];
    trial(s,"terminal velocity residual",&x,GFOLD_TERMINAL_VELOCITY);
}

static void dual_cases(Counts *s)
{
    Sample x = vertical(12*GFOLD_S);
    x.c.d[1] = 1;
    trial(s,"one squared unit beyond dual ball",&x,GFOLD_DUAL_BALL);
    x.c.d[1] = 0;
    x.c.d[2] = 0;
    trial(s,"zero direction",&x,GFOLD_DUAL_SIGN);
    x.c.d[2] = -GFOLD_S;
    trial(s,"opposite direction",&x,GFOLD_DUAL_SIGN);
    x.c.d[2] = GFOLD_S-99;
    trial(s,"just inside gap",&x,GFOLD_OK);
    --x.c.d[2];
    trial(s,"just outside gap",&x,GFOLD_GAP);
    x = constant(169709,12000000,12001200,9810000,0,GFOLD_S);
    trial(s,"strict gap equality",&x,GFOLD_GAP);
    --x.c.d[2];
    x.c.d[0] = 70;
    trial(s,"gap one direction unit below pass",&x,GFOLD_GAP);
    ++x.c.d[0];
    trial(s,"gap one direction unit above failure",&x,GFOLD_OK);
}

/* A deliberately invalid next slack isolates the requested force test.
 * The old band still applies at the endpoint, the next starts one unit later.
 */
static void force_lower(Counts *s)
{
    const int64_t lo[3] = {93,88,82};
    int i;
    for (i = 0; i < 3; ++i) {
        int k = 10*(i+1);
        Sample x = vertical(15*GFOLD_S);
        x.p.amin = lo[i]*150000;
        x.c.sigma[k+1] = 0;
        trial(s,"force lower equality through boundary",&x,GFOLD_SIGMA_RANGE);
        ++x.c.u[0][2];
        ++x.c.sigma[0];
        trial(s,"next lower enclosure",&x,GFOLD_FORCE_MIN);
    }
    {
        Sample x = vertical(15*GFOLD_S);
        x.p.amin = 77*150000;
        trial(s,"fourth lower equality",&x,GFOLD_OK);
        ++x.p.amin;
        trial(s,"fourth lower miss",&x,GFOLD_FORCE_MIN);
    }
}

static void force_upper(Counts *s)
{
    const int64_t hi[4] = {100,94,89,83};
    int i;
    for (i = 0; i < 4; ++i) {
        int k = i == 3 ? 30 : 10*(i+1);
        int64_t command = (i == 3 ? 20 : 18)*GFOLD_S;
        Sample x = vertical(i == 3 ? 16500000 : 15000000);
        x.c.u[k][2] = command;
        x.c.sigma[k] = command;
        x.c.sigma[k+1] = 0;
        x.p.amax = (command/100)*hi[i];
        trial(s,"force upper equality",&x,GFOLD_SIGMA_RANGE);
        --x.p.amax;
        trial(s,"force upper miss",&x,GFOLD_FORCE_MAX);
        if (i < 3) {
            ++x.c.u[0][2];
            ++x.c.sigma[0];
            trial(s,"next upper enclosure",&x,GFOLD_SIGMA_RANGE);
        }
    }
}

/* Independent schoolbook products in base 10000. Each coefficient gets
 * at most ten products below 10^8 before carry propagation. */
static void add_square(uint64_t a[10], uint64_t x)
{
    uint64_t d[5];
    int i, j;
    for (i = 0; i < 5; ++i) {
        d[i] = x % 10000u;
        x /= 10000u;
    }
    for (i = 0; i < 5; ++i) {
        for (j = 0; j < 5; ++j) a[i+j] += d[i]*d[j];
    }
    for (i = 0; i < 9; ++i) {
        a[i+1] += a[i]/10000u;
        a[i] %= 10000u;
    }
}

static uint32_t first_position(const GFoldProblem *p)
{
    uint64_t l[10] = {0}, r[10] = {0};
    int i;
    for (i = 0; i < 2; ++i) {
        int64_t a = p->q_gs * p->r0[i];
        add_square(l,(uint64_t)(a < 0 ? -a : a));
    }
    add_square(r,(uint64_t)(p->p_gs * p->r0[2]));
    for (i = 9; i >= 0; --i) {
        if (l[i] > r[i]) return GFOLD_GLIDE;
        if (l[i] < r[i]) break;
    }
    return GFOLD_SIGMA_RANGE;
}

static int64_t sample_value(uint64_t *state, uint64_t limit)
{
    *state = *state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
    return (int64_t)(*state % limit);
}

static void wide_positions(Counts *s)
{
    uint64_t seed = 731u;
    Sample x = standard_case();
    int k;
    x.c.sigma[0] = 0;
    x.p.r0[0] = -GFOLD_MAX_POSITION;
    x.p.r0[2] = GFOLD_MAX_POSITION;
    x.p.p_gs = x.p.q_gs = GFOLD_MAX_RATIO;
    trial(s,"maximum glide equality",&x,GFOLD_SIGMA_RANGE);
    x.p.r0[1] = 1;
    trial(s,"maximum glide just exceeded",&x,GFOLD_GLIDE);
    for (k = 0; k < 4096; ++k) {
        x.p.r0[0] = -sample_value(&seed,UINT64_C(10000000000001));
        x.p.r0[1] = sample_value(&seed,UINT64_C(10000000000001));
        x.p.r0[2] = sample_value(&seed,UINT64_C(10000000000001));
        x.p.p_gs = 1+sample_value(&seed,1000);
        x.p.q_gs = 1+sample_value(&seed,1000);
        expect(s,"independent glide comparison",gfold_flight_gate(&x.p,&x.c),
               first_position(&x.p));
    }
}

static void vote(Counts *s, const GFoldProblem *p, const GFoldCertificate *a,
                 const GFoldCertificate *b, const GFoldCertificate *c,
                 uint32_t want, uint32_t index)
{
    uint32_t chosen = 100;
    uint32_t status = gfold_flight_vote(p,a,b,c,&chosen);
    result(s,"vote",status,want);
    expect(s,"chosen lane",chosen,index);
}

static void voting(Counts *s)
{
    Sample x = standard_case();
    GFoldCertificate *a = &x.c, b = x.c, c = x.c;
    uint32_t none = GFOLD_NO_LANE;
    vote(s,&x.p,a,&b,&c,GFOLD_OK,0);
    vote(s,NULL,a,&b,&c,GFOLD_NULL,none);
    result(s,"missing output",gfold_flight_vote(&x.p,a,&b,&c,NULL),GFOLD_NULL);
    vote(s,&x.p,NULL,&b,&c,GFOLD_OK,1);
    vote(s,&x.p,NULL,NULL,&c,GFOLD_NO_MAJORITY,none);
    --b.d[0];
    --c.d[2];
    trial(s,"first distinct valid packet",&x,GFOLD_OK);
    result(s,"second distinct valid packet",gfold_flight_gate(&x.p,&b),GFOLD_OK);
    result(s,"third distinct valid packet",gfold_flight_gate(&x.p,&c),GFOLD_OK);
    vote(s,&x.p,a,&b,&c,GFOLD_NO_MAJORITY,none);
    b = *a;
    c = *a;
    --b.sigma[31];
    vote(s,&x.p,a,&b,&c,GFOLD_OK,0);
    vote(s,&x.p,&b,a,&c,GFOLD_OK,1);
    vote(s,&x.p,a,&c,&b,GFOLD_OK,0);
    ++c.u[31][1];
    vote(s,&x.p,a,&b,&c,GFOLD_NO_MAJORITY,none);
    c = b;
    vote(s,&x.p,a,&b,&c,GFOLD_CONE,none);
}

/* (584,255,15612) has length 15625. Factors 748 and 64 give the
 * control and direction respectively, with exact primal-dual equality.
 */
static Sample exact_three_axis(void)
{
    Sample x = constant(436832,11677776,11687500,9810000,37376,999168);
    int k;
    x.p.r0[1] = INT64_C(4882944000);
    x.p.v0[1] = -30518400;
    x.c.d[1] = 16320;
    for (k = 0; k < GFOLD_N; ++k) x.c.u[k][1] = 190740;
    return x;
}

static void additional_boundaries(Counts *s)
{
    Sample x = exact_three_axis();
    trial(s,"three-axis equality",&x,GFOLD_OK);
    ++x.c.d[1];
    trial(s,"three-axis dual excess",&x,GFOLD_DUAL_BALL);
    x = exact_three_axis();
    --x.c.u[30][0];
    trial(s,"late acceleration perturbation",&x,GFOLD_GLIDE);
    x = vertical(12*GFOLD_S);
    x.p.amin = 11160000;
    x.c.u[0][0] = 1;
    --x.c.u[0][2];
    trial(s,"lower limit must use actual vector",&x,GFOLD_FORCE_MIN);
    x = standard_case();
    x.c.u[0][0] = x.c.u[0][1] = x.c.u[0][2] = GFOLD_MAX_CONTROL;
    x.c.sigma[0] = GFOLD_MAX_CONTROL;
    trial(s,"cone before force scaling",&x,GFOLD_CONE);
    x.c.u[0][0] = x.c.u[0][1] = 0;
    trial(s,"largest axial command",&x,GFOLD_LINEAR_MAX);
    x = standard_case();
    x.p.v0[0] = GFOLD_MAX_VELOCITY;
    trial(s,"glide violation after start",&x,GFOLD_GLIDE);
    x = standard_case();
    x.p.v0[2] = -GFOLD_MAX_VELOCITY;
    trial(s,"ground violation after start",&x,GFOLD_GROUND);
    x = standard_case();
    x.p.r0[0] = x.p.r0[2] = GFOLD_MAX_POSITION;
    x.p.r0[1] = -GFOLD_MAX_POSITION;
    x.p.v0[0] = x.p.v0[2] = GFOLD_MAX_VELOCITY;
    x.p.v0[1] = -GFOLD_MAX_VELOCITY;
    x.p.p_gs = GFOLD_MAX_RATIO;
    x.p.g0 = GFOLD_MAX_GRAVITY;
    trial(s,"maximum accepted state magnitudes",&x,GFOLD_TERMINAL_POSITION);
}

static void every_interval(Counts *s)
{
    Sample x = vertical(12*GFOLD_S);
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        x.c.u[k][1] = 1;
        trial(s,"one-unit cone error by interval",&x,GFOLD_CONE);
        x.c.u[k][1] = 0;
        ++x.c.sigma[k];
        trial(s,"one-unit slack error by interval",&x,GFOLD_SLACK);
        --x.c.sigma[k];
    }
}

static void gate_tests(Counts *s)
{
    invalid_parameters(s);
    local_conditions(s);
    equality_cases(s);
    dual_cases(s);
    force_lower(s);
    force_upper(s);
    additional_boundaries(s);
    every_interval(s);
    extreme_inputs(s);
    wide_positions(s);
    voting(s);
    expect(s,"status coverage",s->seen,(UINT32_C(1) << (GFOLD_NO_MAJORITY+1))-1u);
    printf("Gate and vote checks %" PRIu32 ", expected rejections observed %" PRIu32
           ", status mask %08" PRIx32 "\n",s->checks,s->rejected,s->seen);
}

#ifdef GFOLD_WITH_SOLVER
#ifdef GFOLD_TRACE
static void trace_packet(const GFoldCertificate *c, const GFoldSolverReport *r)
{
    int k;
    printf("direction %" PRId64 " %" PRId64 " %" PRId64 "\n",c->d[0],c->d[1],c->d[2]);
    for (k = 0; k < GFOLD_N; ++k) {
        printf("%d %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n",k,
               c->u[k][0],c->u[k][1],c->u[k][2],c->sigma[k]);
    }
    printf("report %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32 " %" PRIu32
           " %" PRId64 " %" PRId64 "\n",r->iterations,r->seed_gate,r->last_gate,
           r->selected,r->reason,r->witness,r->bound);
}
#endif

static void solver_success(Counts *s, int64_t side)
{
    GFoldProblem p;
    GFoldCertificate a, b;
    GFoldSolverReport r;
    uint32_t status;
    gfold_default_problem(&p);
    p.v0[1] = side;
    status = gfold_int_solve(&p,&a,&r);
    expect(s,"solved",status,GFOLD_SOLVED);
    if (status != GFOLD_SOLVED) return;
    expect(s,"solver gate",gfold_flight_gate(&p,&a),GFOLD_OK);
    expect(s,"solver iterations",(uint32_t)(r.iterations <= GFOLD_SOLVER_ITERATIONS),1);
    expect(s,"solver incumbent",(uint32_t)(r.selected <= r.iterations),1);
    if (side != 0) {
        expect(s,"lateral variation",(uint32_t)(a.u[0][1] != a.u[31][1]),1);
    }
#ifdef GFOLD_TRACE
    trace_packet(&a,&r);
#endif
    status = gfold_int_solve(&p,&b,&r);
    expect(s,"repeat solver",status,GFOLD_SOLVED);
    if (status == GFOLD_SOLVED) vote(s,&p,&a,&b,NULL,GFOLD_OK,0);
}

static void solver_stop(Counts *s, GFoldProblem p, uint32_t want, uint32_t why)
{
    Sample x = standard_case();
    GFoldSolverReport r;
    uint32_t status = gfold_int_solve(&p,&x.c,&r);
    expect(s,"solver exit",status,want);
    expect(s,"solver reason",r.reason,why);
    expect(s,"unusable on rejection",(uint32_t)(gfold_flight_gate(&p,&x.c) != GFOLD_OK),1);
    expect(s,"stop bound",(uint32_t)(r.iterations <= GFOLD_SOLVER_ITERATIONS),1);
    if (status == GFOLD_INFEASIBLE) {
        expect(s,"strict separation",(uint32_t)(r.witness > r.bound),1);
    }
    if (status == GFOLD_NO_CERTIFICATE) {
        expect(s,"finite budget",r.iterations,GFOLD_SOLVER_ITERATIONS);
    }
#ifdef GFOLD_TRACE
    trace_packet(&x.c,&r);
#endif
}

static void solver_failures(Counts *s)
{
    GFoldProblem p;
    gfold_default_problem(&p);
    p.r0[0] = p.r0[2]+1;
    solver_stop(s,p,GFOLD_INFEASIBLE,GFOLD_ABORT_INITIAL);
    gfold_default_problem(&p);
    p.z_dry = -200*GFOLD_S;
    solver_stop(s,p,GFOLD_INFEASIBLE,GFOLD_ABORT_MIN_BURN);
    gfold_default_problem(&p);
    p.v0[2] = -2500*GFOLD_S;
    solver_stop(s,p,GFOLD_INFEASIBLE,GFOLD_ABORT_IMPULSE);
    gfold_default_problem(&p);
    p.r0[2] = INT64_C(750000000000);
    solver_stop(s,p,GFOLD_INFEASIBLE,GFOLD_ABORT_MOMENT);
    gfold_default_problem(&p);
    p.v0[0] = -700*GFOLD_S;
    solver_stop(s,p,GFOLD_INFEASIBLE,GFOLD_ABORT_TILT);
    gfold_default_problem(&p);
    ++p.v0[0];
    solver_stop(s,p,GFOLD_OFF_GRID,GFOLD_ABORT_V_GRID);
    gfold_default_problem(&p);
    ++p.r0[0];
    solver_stop(s,p,GFOLD_OFF_GRID,GFOLD_ABORT_R_GRID);
    p.r0[0] += 24;
    solver_stop(s,p,GFOLD_OFF_GRID,GFOLD_ABORT_PARITY);
    gfold_default_problem(&p);
    p.v0[1] = 16*GFOLD_S;
    solver_stop(s,p,GFOLD_NO_CERTIFICATE,GFOLD_ABORT_BUDGET);
}

static void solver_exact(Counts *s)
{
    Sample x = exact_three_axis();
    GFoldCertificate a;
    GFoldSolverReport r;
    uint32_t status = gfold_int_solve(&x.p,&a,&r);
    expect(s,"exact three-axis solution",status,GFOLD_SOLVED);
    if (status != GFOLD_SOLVED) return;
    vote(s,&x.p,&x.c,&a,NULL,GFOLD_OK,0);
#ifdef GFOLD_TRACE
    trace_packet(&a,&r);
#endif
}

static void solver_tests(Counts *s)
{
    Sample x = standard_case();
    GFoldSolverReport r;
    uint32_t before = s->checks;
    int i;
    expect(s,"missing input",gfold_int_solve(NULL,&x.c,&r),GFOLD_SOLVER_NULL);
    expect(s,"missing packet",gfold_int_solve(&x.p,NULL,&r),GFOLD_SOLVER_NULL);
    expect(s,"missing report",gfold_int_solve(&x.p,&x.c,NULL),GFOLD_SOLVER_NULL);
    x.p.g0 = INT64_MIN;
    expect(s,"invalid gravity",gfold_int_solve(&x.p,&x.c,&r),GFOLD_INVALID_PROBLEM);
    for (i = 0; i <= 7; ++i) solver_success(s,(2*i)*GFOLD_S);
    solver_exact(s);
    solver_failures(s);
    printf("Solver checks %" PRIu32 "\n",s->checks - before);
}
#endif

#ifdef GFOLD_BENCHMARK
enum { BATCHES = 9, CALLS = 32768 };

static int benchmark(void)
{
    Sample x = standard_case();
    uint32_t (*volatile invoke)(const GFoldProblem *, const GFoldCertificate *);
    uint64_t ns[BATCHES];
    int i;
    invoke = gfold_flight_gate;
    if (CLOCKS_PER_SEC <= 0 || (uint64_t)CLOCKS_PER_SEC > UINT64_MAX/CALLS) return 1;
    for (i = 0; i < BATCHES; ++i) {
        int k;
        uint32_t status = 0;
        uint64_t ticks;
        clock_t begin = clock(), end;
        for (k = 0; k < CALLS; ++k) status |= invoke(&x.p,&x.c);
        end = clock();
        if (status || begin == (clock_t)-1 || end == (clock_t)-1 || end <= begin) return 1;
        ticks = (uint64_t)end - (uint64_t)begin;
        if (ticks > UINT64_MAX/UINT64_C(1000000000)) return 1;
        ns[i] = ticks*UINT64_C(1000000000)/((uint64_t)CLOCKS_PER_SEC*CALLS);
        printf("Batch %d, %" PRIu64 " ticks, %" PRIu64 " ns/call\n",i+1,ticks,ns[i]);
        for (k = i; k > 0 && ns[k] < ns[k-1]; --k) {
            uint64_t t = ns[k];
            ns[k] = ns[k-1];
            ns[k-1] = t;
        }
    }
    printf("%d calls/batch, %" PRIu64 " ticks/s, min/median/max %" PRIu64
           "/%" PRIu64 "/%" PRIu64 " ns/call\n",CALLS,(uint64_t)CLOCKS_PER_SEC,
           ns[0],ns[BATCHES/2],ns[BATCHES-1]);
    return 0;
}
#endif

int main(void)
{
    Counts s = {0,0,0,0};
    gate_tests(&s);
#ifdef GFOLD_WITH_SOLVER
    solver_tests(&s);
#endif
    printf("Total checks %" PRIu32 ", errors %" PRIu32 "\n",s.checks,s.errors);
    if (s.errors != 0) return 1;
#ifdef GFOLD_BENCHMARK
    return benchmark();
#else
    return 0;
#endif
}
