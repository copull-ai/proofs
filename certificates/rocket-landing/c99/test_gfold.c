/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted ISO C99 tests of the discrete gate and voting.
 */
#include "gfold_flight_gate.h"
#include <inttypes.h>
#include <stdio.h>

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

enum Fixture { REFERENCE, EQUALITY, GAP, THREE_AXIS, AXIAL_12, AXIAL_15, AXIAL_16_5 };

static Sample fixture(enum Fixture index)
{
    static const struct {
        int64_t rx, rz, vx, vz, gravity, ux, uz, slack, dx, dz;
    } data[] = {
        {INT64_C(11200000000), INT64_C(48000000000), -70000000, -300000000,
         9810000, 437500, 11685000, 11693188, 37414, 999299},
        {INT64_C(89600000000), INT64_C(89600000000), -560000000, -560000000,
         8500000, 3500000, 12000000, 12500000, 280000, 960000},
        {INT64_C(4344550400), INT64_C(56064000000), -27153440, -350400000,
         9810000, 169709, 12000000, 12001200, 0, GFOLD_S},
        {INT64_C(11182899200), INT64_C(47815065600), -69893120, -298844160,
         9810000, 436832, 11677776, 11687500, 37376, 999168},
        {0, INT64_C(56064000000), 0, -350400000,
         9810000, 0, 12000000, 12000000, 0, GFOLD_S},
        {0, INT64_C(132864000000), 0, -830400000,
         9810000, 0, 15000000, 15000000, 0, GFOLD_S},
        {0, INT64_C(171264000000), 0, -1070400000,
         9810000, 0, 16500000, 16500000, 0, GFOLD_S}
    };
    Sample a = {0};
    int i;
    a.p.r0[0] = data[index].rx;
    a.p.r0[2] = data[index].rz;
    a.p.v0[0] = data[index].vx;
    a.p.v0[2] = data[index].vz;
    a.p.g0 = data[index].gravity;
    a.p.z_dry = -600*GFOLD_S;
    a.p.amin = 8*GFOLD_S;
    a.p.amax = 20*GFOLD_S;
    a.p.p_gs = 1;
    a.p.q_gs = 1;
    a.p.p_tilt = 966;
    a.p.q_tilt = 1000;
    for (i = 0; i < GFOLD_N; ++i) {
        a.c.u[i][0] = data[index].ux;
        a.c.u[i][2] = data[index].uz;
        a.c.sigma[i] = data[index].slack;
    }
    a.c.d[0] = data[index].dx;
    a.c.d[2] = data[index].dz;
    return a;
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
    Sample x = fixture(REFERENCE);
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
    Sample x = fixture(REFERENCE);
    result(s,"null problem",gfold_flight_gate(NULL,&x.c),GFOLD_NULL);
    result(s,"null packet",gfold_flight_gate(&x.p,NULL),GFOLD_NULL);
    x.p.z_dry = 1;
    trial(s,"dry above initial",&x,GFOLD_LOG_RANGE);
    x.p.z_dry = -GFOLD_MAX_BURN-1;
    trial(s,"burn above range",&x,GFOLD_LOG_RANGE);
    x = fixture(REFERENCE);
    x.p.g0 = 0;
    trial(s,"gravity sign",&x,GFOLD_PARAMETER_RANGE);
    x.p.g0 = GFOLD_MAX_GRAVITY+1;
    trial(s,"gravity bound",&x,GFOLD_PARAMETER_RANGE);
    x = fixture(REFERENCE);
    x.p.amin = 0;
    trial(s,"minimum thrust sign",&x,GFOLD_PARAMETER_RANGE);
    x.p.amin = x.p.amax+1;
    trial(s,"unordered limits",&x,GFOLD_PARAMETER_RANGE);
    x = fixture(REFERENCE);
    x.p.p_gs = 0;
    trial(s,"glide numerator",&x,GFOLD_RATIO_RANGE);
    x.p.p_gs = 1;
    x.p.q_gs = 0;
    trial(s,"glide denominator",&x,GFOLD_RATIO_RANGE);
    x = fixture(REFERENCE);
    x.p.p_tilt = x.p.q_tilt;
    trial(s,"empty tilt range",&x,GFOLD_RATIO_RANGE);
    x.p.p_tilt = 0;
    trial(s,"tilt sign",&x,GFOLD_RATIO_RANGE);
}

static void local_conditions(Counts *s)
{
    Sample x = fixture(REFERENCE);
    trial(s,"reference",&x,GFOLD_OK);
    --x.c.sigma[31];
    trial(s,"last slack too small",&x,GFOLD_CONE);
    x.c.sigma[31] += 2;
    trial(s,"last slack too large",&x,GFOLD_SLACK);
    x = fixture(AXIAL_12);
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
    x = fixture(REFERENCE);
    x.p.amin = x.c.sigma[0]+1;
    trial(s,"linear minimum",&x,GFOLD_LINEAR_MIN);
    x.p.amin = 8*GFOLD_S;
    x.p.amax = x.c.sigma[0]-1;
    trial(s,"linear maximum",&x,GFOLD_LINEAR_MAX);
    x = fixture(REFERENCE);
    x.p.r0[2] = -1;
    trial(s,"negative altitude",&x,GFOLD_GROUND);
    x = fixture(REFERENCE);
    x.p.p_gs = 1;
    x.p.q_gs = 5;
    trial(s,"outside glide cone",&x,GFOLD_GLIDE);
}

static void equality_cases(Counts *s)
{
    Sample x = fixture(EQUALITY);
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
    x = fixture(REFERENCE);
    x.p.z_dry = -32*x.c.sigma[0];
    trial(s,"dry limit equality",&x,GFOLD_OK);
    ++x.p.z_dry;
    trial(s,"dry limit short by one unit",&x,GFOLD_DRY);
    x = fixture(REFERENCE);
    x.p.z0 = GFOLD_MAX_LOG;
    x.p.z_dry = GFOLD_MAX_LOG-GFOLD_MAX_BURN;
    trial(s,"maximum initial log mass",&x,GFOLD_OK);
    x.p.z_dry = -GFOLD_MAX_LOG;
    x.p.z0 = -GFOLD_MAX_LOG+GFOLD_MAX_BURN;
    trial(s,"minimum dry log mass",&x,GFOLD_OK);
    x = fixture(REFERENCE);
    ++x.p.r0[2];
    trial(s,"terminal position residual",&x,GFOLD_TERMINAL_POSITION);
    x.p.r0[2] -= 321;
    ++x.p.v0[2];
    trial(s,"terminal velocity residual",&x,GFOLD_TERMINAL_VELOCITY);
}

static void dual_cases(Counts *s)
{
    Sample x = fixture(AXIAL_12);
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
    x = fixture(GAP);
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
        Sample x = fixture(AXIAL_15);
        x.p.amin = lo[i]*150000;
        x.c.sigma[k+1] = 0;
        trial(s,"force lower equality through boundary",&x,GFOLD_SIGMA_RANGE);
        ++x.c.u[0][2];
        ++x.c.sigma[0];
        trial(s,"next lower enclosure",&x,GFOLD_FORCE_MIN);
    }
    {
        Sample x = fixture(AXIAL_15);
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
        Sample x = fixture(i == 3 ? AXIAL_16_5 : AXIAL_15);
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
    Sample x = fixture(REFERENCE);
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
    Sample x = fixture(REFERENCE);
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
    Sample x = fixture(THREE_AXIS);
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
    x = fixture(AXIAL_12);
    x.p.amin = 11160000;
    x.c.u[0][0] = 1;
    --x.c.u[0][2];
    trial(s,"lower limit must use actual vector",&x,GFOLD_FORCE_MIN);
    x = fixture(REFERENCE);
    x.c.u[0][0] = x.c.u[0][1] = x.c.u[0][2] = GFOLD_MAX_CONTROL;
    x.c.sigma[0] = GFOLD_MAX_CONTROL;
    trial(s,"cone before force scaling",&x,GFOLD_CONE);
    x.c.u[0][0] = x.c.u[0][1] = 0;
    trial(s,"largest axial command",&x,GFOLD_LINEAR_MAX);
    x = fixture(REFERENCE);
    x.p.v0[0] = GFOLD_MAX_VELOCITY;
    trial(s,"glide violation after start",&x,GFOLD_GLIDE);
    x = fixture(REFERENCE);
    x.p.v0[2] = -GFOLD_MAX_VELOCITY;
    trial(s,"ground violation after start",&x,GFOLD_GROUND);
    x = fixture(REFERENCE);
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
    Sample x = fixture(AXIAL_12);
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

int main(void)
{
    Counts s = {0, 0, 0, 0};
    gate_tests(&s);
    printf("Total checks %" PRIu32 ", errors %" PRIu32 "\n", s.checks, s.errors);
    return s.errors != 0;
}
