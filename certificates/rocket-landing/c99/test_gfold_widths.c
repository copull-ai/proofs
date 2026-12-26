/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted ISO C99 check of numerical upper bounds. Each of the eight
 * limbs holds a base-65536 digit. Signed expressions use magnitude bits.
 */
#include "gfold_flight_gate.h"
#include "gfold_int_solver.h"
#ifdef GFOLD_WIDTH_WITNESSES
#include "gfold_example.h"
#endif
#include <stdio.h>
#include <stdlib.h>

enum { PARTS = 8, BASE = 65536, SIGNED_BITS = 63 };

typedef struct {
    uint32_t digit[PARTS];
} Bound;

static void require_test(int pass, int line)
{
    if (!pass) {
        fprintf(stderr,"Width comparison failed on line %d\n",line);
        exit(EXIT_FAILURE);
    }
}
#define REQUIRE(p) require_test((p),__LINE__)

static Bound number(uint64_t a)
{
    Bound z = {{0}};
    int i;
    for (i = 0; i < 4; ++i) {
        z.digit[i] = (uint32_t)(a % BASE);
        a /= BASE;
    }
    REQUIRE(a == 0);
    return z;
}

static Bound plus(Bound a, Bound b)
{
    Bound r;
    uint32_t carry = 0;
    int i;
    for (i = 0; i < PARTS; ++i) {
        uint32_t x = carry+a.digit[i]+b.digit[i];
        r.digit[i] = x%BASE;
        carry = x/BASE;
    }
    REQUIRE(carry == 0);
    return r;
}

/* At most eight products below 2^32 and the incoming carry contribute
 * to any digit. A 64-bit accumulator leaves more than 28 spare bits.
 */
static Bound product(Bound a, Bound b)
{
    uint64_t acc[2*PARTS] = {0};
    Bound r;
    int i,j;
    for (i = 0; i < PARTS; ++i) {
        for (j = 0; j < PARTS; ++j) {
            acc[i+j] += (uint64_t)a.digit[i]*b.digit[j];
        }
    }
    for (i = 0; i < PARTS; ++i) {
        acc[i+1] += acc[i]/BASE;
        r.digit[i] = (uint32_t)(acc[i]%BASE);
    }
    for (i = PARTS; i < 2*PARTS; ++i) REQUIRE(acc[i] == 0);
    return r;
}

static Bound times(Bound a, uint64_t k)
{
    return product(a,number(k));
}

static Bound square(Bound a)
{
    return product(a,a);
}

static Bound high_words(Bound a, int skip)
{
    Bound z = {{0}};
    int i;
    REQUIRE(skip >= 0 && skip < PARTS);
    for (i = skip; i < PARTS; ++i) z.digit[i-skip] = a.digit[i];
    return z;
}

static uint32_t divide(Bound *a, uint32_t d)
{
    uint64_t rem = 0;
    int i;
    REQUIRE(d != 0u);
    for (i = PARTS-1; i >= 0; --i) {
        uint64_t x = rem*BASE+a->digit[i];
        a->digit[i] = (uint32_t)(x/d);
        rem = x%d;
    }
    return (uint32_t)rem;
}

static Bound round_up(Bound x, uint32_t d)
{
    uint32_t rem = divide(&x,d);
    return rem == 0u ? x : plus(x,number(1));
}

static int bits(Bound a)
{
    int i;
    for (i = PARTS*16-1; i >= 0; --i) {
        if (a.digit[i/16] >> (i%16)) return i+1;
    }
    return 0;
}

static int at_most(Bound a, Bound b)
{
    int i;
    for (i = PARTS-1; i >= 0; --i) {
        if (a.digit[i] != b.digit[i]) return a.digit[i] < b.digit[i];
    }
    return 1;
}

static void row(const char *label, Bound x, int limit)
{
    const int width = bits(x);
    char out[40];
    int p = 39;
    out[p] = '\0';
    do {
        uint32_t rem = divide(&x,10);
        REQUIRE(p > 0);
        out[--p] = (char)('0'+(int)rem);
    } while (bits(x) != 0);
    printf("%-31s %39s %3d %3d\n",label,out+p,width,limit);
    REQUIRE(width <= limit);
}

static void signed_row(const char *label, Bound x)
{
    row(label,x,SIGNED_BITS);
}

static void gate_bounds(void)
{
    const Bound s = number(GFOLD_S), cap = number(GFOLD_MAX_CONTROL);
    const Bound limit = number(GFOLD_MAX_LIMIT);
    const Bound a = plus(cap,number(GFOLD_MAX_GRAVITY));
    const Bound v = plus(number(GFOLD_MAX_VELOCITY),times(a,5*GFOLD_N));
    const Bound d = plus(times(v,10),times(a,25));
    const Bound r = plus(number(GFOLD_MAX_POSITION),times(d,GFOLD_N));
    const Bound mid = plus(r,times(v,5));
    const Bound w = times(mid,GFOLD_MAX_RATIO);
    const Bound cross = times(high_words(w,2),2*UINT64_C(4294967295));
    const Bound hsum = times(square(w),2);
    const Bound sum = times(cap,GFOLD_N);
    const Bound objective = product(sum,s);
    signed_row("log difference",times(number(GFOLD_MAX_LOG),2));
    signed_row("net acceleration",a);
    signed_row("velocity",v);
    signed_row("position increment",d);
    signed_row("knot position",r);
    signed_row("middle position",mid);
    row("scaled coordinate",w,55);
    row("twice high times low",cross,56);
    row("sum of horizontal squares",hsum,111);
    row("high horizontal word",high_words(hsum,4),47);
    signed_row("dual norm before test",times(square(s),3));
    signed_row("control norm before test",times(square(cap),3));
    signed_row("tilt product",times(cap,GFOLD_MAX_RATIO));
    signed_row("linear upper product",times(cap,GFOLD_Z+GFOLD_MAX_BURN));
    signed_row("scaled force after cone",times(square(cap),10000));
    signed_row("scaled force threshold",times(square(limit),10000));
    signed_row("fuel before rejection",sum);
    signed_row("partial dual magnitude",times(objective,3));
    signed_row("primal objective",objective);
    signed_row("scaled objective gap",times(objective,10000));
    REQUIRE(bits(times(square(cap),30000)) > SIGNED_BITS);
}

/* Reachability matters after the sign, affine and preceding glide checks.
 * Report tighter limits, including inputs eventually rejected. */
static void reachable_bounds(void)
{
    const uint64_t factor[4] = {100,94,89,83};
    const Bound a = number(GFOLD_MAX_CONTROL);
    const Bound v = plus(number(GFOLD_MAX_VELOCITY),times(a,5*GFOLD_N));
    const Bound step = plus(times(v,10),times(a,25));
    const Bound r = plus(number(GFOLD_MAX_POSITION),times(step,GFOLD_N));
    const Bound radius = times(plus(r,times(step,2)),GFOLD_MAX_RATIO);
    const Bound base = times(number(GFOLD_MAX_POSITION),GFOLD_MAX_RATIO);
    const Bound initial = times(square(base),2);
    const Bound after = square(radius);
    const Bound x = plus(number(GFOLD_MAX_POSITION),
                         times(number(GFOLD_MAX_VELOCITY),10*GFOLD_N));
    const Bound seen = square(times(x,GFOLD_MAX_RATIO));
    const Bound at_cap = times(square(number(GFOLD_MAX_LIMIT)),10000);
    const Bound worst_gap = times(number(GFOLD_MAX_BURN),10000*GFOLD_S);
    const Bound tiny_dual = times(number(GFOLD_MAX_BURN),10000*(GFOLD_S-1));
    int i;
    REQUIRE(GFOLD_MAX_GRAVITY <= GFOLD_MAX_CONTROL);
    REQUIRE(at_most(times(v,5),step));
    row("initial horizontal squares",initial,109);
    row("later horizontal squares",after,109);
    row("later high horizontal word",high_words(after,4),45);
    row("horizontal example",seen,109);
    REQUIRE(bits(seen) == 109 && at_most(seen,after));
    for (i = 0; i < 4; ++i) {
        const uint64_t fuel = (uint64_t)(i+1)*UINT64_C(150000000)+31u;
        Bound slack = times(number(GFOLD_MAX_LIMIT),GFOLD_Z+fuel);
        (void)divide(&slack,(uint32_t)GFOLD_Z);
        row("gate scaled force in band",square(times(slack,factor[i])),62);
    }
    row("force example",at_cap,62);
    REQUIRE(bits(at_cap) == 62);
    row("gap after dry limit",worst_gap,63);
    row("gap example",tiny_dual,63);
    REQUIRE(bits(tiny_dual) == 63 && at_most(tiny_dual,worst_gap));
}

#ifdef GFOLD_WIDTH_WITNESSES
/* The first example reaches the terminal test with an enormous
 * horizontal coordinate. The second reaches the strict objective test. */
static void witnesses(void)
{
    GFoldProblem p;
    GFoldCertificate c = {0};
    int k;
    gfold_default_problem(&p);
    p.g0 = 1;
    p.p_gs = p.q_gs = 1000;
    p.r0[0] = p.r0[2] = INT64_C(10000000000000);
    p.v0[0] = p.v0[2] = INT64_C(40000000000);
    c.d[2] = GFOLD_S;
    for (k = 0; k < GFOLD_N; ++k) {
        c.sigma[k] = k == 0 ? 20*GFOLD_S : 12*GFOLD_S;
        c.u[k][2] = c.sigma[k];
    }
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_TERMINAL_POSITION);
    REQUIRE(gfold_flight_gate_continuous(&p,&c) == GFOLD_TERMINAL_POSITION);
    gfold_default_problem(&p);
    p.r0[0] = p.v0[0] = 0;
    p.r0[2] = 25600*(18750000-p.g0);
    p.v0[2] = -160*(18750000-p.g0);
    c.d[2] = 1;
    for (k = 0; k < GFOLD_N; ++k) c.u[k][2] = c.sigma[k] = 18750000;
    REQUIRE(gfold_flight_gate(&p,&c) == GFOLD_GAP);
    REQUIRE(gfold_flight_gate_continuous(&p,&c) == GFOLD_GAP);
    c.d[2] = GFOLD_S;
    REQUIRE(gfold_flight_gate_continuous(&p,&c) == GFOLD_OK);
}
#endif

static void precheck_bounds(void)
{
    const Bound input = times(number(GFOLD_MAX_POSITION),GFOLD_MAX_RATIO);
    const Bound v = plus(number(GFOLD_MAX_VELOCITY),
                         times(number(GFOLD_MAX_GRAVITY),5*GFOLD_N));
    const Bound m = plus(number(GFOLD_MAX_POSITION),
                         times(number(GFOLD_MAX_VELOCITY),160));
    const Bound cap = times(number(GFOLD_MAX_LIMIT),GFOLD_N);
    const Bound top = times(cap,GFOLD_Z+GFOLD_MAX_BURN);
    const Bound mask = number(UINT32_MAX);
    const Bound half = high_words(square(mask),2);
    const Bound upper = plus(square(mask),plus(times(half,2),number(2)));
    signed_row("initial glide product",input);
    signed_row("raw impulse",v);
    signed_row("raw moment",m);
    signed_row("cap with ceiling offset",plus(top,number(GFOLD_Z-1)));
    signed_row("direction numerator",times(number(GFOLD_MAX_BURN),GFOLD_S));
    signed_row("moment separation",times(number(GFOLD_MAX_BURN),25*31));
    signed_row("tilt separation",times(v,2*GFOLD_MAX_RATIO));
    row("length radicand",times(square(input),3),108);
    row("limb square",square(mask),64);
    row("middle word sum",times(mask,3),34);
    row("square high word",upper,64);
    row("largest trial square",square(number(UINT64_MAX)),128);
    REQUIRE(bits(upper) == 64 && bits(square(number(UINT64_MAX))) == 128);
}

static void iteration_bounds(void)
{
    const Bound primal = number(100*GFOLD_S), dual = number(128*GFOLD_S);
    const Bound extrapolated = times(primal,3);
    const Bound a = plus(extrapolated,number(GFOLD_MAX_GRAVITY));
    const Bound v = plus(number(GFOLD_MAX_VELOCITY),times(a,5*GFOLD_N));
    const Bound r = plus(number(GFOLD_MAX_POSITION),
        plus(times(number(GFOLD_MAX_VELOCITY),10*GFOLD_N),times(a,25*GFOLD_N*GFOLD_N)));
    const Bound path = plus(dual,round_up(round_up(r,51200),16));
    const Bound thrust = plus(dual,round_up(extrapolated,16));
    const Bound point = plus(dual,number(39*GFOLD_S));
    const Bound radius = round_up(times(point,3),2);
    const Bound burn = times(extrapolated,GFOLD_N);
    const Bound raw = times(burn,GFOLD_MAX_LIMIT);
    const Bound accum = times(dual,GFOLD_N);
    const Bound weighted = times(dual,GFOLD_N*GFOLD_N);
    const Bound force = times(accum,GFOLD_MAX_LIMIT);
    const Bound derivative = times(weighted,25);
    const Bound control = plus(primal,plus(times(dual,2),round_up(derivative,51200)));
    const Bound direct = plus(number(GFOLD_S),times(dual,4));
    const Bound gradient = plus(direct,plus(round_up(times(force,2),(uint32_t)GFOLD_Z),
                                            round_up(dual,GFOLD_N)));
    const Bound total = number(GFOLD_MAX_BURN);
    const Bound diff = plus(total,times(control,GFOLD_N));
    const Bound moment = plus(times(total,31),times(control,512));
    const Bound numerator = plus(times(diff,341),times(moment,31));
    const Bound correction = round_up(numerator,10912);
    const Bound pending = plus(moment,times(correction,512));
    const Bound remain = plus(diff,times(correction,GFOLD_N));
    signed_row("trial velocity",v);
    signed_row("trial position",r);
    row("path ratio numerator",times(r,GFOLD_MAX_RATIO),60);
    signed_row("trial slope entry",path);
    signed_row("trial thrust entry",thrust);
    signed_row("polar radius",radius);
    signed_row("polar product",product(point,radius));
    signed_row("trial burn",burn);
    row("fuel ratio numerator",raw,60);
    signed_row("future multiplier sum",accum);
    signed_row("future weighted sum",weighted);
    signed_row("future product",force);
    row("position gradient product",times(derivative,GFOLD_MAX_RATIO),60);
    signed_row("temporary slack",plus(primal,gradient));
    signed_row("temporary control",control);
    signed_row("projection total residual",diff);
    signed_row("projection moment residual",moment);
    row("projection numerator",numerator,60);
    signed_row("projection correction",correction);
    signed_row("repair before guard",plus(pending,times(remain,31)));
    signed_row("largest repair numerator",number(256+31*16));
    signed_row("repaired coordinate",plus(plus(control,correction),number(29)));
    REQUIRE(at_most(path,point) && at_most(thrust,point));
}

static void profile_bounds(void)
{
    const Bound total = number(GFOLD_MAX_BURN);
    const Bound command = number(GFOLD_MAX_CONTROL);
    const Bound moment = times(total,31);
    const Bound delta = plus(times(moment,2),number(1));
    const Bound err = times(plus(number(32),round_up(times(delta,31),10912)),2);
    const Bound packed = times(number(GFOLD_MAX_LIMIT),GFOLD_N*(GFOLD_N-1));
    const Bound numerator = product(command,total);
    const Bound split1 = times(command,GFOLD_MAX_RATIO);
    const Bound split2 = times(total,GFOLD_MAX_RATIO);
    signed_row("primitive direction norm",square(total));
    signed_row("coefficient moment",moment);
    signed_row("twice first moment",times(moment,2));
    signed_row("packed numerator",packed);
    signed_row("prefix area",times(total,GFOLD_N));
    signed_row("prefix and increment",plus(total,command));
    signed_row("large remainder product",square(total));
    signed_row("projection error term",times(delta,31));
    signed_row("horizontal error estimate",err);
    signed_row("profile cap numerator",numerator);
    row("profile rounding input",numerator,60);
    signed_row("split quotient term",split1);
    signed_row("split remainder numerator",split2);
    signed_row("upper precheck allowance",plus(total,times(plus(command,number(1)),32)));
    signed_row("trial end burn",plus(total,command));
    signed_row("profile linear product",times(command,GFOLD_Z));
    signed_row("profile force scaled",times(square(command),10000));
    REQUIRE(bits(times(numerator,GFOLD_MAX_RATIO)) > SIGNED_BITS);
}

int main(void)
{
    REQUIRE(GFOLD_N == 32 && GFOLD_S == 1000000 && GFOLD_Z == INT64_C(2400000000));
    REQUIRE(GFOLD_SOLVER_ITERATIONS == 128u);
    printf("%-31s %39s %3s %3s\n","Expression","Magnitude bound","bit","cap");
    gate_bounds();
    reachable_bounds();
#ifdef GFOLD_WIDTH_WITNESSES
    witnesses();
#endif
    precheck_bounds();
    iteration_bounds();
    profile_bounds();
    puts("Width comparisons passed");
    return EXIT_SUCCESS;
}
