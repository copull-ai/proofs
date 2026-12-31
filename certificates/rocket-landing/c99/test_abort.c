/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#include "gfold_abort_gate.h"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    uint32_t checks, errors, inputs, mutations, mask;
    uint64_t seed;
} Tests;

static void check(Tests *s, int ok, const char *why)
{
    ++s->checks;
    if (!ok) {
        ++s->errors;
        if (s->errors <= 8) {
            printf("Check %" PRIu32 " failed at %s\n", s->checks, why);
        }
    }
}

static uint64_t random_word(Tests *s)
{
    s->seed ^= s->seed << 13;
    s->seed ^= s->seed >> 7;
    s->seed ^= s->seed << 17;
    return s->seed;
}

static GFoldAbortCertificate claim(uint32_t reason, int64_t witness, int64_t bound)
{
    GFoldAbortCertificate r;
    r.reason = reason;
    r.witness = witness;
    r.bound = bound;
    return r;
}

static void reject(Tests *s, const GFoldProblem *p,
                   const GFoldAbortCertificate *r, const char *why)
{
    const uint32_t code = gfold_abort_gate(p, r);
    check(s, code != GFOLD_ABORT_GATE_OK && code <= GFOLD_ABORT_GATE_WITNESS, why);
    if (code <= GFOLD_ABORT_GATE_WITNESS) {
        s->mask |= UINT32_C(1) << code;
    }
}

static int64_t flip(int64_t x, unsigned int b)
{
    const int64_t low = x < 0 ? x - INT64_MIN : x;
    if (b == 63u) {
        return x < 0 ? low : INT64_MIN + x;
    }
    return (x < 0 ? INT64_MIN : 0) + (low ^ (INT64_C(1) << b));
}

static void single_bits(Tests *s, const GFoldProblem *p, GFoldAbortCertificate original)
{
    unsigned int b;
    for (b = 0; b < 32u; ++b) {
        GFoldAbortCertificate r = original;
        r.reason ^= UINT32_C(1) << b;
        reject(s, p, &r, "reason bit");
        ++s->mutations;
    }
    for (b = 0; b < 64u; ++b) {
        GFoldAbortCertificate r = original;
        r.witness = flip(original.witness, b);
        reject(s, p, &r, "witness bit");
        r = original;
        r.bound = flip(original.bound, b);
        reject(s, p, &r, "bound bit");
        s->mutations += 2;
    }
}

static void accepted(Tests *s, const GFoldProblem *p, GFoldAbortCertificate expected,
                     int bits)
{
    int i;
    const uint32_t code = gfold_abort_gate(p, &expected);
    ++s->inputs;
    check(s, code == GFOLD_ABORT_GATE_OK, "strict separation");
    if (code == GFOLD_ABORT_GATE_OK) {
        s->mask |= 1u;
    }
    for (i = -1; i <= 1; i += 2) {
        GFoldAbortCertificate r = expected;
        r.witness += i;
        reject(s, p, &r, "changed witness");
        r = expected;
        r.bound += i;
        reject(s, p, &r, "changed bound");
    }
    if (bits) {
        single_bits(s, p, expected);
    }
}

static void hand_cases(Tests *s)
{
    GFoldProblem p;
    GFoldAbortCertificate r;
    uint32_t j;
    gfold_default_problem(&p);
    p.r0[0] = p.r0[1] = 0;
    p.r0[2] = -1;
    accepted(s, &p, claim(GFOLD_ABORT_INITIAL, 0, -1), 1);
    p.r0[0] = 3;
    p.r0[1] = 4;
    p.r0[2] = 4;
    accepted(s, &p, claim(GFOLD_ABORT_INITIAL, 5, 4), 1);
    p.r0[0] = p.r0[1] = p.r0[2] = GFOLD_MAX_POSITION;
    p.p_gs = p.q_gs = 1000;
    accepted(s, &p, claim(GFOLD_ABORT_INITIAL, INT64_C(14142135623730951),
                         INT64_C(10000000000000000)), 1);

    gfold_default_problem(&p);
    p.z_dry = -200 * GFOLD_S;
    r = claim(GFOLD_ABORT_MIN_BURN, 256000000, 200000000);
    accepted(s, &p, r, 1);
    for (j = 0; j <= GFOLD_ABORT_TILT + 1u; ++j) {
        GFoldAbortCertificate altered = r;
        if (j != r.reason) {
            altered.reason = j;
            reject(s, &p, &altered, "reason substitution");
        }
    }
    p.r0[2] = -1;
    reject(s, &p, &r, "earlier violation takes precedence");

    gfold_default_problem(&p);
    p.v0[0] = 0;
    p.v0[2] = -2500 * GFOLD_S;
    r = claim(GFOLD_ABORT_IMPULSE, INT64_C(4069600000), INT64_C(3000000000));
    accepted(s, &p, r, 1);
    p.v0[2] = -300 * GFOLD_S;
    p.amax = 9000001;
    p.z_dry = -599999999;
    accepted(s, &p, claim(GFOLD_ABORT_IMPULSE, 1869600000, 1800000200), 1);

    gfold_default_problem(&p);
    p.r0[0] = p.v0[0] = 0;
    p.r0[2] = INT64_C(750000000000);
    r = claim(GFOLD_ABORT_MOMENT, INT64_C(702000000000), INT64_C(465000000000));
    accepted(s, &p, r, 1);
    p.v0[0] = -GFOLD_MAX_VELOCITY;
    reject(s, &p, &r, "failed impulse before moment");

    gfold_default_problem(&p);
    p.v0[1] = 800 * GFOLD_S;
    r = claim(GFOLD_ABORT_TILT, INT64_C(1965591428976), INT64_C(1869600000000));
    accepted(s, &p, r, 1);
    r.witness -= p.p_tilt;
    reject(s, &p, &r, "floor too low");
    r.witness += 2 * p.p_tilt;
    reject(s, &p, &r, "floor too high");
    gfold_default_problem(&p);
    p.v0[0] = p.v0[2] = 0;
    p.g0 = GFOLD_S;
    accepted(s, &p, claim(GFOLD_ABORT_TILT, INT64_C(1236480000000),
                          INT64_C(160000000000)), 1);
    p.v0[2] = 180 * GFOLD_S;
    accepted(s, &p, claim(GFOLD_ABORT_TILT, INT64_C(1236480000000),
                          -INT64_C(20000000000)), 1);
    p.p_tilt = 3;
    p.q_tilt = 4;
    p.g0 = 6 * GFOLD_S;
    p.v0[2] = 0;
    r = claim(GFOLD_ABORT_TILT, INT64_C(3840000000), INT64_C(3840000000));
    reject(s, &p, &r, "exact equality");
    ++r.witness;
    reject(s, &p, &r, "strictness tampering");
    p.v0[2] = 1;
    accepted(s, &p, claim(GFOLD_ABORT_TILT, INT64_C(3840000000),
                          INT64_C(3839999996)), 1);
}

static void bad_inputs(Tests *s)
{
    GFoldProblem p;
    GFoldAbortCertificate r, altered;
    int i, j;
    gfold_default_problem(&p);
    p.z_dry = -200 * GFOLD_S;
    r = claim(GFOLD_ABORT_MIN_BURN, 256000000, 200000000);
    reject(s, NULL, &r, "null problem");
    reject(s, &p, NULL, "null report");
    for (i = 0; i < 15; ++i) {
        for (j = 0; j < 2; ++j) {
            GFoldProblem q = p;
            int64_t *field[15] = {q.r0, q.r0 + 1, q.r0 + 2, q.v0, q.v0 + 1,
                                 q.v0 + 2, &q.z0, &q.z_dry, &q.g0, &q.amin,
                                 &q.amax, &q.p_gs, &q.q_gs, &q.p_tilt, &q.q_tilt};
            *field[i] = j ? INT64_MAX : INT64_MIN;
            check(s, gfold_abort_gate(&q, &r) == GFOLD_ABORT_GATE_INPUT,
                  "input word at machine extreme");
        }
    }
    p.p_tilt = p.q_tilt;
    reject(s, &p, &r, "tilt equality");
    p.p_tilt = 0;
    reject(s, &p, &r, "zero denominator");
    p.p_tilt = 1;
    p.amax = p.amin - 1;
    reject(s, &p, &r, "empty throttle interval");
    p.amax = p.amin;
    p.z_dry = 1;
    reject(s, &p, &r, "negative budget");
    p.z_dry = -GFOLD_MAX_BURN - 1;
    reject(s, &p, &r, "excess budget");
    gfold_default_problem(&p);
    reject(s, &p, &r, "no separation on reference input");
    altered = claim(GFOLD_ABORT_TILT, INT64_MAX, INT64_MIN);
    reject(s, &p, &altered, "extreme strict tampering");
    altered = claim(GFOLD_ABORT_TILT, INT64_C(20000000000000000),
                   INT64_C(1869600000000));
    reject(s, &p, &altered, "extreme scaled tampering");
    altered = claim(GFOLD_ABORT_TILT, INT64_C(1869600000966),
                   INT64_C(1869600000000));
    reject(s, &p, &altered, "false tilt");
}

/* Cases with a positive squared excess of one scaled horizontal unit.
 * q*x < q*length(x,1) < q*x+1 follows from q < 2*x.
 */
static void near_boundary(Tests *s)
{
    int i;
    for (i = 0; i < 512; ++i) {
        const int64_t x = INT64_C(2000000000000) +
            (int64_t)(random_word(s) % UINT64_C(8000000000001));
        const int64_t q = 1 + (int64_t)(random_word(s) % 1000u);
        GFoldProblem p;
        GFoldAbortCertificate r = claim(GFOLD_ABORT_INITIAL, q * x + 1, q * x);
        gfold_default_problem(&p);
        p.r0[0] = i % 2 ? x : -x;
        p.r0[1] = i % 4 < 2 ? 1 : -1;
        p.r0[2] = x;
        p.p_gs = p.q_gs = q;
        accepted(s, &p, r, 0);
        p.r0[1] = 0;
        reject(s, &p, &r, "one unit to the boundary");
    }
}


int main(void)
{
    Tests s = {0, 0, 0, 0, 0, UINT64_C(746110382721)};
    hand_cases(&s);
    bad_inputs(&s);
    near_boundary(&s);
    check(&s, s.mask == 235, "all return codes");
    printf("Accepted inputs %" PRIu32 ", single-bit changes %" PRIu32
           ", result mask %02" PRIx32 "\n", s.inputs, s.mutations, s.mask);
    printf("Report tests completed with %" PRIu32 " checks, %" PRIu32 " failures.\n",
           s.checks, s.errors);
    return s.errors != 0;
}
