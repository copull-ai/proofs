/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted tests for the independent report checker. The ordinary build
 * uses explicit records only. Define GFOLD_WITH_SOLVER to add direct
 * comparisons with the integer planner.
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

static GFoldSolverReport claim(uint32_t reason, int64_t witness, int64_t bound)
{
    GFoldSolverReport r;
    r.iterations = 0;
    r.seed_gate = r.last_gate = r.selected = GFOLD_NOT_CHECKED;
    r.reason = reason;
    r.witness = witness;
    r.bound = bound;
    return r;
}

static void reject(Tests *s, const GFoldProblem *p, uint32_t status,
                   const GFoldSolverReport *r, const char *why)
{
    const uint32_t code = gfold_abort_gate(p, status, r);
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

/* One bit at a time in each of the 320 bits of the status and record. */
static void single_bits(Tests *s, const GFoldProblem *p, GFoldSolverReport original)
{
    unsigned int j, b;
    for (j = 0; j < 6u; ++j) {
        for (b = 0; b < 32u; ++b) {
            GFoldSolverReport r = original;
            uint32_t status = GFOLD_INFEASIBLE;
            uint32_t *field[6] = {&status, &r.iterations, &r.seed_gate,
                                  &r.last_gate, &r.selected, &r.reason};
            *field[j] ^= UINT32_C(1) << b;
            reject(s, p, status, &r, "status or metadata bit");
            ++s->mutations;
        }
    }
    for (b = 0; b < 64u; ++b) {
        GFoldSolverReport r = original;
        r.witness = flip(original.witness, b);
        reject(s, p, GFOLD_INFEASIBLE, &r, "witness bit");
        r = original;
        r.bound = flip(original.bound, b);
        reject(s, p, GFOLD_INFEASIBLE, &r, "bound bit");
        s->mutations += 2;
    }
}

static void accepted(Tests *s, const GFoldProblem *p, GFoldSolverReport expected,
                     int bits)
{
    int i;
    const uint32_t code = gfold_abort_gate(p, GFOLD_INFEASIBLE, &expected);
    ++s->inputs;
    check(s, code == GFOLD_ABORT_GATE_OK, "strict separation");
    if (code == GFOLD_ABORT_GATE_OK) {
        s->mask |= 1u;
    }
#ifdef GFOLD_WITH_SOLVER
    {
        GFoldCertificate c;
        GFoldSolverReport r;
        const uint32_t status = gfold_int_solve(p, &c, &r);
        check(s, status == GFOLD_INFEASIBLE && r.reason == expected.reason &&
                 r.witness == expected.witness && r.bound == expected.bound,
              "planner returns this strict separation");
        check(s, gfold_abort_gate(p, status, &r) == GFOLD_ABORT_GATE_OK,
              "planner record");
    }
#endif
    for (i = -1; i <= 1; i += 2) {
        GFoldSolverReport r = expected;
        r.witness += i;
        reject(s, p, GFOLD_INFEASIBLE, &r, "changed witness");
        r = expected;
        r.bound += i;
        reject(s, p, GFOLD_INFEASIBLE, &r, "changed bound");
    }
    if (bits) {
        single_bits(s, p, expected);
    }
}

static void hand_cases(Tests *s)
{
    GFoldProblem p;
    GFoldSolverReport r;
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
    for (j = 0; j <= GFOLD_ITERATE_RANGE; ++j) {
        if (j != GFOLD_INFEASIBLE) {
            reject(s, &p, j, &r, "non-separation status");
        }
    }
    for (j = GFOLD_NO_ABORT; j <= GFOLD_ABORT_RANGE; ++j) {
        GFoldSolverReport forged = r;
        if (j != r.reason) {
            forged.reason = j;
            reject(s, &p, GFOLD_INFEASIBLE, &forged, "reason substitution");
        }
    }
    p.r0[2] = -1;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "earlier violation takes precedence");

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
    reject(s, &p, GFOLD_INFEASIBLE, &r, "failed impulse before moment");

    gfold_default_problem(&p);
    p.v0[1] = 800 * GFOLD_S;
    r = claim(GFOLD_ABORT_TILT, INT64_C(1965591428976), INT64_C(1869600000000));
    accepted(s, &p, r, 1);
    r.witness -= p.p_tilt;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "floor too low");
    r.witness += 2 * p.p_tilt;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "floor too high");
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
    reject(s, &p, GFOLD_INFEASIBLE, &r, "exact equality");
    ++r.witness;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "strictness forgery");
    p.v0[2] = 1;
    accepted(s, &p, claim(GFOLD_ABORT_TILT, INT64_C(3840000000),
                          INT64_C(3839999996)), 1);
}

static void bad_inputs(Tests *s)
{
    GFoldProblem p;
    GFoldSolverReport r, forged;
    int i, j;
    gfold_default_problem(&p);
    p.z_dry = -200 * GFOLD_S;
    r = claim(GFOLD_ABORT_MIN_BURN, 256000000, 200000000);
    reject(s, NULL, GFOLD_INFEASIBLE, &r, "null problem");
    reject(s, &p, GFOLD_INFEASIBLE, NULL, "null report");
    reject(s, &p, UINT32_MAX, &r, "unknown status");
    for (i = 0; i < 15; ++i) {
        for (j = 0; j < 2; ++j) {
            GFoldProblem q = p;
            int64_t *field[15] = {q.r0, q.r0 + 1, q.r0 + 2, q.v0, q.v0 + 1,
                                 q.v0 + 2, &q.z0, &q.z_dry, &q.g0, &q.amin,
                                 &q.amax, &q.p_gs, &q.q_gs, &q.p_tilt, &q.q_tilt};
            *field[i] = j ? INT64_MAX : INT64_MIN;
            check(s, gfold_abort_gate(&q, GFOLD_INFEASIBLE, &r) == GFOLD_ABORT_GATE_INPUT,
                  "input word at machine extreme");
        }
    }
    p.p_tilt = p.q_tilt;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "tilt equality");
    p.p_tilt = 0;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "zero denominator");
    p.p_tilt = 1;
    p.amax = p.amin - 1;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "empty throttle interval");
    p.amax = p.amin;
    p.z_dry = 1;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "negative budget");
    p.z_dry = -GFOLD_MAX_BURN - 1;
    reject(s, &p, GFOLD_INFEASIBLE, &r, "excess budget");
    gfold_default_problem(&p);
    reject(s, &p, GFOLD_INFEASIBLE, &r, "no separation on reference input");
    forged = claim(GFOLD_ABORT_TILT, INT64_MAX, INT64_MIN);
    reject(s, &p, GFOLD_INFEASIBLE, &forged, "extreme strict forgery");
    forged = claim(GFOLD_ABORT_TILT, INT64_C(20000000000000000),
                   INT64_C(1869600000000));
    reject(s, &p, GFOLD_INFEASIBLE, &forged, "extreme scaled forgery");
    forged = claim(GFOLD_ABORT_TILT, INT64_C(1869600000966),
                   INT64_C(1869600000000));
    reject(s, &p, GFOLD_INFEASIBLE, &forged, "false tilt");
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
        GFoldSolverReport r = claim(GFOLD_ABORT_INITIAL, q * x + 1, q * x);
        gfold_default_problem(&p);
        p.r0[0] = i % 2 ? x : -x;
        p.r0[1] = i % 4 < 2 ? 1 : -1;
        p.r0[2] = x;
        p.p_gs = p.q_gs = q;
        accepted(s, &p, r, 0);
        p.r0[1] = 0;
        reject(s, &p, GFOLD_INFEASIBLE, &r, "one unit to the boundary");
    }
}

#ifdef GFOLD_WITH_SOLVER
static void random_problem(Tests *s, GFoldProblem *p, uint32_t reason)
{
    const int64_t scale = INT64_C(1000000000000);
    gfold_default_problem(p);
    switch (reason) {
    case GFOLD_ABORT_INITIAL:
        p->r0[0] = (int64_t)(random_word(s) % UINT64_C(20000000000001)) - 10 * scale;
        p->r0[1] = (int64_t)(random_word(s) % UINT64_C(20000000000001)) - 10 * scale;
        p->r0[2] = -1 - (int64_t)(random_word(s) % UINT64_C(10000000000000));
        p->p_gs = 1 + (int64_t)(random_word(s) % 1000u);
        p->q_gs = 1 + (int64_t)(random_word(s) % 1000u);
        break;
    case GFOLD_ABORT_MIN_BURN:
        p->z_dry = -(int64_t)(random_word(s) % 256000000u);
        break;
    case GFOLD_ABORT_IMPULSE:
        p->v0[0] = (int64_t)(random_word(s) % UINT64_C(80000000001)) - 40000 * GFOLD_S;
        p->v0[1] = (int64_t)(random_word(s) % UINT64_C(80000000001)) - 40000 * GFOLD_S;
        p->v0[2] = -3000 * GFOLD_S - (int64_t)(random_word(s) % UINT64_C(37000000001));
        break;
    case GFOLD_ABORT_MOMENT:
        p->r0[0] = (int64_t)(random_word(s) % UINT64_C(1000000000001)) - scale / 2;
        p->r0[1] = (int64_t)(random_word(s) % UINT64_C(1000000000001)) - scale / 2;
        p->r0[2] = scale + (int64_t)(random_word(s) % UINT64_C(9000000000001));
        break;
    default:
        p->v0[1] = 600 * GFOLD_S + (int64_t)(random_word(s) % 300000001u);
        break;
    }
}

static void differentials(Tests *s)
{
    uint32_t j;
    int i;
    for (j = GFOLD_ABORT_INITIAL; j <= GFOLD_ABORT_TILT; ++j) {
        for (i = 0; i < 256; ++i) {
            GFoldProblem p;
            GFoldCertificate c;
            GFoldSolverReport r;
            uint32_t status;
            random_problem(s, &p, j);
            status = gfold_int_solve(&p, &c, &r);
            ++s->inputs;
            check(s, status == GFOLD_INFEASIBLE && r.reason == j, "expected strict reason");
            check(s, gfold_abort_gate(&p, status, &r) == GFOLD_ABORT_GATE_OK,
                  "planner separation");
            single_bits(s, &p, r);
        }
    }
}

static void other_exits(Tests *s)
{
    int i;
    for (i = 0; i < 4; ++i) {
        const uint32_t expected[4] = {GFOLD_SOLVED, GFOLD_OFF_GRID,
                                      GFOLD_NO_CERTIFICATE, GFOLD_ITERATE_RANGE};
        GFoldProblem p;
        GFoldCertificate c;
        GFoldSolverReport r;
        uint32_t status;
        gfold_default_problem(&p);
        if (i == 1) {
            ++p.v0[0];
        } else if (i == 2) {
            p.v0[1] = 16 * GFOLD_S;
        } else if (i == 3) {
            p.r0[0] = p.v0[0] = 0;
            p.r0[2] = INT64_C(519400000000);
            p.v0[2] = -340000000;
            p.g0 = GFOLD_S;
            p.amin = p.p_tilt = 1;
        }
        status = gfold_int_solve(&p, &c, &r);
        check(s, status == expected[i], "alternative solver exit");
        reject(s, &p, status, &r, "rejected alternative exit");
        reject(s, &p, GFOLD_INFEASIBLE, &r, "substituted status");
    }
}
#endif

int main(void)
{
    Tests s = {0, 0, 0, 0, 0, UINT64_C(746110382721)};
    hand_cases(&s);
    bad_inputs(&s);
    near_boundary(&s);
#ifdef GFOLD_WITH_SOLVER
    differentials(&s);
    other_exits(&s);
#endif
    check(&s, s.mask == 255, "all return codes");
    printf("Accepted inputs %" PRIu32 ", single-bit changes %" PRIu32
           ", result mask %02" PRIx32 "\n", s.inputs, s.mutations, s.mask);
    printf("Report tests completed with %" PRIu32 " checks, %" PRIu32 " failures.\n",
           s.checks, s.errors);
    return s.errors != 0;
}

