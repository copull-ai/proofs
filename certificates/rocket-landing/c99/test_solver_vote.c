/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Three independent solver calls followed by whole-interval voting.
 * This hosted test changes every control, slack and dual coordinate.
 */
#include "gfold_int_solver.h"
#include "gfold_exact_family.h"
#include <inttypes.h>
#include <stdio.h>

enum { fields = 4 * GFOLD_N + 3 };
typedef struct { uint32_t checks, errors, ballots, cases; } Tests;

static void check(Tests *t, int ok, const char *why)
{
    ++t->checks;
    if (!ok) {
        if (t->errors < 8) {
            printf("Check %" PRIu32 " failed at %s\n", t->checks, why);
        }
        ++t->errors;
    }
}

static int64_t *field(GFoldCertificate *x, int j)
{
    if (j < 3 * GFOLD_N) {
        return &x->u[j / 3][j % 3];
    }
    if (j < 4 * GFOLD_N) {
        return &x->sigma[j - 3 * GFOLD_N];
    }
    return &x->d[j - 4 * GFOLD_N];
}

static void ballot(Tests *t, const GFoldProblem *p, const GFoldCertificate x[3],
                   uint32_t status, uint32_t lane)
{
    uint32_t chosen = 99;
    const uint32_t result = gfold_flight_vote_continuous(p, &x[0], &x[1], &x[2], &chosen);
    ++t->ballots;
    check(t, result == status, "ballot status");
    check(t, chosen == lane, "ballot lane");
}

static void alter(Tests *t, const GFoldProblem *p, GFoldCertificate x[3], int j)
{
    const int64_t v = *field(&x[0], j);
    const uint32_t bad = j < 3 * GFOLD_N ? GFOLD_CONTROL_RANGE :
                         j < 4 * GFOLD_N ? GFOLD_SIGMA_RANGE : GFOLD_DUAL_RANGE;
    int i;
    for (i = 0; i < 3; ++i) {
        check(t, *field(&x[i], j) == v, "repeat solver field");
        *field(&x[i], j) = v + 1;
        ballot(t, p, x, GFOLD_OK, i == 0 ? 1u : 0u);
        *field(&x[i], j) = v;
    }
    *field(&x[0], j) = v + 1;
    *field(&x[1], j) = v - 1;
    ballot(t, p, x, GFOLD_NO_MAJORITY, GFOLD_NO_LANE);
    for (i = 0; i < 3; ++i) {
        *field(&x[0], j) = INT64_MAX;
        *field(&x[1], j) = INT64_MAX;
        *field(&x[2], j) = INT64_MAX;
        *field(&x[i], j) = v;
        ballot(t, p, x, bad, GFOLD_NO_LANE);
    }
    for (i = 0; i < 3; ++i) {
        *field(&x[i], j) = INT64_MIN;
    }
    ballot(t, p, x, bad, GFOLD_NO_LANE);
    for (i = 0; i < 3; ++i) {
        *field(&x[i], j) = v;
    }
}

static void run(Tests *t, const char *name, const GFoldProblem *p)
{
    GFoldCertificate x[3];
    GFoldSolverReport r[3];
    int i;
    ++t->cases;
    for (i = 0; i < 3; ++i) {
        GFoldProblem local = *p;
        if (gfold_int_solve(&local, &x[i], &r[i]) != GFOLD_SOLVED) {
            check(t, 0, name);
            return;
        }
        check(t, gfold_flight_gate_continuous(p, &x[i]) == GFOLD_OK, name);
        check(t, r[i].selected == r[0].selected, "repeat selection");
    }
    ballot(t, p, x, GFOLD_OK, 0);
    for (i = 0; i < fields; ++i) {
        alter(t, p, x, i);
    }
    ballot(t, p, x, GFOLD_OK, 0);
    printf("%s selected %" PRIu32 " after %" PRIu32 " updates\n",
           name, r[0].selected, r[0].iterations);
}

static void profiles(Tests *t)
{
    GFoldProblem p;
    GFoldCertificate c;
    int64_t v[GFOLD_N];
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        v[k] = 748;
    }
    check(t, gfold_exact_example(v, &p, &c) == GFOLD_OK, "constant input");
    run(t, "constant", &p);
    for (k = 0; k < GFOLD_N; ++k) {
        v[k] = 717 + 2 * k;
    }
    check(t, gfold_exact_example(v, &p, &c) == GFOLD_OK, "affine input");
    run(t, "affine", &p);
#ifdef GFOLD_SELECTED_RAY
    for (k = 0; k < GFOLD_N; ++k) {
        v[k] = k < 16 ? 665 : 1200;
    }
    check(t, gfold_exact_example(v, &p, &c) == GFOLD_OK, "jump input");
    run(t, "uniform bounds", &p);
#endif
#ifdef GFOLD_SELECTED_VARYING
    gfold_default_problem(&p);
    p.r0[0] = INT64_C(16834150400);
    p.r0[1] = INT64_C(7350528000);
    p.r0[2] = INT64_C(198889267200);
    p.v0[0] = -90823680;
    p.v0[1] = -39657600;
    p.v0[2] = -858378240;
    run(t, "time-dependent bounds", &p);
#endif
#ifdef GFOLD_SELECTED_DIVERT
    p.v0[1] = -23657600;
    run(t, "transverse positive", &p);
    p.v0[1] = -55657600;
    run(t, "transverse negative", &p);
#endif
}

int main(void)
{
    Tests t = {0, 0, 0, 0};
    GFoldProblem p;
    gfold_default_problem(&p);
    run(&t, "reference", &p);
    p.v0[1] = 4 * GFOLD_S;
    run(&t, "lateral", &p);
    p.r0[2] = 32 * GFOLD_S * 1450;
    p.amax = 11874000;
    p.amin = 4749600;
    run(&t, "active throttle", &p);
    p.amax = 11874950;
    p.amin = 4749980;
    run(&t, "binding upper limit", &p);
    profiles(&t);
    printf("%" PRIu32 " inputs, %d fields per packet, %" PRIu32
           " ballots, %" PRIu32 " checks, %" PRIu32 " errors.\n",
           t.cases, fields, t.ballots, t.checks, t.errors);
    return t.errors != 0;
}
