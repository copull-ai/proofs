/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted tests for integer coefficient recovery. As in the main arithmetic
 * test, link the gate separately and include the solver only here.
 */
#include "gfold_int_solver.c"
#include "gfold_exact_family.h"
#include <inttypes.h>
#include <stdio.h>

enum { max_h = 3, max_t = 32 * max_h, max_m = 496 * max_h };
typedef struct {
    uint32_t checks, errors, dp_pairs, realized;
    uint64_t state;
} Tests;

static void check(Tests *t, int ok, const char *why)
{
    ++t->checks;
    if (!ok) {
        if (t->errors < 8) {
            printf("Failure at %s\n", why);
        }
        ++t->errors;
    }
}

static uint64_t next_word(Tests *t)
{
    t->state ^= t->state << 13;
    t->state ^= t->state >> 7;
    t->state ^= t->state << 17;
    return t->state;
}

static int verify_coefficients(const Ray *r, int64_t lo, int64_t hi, const int64_t c[32])
{
    int64_t total = 0, first = 0;
    int k;
    for (k = 0; k < 32; ++k) {
        if (c[k] < lo || c[k] > hi) {
            return 0;
        }
        total += c[k];
        first += k * c[k];
    }
    return total == r->total && first == r->first;
}

/* A direct subset recursion with h copies of each index. No endpoint
 * formula, solver predicate or binary search enters the reference table.
 */
static void reference(unsigned char seen[max_t + 1][max_m + 1], int h)
{
    int k, copy, s, m, count = 0;
    seen[0][0] = 1;
    for (k = 0; k < GFOLD_N; ++k) {
        for (copy = 0; copy < h; ++copy) {
            ++count;
            for (s = count; s >= 1; --s) {
                for (m = k; m <= 496 * h; ++m) {
                    if (seen[s - 1][m - k]) {
                        seen[s][m] = 1;
                    }
                }
            }
        }
    }
}

static void exhaustive(Tests *t, int h)
{
    unsigned char seen[max_t + 1][max_m + 1] = {{0}};
    const int64_t lo = 7, hi = lo + h;
    int s, m;
    reference(seen, h);
    for (s = -1; s <= 32 * h + 1; ++s) {
        for (m = -1; m <= 496 * h + 1; ++m) {
            const int reachable = s >= 0 && s <= 32 * h &&
                                  m >= 0 && m <= 496 * h && seen[s][m];
            Ray r;
            int64_t c[32];
            int found;
            r.total = 32 * lo + s;
            r.first = 496 * lo + m;
            found = bounded_moments(&r, lo, hi, c);
            check(t, reachable == found, "reachability table");
            ++t->dp_pairs;
            if (found) {
                ++t->realized;
                check(t, verify_coefficients(&r, lo, hi, c), "recovered moments");
            }
        }
    }
}

static void large_boxes(Tests *t)
{
    int sample, k;
    int64_t c[32];
    for (sample = 0; sample < 2048; ++sample) {
        const int64_t lo = (int64_t)(next_word(t) % UINT64_C(10000000));
        const int64_t width = GFOLD_MAX_LIMIT - lo;
        Ray r;
        r.total = r.first = 0;
        for (k = 0; k < 32; ++k) {
            const int64_t z = lo + (int64_t)(next_word(t) % (uint64_t)(width + 1));
            r.total += z;
            r.first += k * z;
        }
        check(t, bounded_moments(&r, lo, lo + width, c) &&
                 verify_coefficients(&r, lo, lo + width, c), "wide interval");
    }
}

static int recover(const GFoldProblem *p, GFoldCertificate *c)
{
    Endpoint a;
    GFoldSolverReport r;
    clear_report(&r);
    return endpoints(p, &a, &r) == GFOLD_SOLVED && bounded_search(p, &a, c)
        && gfold_flight_gate(p, c) == GFOLD_OK;
}

static int zero_gap(const GFoldCertificate *c)
{
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        int i;
        int64_t total = 0;
        for (i = 0; i < 3; ++i) {
            total += c->d[i] * c->u[k][i];
        }
        if (total != GFOLD_S * c->sigma[k]) {
            return 0;
        }
    }
    return 1;
}

static void mixed_cases(Tests *t)
{
    GFoldProblem p;
    GFoldCertificate expected, c;
    int64_t coeff[32];
    int i, k;
    for (i = 0; i < 1024; ++i) {
        for (k = 0; k < GFOLD_N; ++k) {
            coeff[k] = 665 + (int64_t)(next_word(t) % 536);
        }
        check(t, gfold_exact_example(coeff, &p, &expected) == GFOLD_OK, "known packet");
        check(t, recover(&p, &c) && zero_gap(&c), "new optimal packet");
    }
}

static void extreme_case(Tests *t, int high_last)
{
    GFoldProblem p;
    GFoldCertificate expected, c;
    GFoldSolverReport r;
    int64_t coeff[32];
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        coeff[k] = (k >= 16) == high_last ? 1200 : 665;
    }
    check(t, gfold_exact_example(coeff, &p, &expected) == GFOLD_OK, "extreme setup");
    check(t, gfold_int_solve(&p, &c, &r) == GFOLD_SOLVED, "extreme solve");
    if (high_last) {
        check(t, r.selected == GFOLD_SELECTED_RAY && r.seed_gate == GFOLD_FORCE_MIN,
              "extreme recovery branch");
    }
    check(t, gfold_flight_gate(&p, &c) == GFOLD_OK && zero_gap(&c), "extreme gate");
    for (k = 0; k < GFOLD_N; ++k) {
        check(t, c.sigma[k] == expected.sigma[k], "unique extremal sequence");
    }
}

static void set_problem(GFoldProblem *p, const int64_t a[3], const int64_t c[32])
{
    int i, k;
    gfold_default_problem(p);
    for (i = 0; i < 3; ++i) {
        p->r0[i] = p->v0[i] = 0;
        for (k = 0; k < GFOLD_N; ++k) {
            const int64_t u = a[i] * c[k] - (i == 2 ? p->g0 : 0);
            p->r0[i] += 25 * (2 * k + 1) * u;
            p->v0[i] -= 5 * u;
        }
    }
}

static void other_axes(Tests *t)
{
    const int64_t a[3] = {-3, 2, 80}, b[3] = {0, 0, 1};
    GFoldProblem p;
    GFoldCertificate packet;
    int64_t c[32];
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        c[k] = 145000 + k * k;
    }
    set_problem(&p, a, c);
    check(t, recover(&p, &packet), "nonintegral length");
    p.r0[1] += 50;
    check(t, !recover(&p, &packet), "incompatible moment");
    for (k = 0; k < GFOLD_N; ++k) {
        c[k] = 11000000 + (int64_t)(next_word(t) % UINT64_C(6000001));
    }
    set_problem(&p, b, c);
    check(t, recover(&p, &packet) && zero_gap(&packet), "axial direction");
}

static void second_cap(Tests *t)
{
    const int64_t a[3] = {584, 255, 15612};
    GFoldProblem p;
    GFoldCertificate packet;
    GFoldSolverReport report;
    Endpoint goal;
    Ray r;
    int64_t c[32];
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        c[k] = k == 31 ? 1280 : 665;
    }
    set_problem(&p, a, c);
    clear_report(&report);
    if (endpoints(&p, &goal, &report) != GFOLD_SOLVED || !ray_direction(&goal, &r)) {
        check(t, 0, "upper endpoint setup");
        return;
    }
    check(t, !ray_trial(&p, &goal, &r, (p.z0 - p.z_dry) / 32, &packet),
          "tight cap excludes final impulse");
    check(t, bounded_search(&p, &goal, &packet) && zero_gap(&packet), "relaxed cap");
    check(t, packet.sigma[31] == p.amax, "attained upper bound");
}

/* This feasible packet uses a lower early thrust than the uniform
 * sufficient bound. Tightening the glide cone separates a successful
 * recovery from a feasible input for which the solver is undecided.
 */
static void undecided_case(Tests *t)
{
    const int64_t a[3] = {584, 255, 15612};
    GFoldProblem p;
    GFoldCertificate packet;
    GFoldSolverReport r;
    int64_t c[32];
    int i, k;
    for (i = 0; i < 3; ++i) {
        packet.d[i] = 64 * a[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        c[k] = k < 16 ? 664 : 1280;
        packet.sigma[k] = 15625 * c[k];
        for (i = 0; i < 3; ++i) {
            packet.u[k][i] = c[k] * a[i];
        }
    }
    set_problem(&p, a, c);
    {
        GFoldCertificate recovered;
        check(t, gfold_flight_gate_continuous(&p, &packet) == GFOLD_OK &&
                 zero_gap(&packet), "independent feasible packet");
        check(t, !recover(&p, &recovered), "common box fails");
        check(t, gfold_int_solve(&p, &recovered, &r) == GFOLD_SOLVED &&
                 r.selected == GFOLD_SELECTED_VARYING && r.last_gate == GFOLD_OK,
              "variable bounds succeed");
        check(t, gfold_flight_gate_continuous(&p, &recovered) == GFOLD_OK &&
                 zero_gap(&recovered), "whole-interval recovery");
    }
    p.q_gs = 4;
    check(t, gfold_flight_gate_continuous(&p, &packet) == GFOLD_OK &&
             zero_gap(&packet), "known packet in tighter glide cone");
    check(t, gfold_int_solve(&p, &packet, &r) == GFOLD_NO_CERTIFICATE,
          "incomplete search status");
    check(t, r.selected == GFOLD_NOT_CHECKED && r.last_gate == GFOLD_FORCE_MIN,
          "incomplete search report");
}

int main(void)
{
    Tests t = {0, 0, 0, 0, UINT64_C(8210617291040315)};
    int h;
    for (h = 0; h <= max_h; ++h) {
        exhaustive(&t, h);
    }
    large_boxes(&t);
    mixed_cases(&t);
    extreme_case(&t, 0);
    extreme_case(&t, 1);
    other_axes(&t);
    second_cap(&t);
    undecided_case(&t);
    printf("Compared %" PRIu32 " moment pairs, %" PRIu32 " feasible.\n",
           t.dp_pairs, t.realized);
    printf("Bounded recovery completed with %" PRIu32 " checks, %" PRIu32
           " failures.\n", t.checks, t.errors);
    return t.errors != 0;
}

