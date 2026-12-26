/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted validation of time-dependent coefficient intervals and
 * transverse correction. Link with the complete continuous gate.
 */
#include "gfold_int_solver.c"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

enum { total_limit = 129, moment_limit = 31 * total_limit, unit = 3730000 };
typedef struct {
    uint32_t checks, errors, pairs, feasible;
    uint64_t state;
} Tests;
typedef struct { unsigned char seen[total_limit + 1][moment_limit + 1]; } Table;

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

static uint64_t next_word(Tests *t)
{
    t->state ^= t->state << 13;
    t->state ^= t->state >> 7;
    t->state ^= t->state << 17;
    return t->state;
}

/* On the test direction (1,-2,3730000), the length of c units lies
 * strictly between c*3730000 and c*3730000+1 for 1 <= c <= 129.
 */
static int64_t radius(int c)
{
    return c * (int64_t)unit + (c != 0);
}

static int64_t energy(int c)
{
    const int64_t z = c * (int64_t)unit;
    return z * z + 5 * c * c;
}

static int reference_low(int k, int t, int c)
{
    const int64_t past = (int64_t)t * unit + k;
    const int64_t end = past + 25000000;
    const int64_t scale = end <= 150000000 ? 93 : end <= 300000000 ? 88 :
                          end <= 450000000 ? 82 : 77;
    const int64_t lower = 9600000;
    return scale * scale * energy(c) >= 10000 * lower * lower
        && radius(c) * GFOLD_Z >= lower * (GFOLD_Z + past);
}

static int reference_high(int k, int t, int c)
{
    const int64_t start = radius(t) - k;
    const int64_t scale = start <= 150000000 ? 100 : start <= 300000000 ? 94 :
                          start <= 450000000 ? 89 : 83;
    const int64_t upper = 20000000;
    return scale * scale * energy(c) <= 10000 * upper * upper
        && radius(c) * GFOLD_Z <= upper * (GFOLD_Z + radius(t));
}

static int cap(int k, int smallest)
{
    int c, best = 0;
    for (c = 1; c <= 6; ++c) {
        if (reference_high(k, smallest, c)) {
            best = c;
        }
    }
    return best;
}

static void clear(Table *a)
{
    int t, m;
    for (t = 0; t <= total_limit; ++t) {
        for (m = 0; m <= moment_limit; ++m) {
            a->seen[t][m] = 0;
        }
    }
}

static void extend(const Table *a, Table *b, int k, int upper)
{
    int t, c, m;
    clear(b);
    for (t = 0; t <= total_limit; ++t) {
        for (c = 1; c <= upper && t + c <= total_limit; ++c) {
            if (!reference_low(k, t, c)) {
                continue;
            }
            for (m = 0; m <= k * t; ++m) {
                if (a->seen[t][m]) {
                    b->seen[t + c][m + k * c] = 1;
                }
            }
        }
    }
}

static int reached(const Table *a, int t)
{
    int m;
    for (m = 0; m <= 31 * t; ++m) {
        if (a->seen[t][m]) {
            return 1;
        }
    }
    return 0;
}

/* A direct table in (total, first moment). This recursion never uses
 * the predecessor search or area bounds under test. */
static void enumerate(Tests *tests, const Table *from, Table *to,
                      const Prefix *bounds, int k)
{
    int low = total_limit + 1, high = -1;
    int t, upper;
    for (t = 0; t <= total_limit; ++t) {
        const int valid = reached(from, t);
        check(tests, valid == (bounds->lo[k] <= t && t <= bounds->hi[k]),
              "reachable total interval");
        if (valid) {
            low = t < low ? t : low;
            high = t;
        }
    }
    check(tests, high >= low, "nonempty interval");
    upper = cap(k, low);
    check(tests, upper == bounds->cap[k], "independent cap");
    extend(from, to, k, upper);
}

static int reconstruct(const GFoldProblem *p, const Profile *a, const Prefix *b,
                       int slots, int t, int m)
{
    int k;
    int64_t s = t;
    int64_t area = (slots - 1) * s - m;
    int64_t tt = 0, mm = 0;
    for (k = slots - 1; k >= 0; --k) {
        int64_t x;
        if (!predecessor(p, a, b, k, &s, &area, &x)) {
            return 0;
        }
        if (s < 0 || s > total_limit || x < 1 || x > 6 ||
            !reference_low(k, (int)s, (int)x) ||
            !reference_high(k, (int)b->lo[k], (int)x)) {
            return -1;
        }
        tt += x;
        mm += k * x;
    }
    if (s || area) {
        return 0;
    }
    return tt == t && mm == m ? 1 : -1;
}

static void compare_rows(Tests *s, const GFoldProblem *p, const Profile *a,
                         const Prefix *b, const Table *table, int n)
{
    int t, m;
    for (t = (int)b->lo[n]; t <= b->hi[n]; ++t) {
        for (m = 0; m <= (n - 1) * t; ++m) {
            const int want = table->seen[t][m];
            const int got = reconstruct(p, a, b, n, t, m);
            check(s, got == want, "time-dependent reachability");
            ++s->pairs;
            s->feasible += (uint32_t)want;
        }
    }
}

static void time_dependent(Tests *s)
{
    Table table[2];
    GFoldProblem p;
    Profile a = {0};
    Prefix b;
    int k;
    gfold_default_problem(&p);
    p.amin = 9600000;
    a.ray.axis[0] = 1;
    a.ray.axis[1] = -2;
    a.ray.axis[2] = unit;
    a.ray.total = total_limit;
    a.ray.norm2 = energy(1);
    if (!prefix_bounds(&p, &a, &b)) {
        check(s, 0, "time-dependent initial bounds");
        return;
    }
    clear(&table[0]);
    table[0].seen[0][0] = 1;
    for (k = 0; k < GFOLD_N; ++k) {
        enumerate(s, &table[k % 2], &table[1 - k % 2], &b, k);
        if (k == 8 || k == 31) {
            compare_rows(s, &p, &a, &b, &table[1 - k % 2], k + 1);
        }
    }
    check(s, b.cap[0] == 5 && b.cap[31] == 6, "upper bound changed");
    check(s, b.lo[1] == 3 && b.lo[32] - b.lo[31] == 4, "lower bound changed");
}

static int64_t absolute(int64_t x)
{
    return x < 0 ? -x : x;
}

static void setup(GFoldProblem *p)
{
    gfold_default_problem(p);
    p->r0[0] = INT64_C(16834150400);
    p->r0[1] = INT64_C(7350528000);
    p->r0[2] = INT64_C(198889267200);
    p->v0[0] = -90823680;
    p->v0[1] = -39657600;
    p->v0[2] = -858378240;
}

static void shape(Tests *s, const GFoldProblem *p, const Endpoint *e,
                  const Profile *a, const Primal *x)
{
    const int64_t c = e->total[2];
    GFoldCertificate packet;
    int64_t error[2], total[3] = {0}, moment[3] = {0};
    int64_t z = 0, fuel = 0;
    int i, k;
    for (i = 0; i < 2; ++i) {
        const int64_t pred = e->total[i] * e->moment[2] / c;
        const int64_t delta = absolute(e->moment[i] - pred) + 1;
        error[i] = 32 + (31 * delta + 10911) / 10912;
    }
    check(s, a->err == error[0] + error[1], "summed correction bound");
    for (i = 0; i < 3; ++i) {
        packet.d[i] = e->direction[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t y = x->u[k][2];
        const int64_t low = y * a->lower / c - a->err;
        const int64_t high = (y * a->upper + c - 1) / c + a->err;
        int64_t norm2 = 0;
        check(s, z * a->lower / c - k * a->err <= fuel &&
                 fuel <= (z * a->upper + c - 1) / c + k * (a->err + 1),
              "prefix envelopes");
        for (i = 0; i < 3; ++i) {
            const int64_t u = x->u[k][i];
            if (i < 2) {
                check(s, absolute(u * c - y * e->total[i]) <= c * error[i],
                      "horizontal correction");
            }
            norm2 += u * u;
            total[i] += u;
            moment[i] += (2 * k - 31) * u;
            packet.u[k][i] = u;
        }
        check(s, 0 <= low && low * low <= norm2 && norm2 <= high * high,
              "length envelopes");
        packet.sigma[k] = length(x->u[k], 3, 1);
        fuel += packet.sigma[k];
        z += y;
    }
    for (i = 0; i < 3; ++i) {
        check(s, total[i] == e->total[i] && moment[i] == e->moment[i],
              "exact endpoint recovery");
    }
    check(s, gfold_flight_gate_continuous(p, &packet) == GFOLD_OK,
          "whole-interval gate");
}

static void transverse(Tests *s)
{
    int j;
    for (j = 0; j < 258; ++j) {
        GFoldProblem p;
        GFoldSolverReport r;
        Endpoint e;
        Profile a;
        Primal x;
        setup(&p);
        if (j < 2) {
            p.v0[1] += j == 0 ? 16 * GFOLD_S : -16 * GFOLD_S;
        } else {
            p.v0[0] += 50 * ((int64_t)(next_word(s) % UINT64_C(120001)) - 60000);
            p.v0[1] += 50 * ((int64_t)(next_word(s) % UINT64_C(520001)) - 260000);
        }
        clear_report(&r);
        if (endpoints(&p, &e, &r) != GFOLD_SOLVED ||
            !vertical_profile(&e, &a) || !recover_controls(&p, &e, &a, &x)) {
            check(s, 0, "vertical profile");
            continue;
        }
        shape(s, &p, &e, &a, &x);
        if (j < 2) {
            check(s, x.u[0][0] * x.u[31][1] != x.u[31][0] * x.u[0][1],
                  "transverse component");
        }
    }
}

int main(void)
{
    Tests s = {0, 0, 0, 0, UINT64_C(718031350238255)};
    time_dependent(&s);
    transverse(&s);
    printf("Compared %" PRIu32 " moment pairs, %" PRIu32 " feasible.\n",
           s.pairs, s.feasible);
    printf("Time-dependent recovery completed with %" PRIu32 " checks, %" PRIu32
           " failures.\n", s.checks, s.errors);
    return s.errors != 0;
}

