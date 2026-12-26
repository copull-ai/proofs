/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted arithmetic and iteration tests. Compile this translation unit
 * with gfold_flight_gate.c. Including the solver here exposes its internal
 * arithmetic to tests without enlarging the production interface.
 */
#include "gfold_int_solver.c"
#include "gfold_exact_family.h"
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    uint32_t count, errors;
    uint64_t state;
} Tests;

static void expect(Tests *t, int ok, const char *why)
{
    ++t->count;
    if (!ok) {
        if (t->errors < 8) {
            printf("Check %" PRIu32 " failed at %s\n", t->count, why);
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

static int64_t sample(Tests *t, int64_t radius)
{
    return (int64_t)(next_word(t) % (uint64_t)(2 * radius + 1)) - radius;
}

/* Independent bitwise products for checking the production limb square. */
static Wide reference_square(uint64_t x)
{
    Wide p = {0, x}, q = {0, 0};
    int j;
    for (j = 0; j < 64; ++j) {
        if (x & 1u) {
            const uint64_t low = q.lo + p.lo;
            q.hi += p.hi + (uint64_t)(low < q.lo);
            q.lo = low;
        }
        p.hi = (p.hi << 1) | (p.lo >> 63);
        p.lo <<= 1;
        x >>= 1;
    }
    return q;
}

static void root_case(Tests *t, uint64_t x)
{
    const Wide want = reference_square(x);
    const Wide got = square_u64(x);
    Wide a = want;
    expect(t, want.hi == got.hi && want.lo == got.lo, "limb product");
    expect(t, isqrt_u128(want) == x, "perfect square");
    if (x != 0) {
        if (!a.lo) {
            --a.hi;
        }
        --a.lo;
        expect(t, isqrt_u128(a) == x - 1, "below a square");
        a = want;
        ++a.lo;
        if (!a.lo) {
            ++a.hi;
        }
        expect(t, isqrt_u128(a) == x, "above a square");
    }
}

static void arithmetic(Tests *t)
{
    const int64_t scaled[3] = {INT64_C(3000000000000000),
                               INT64_C(4000000000000000), 1};
    const int64_t h = INT64_C(5000000000000000);
    int j;
    root_case(t, 0);
    root_case(t, UINT64_MAX);
    for (j = 0; j < 64; ++j) {
        const uint64_t x = UINT64_C(1) << j;
        root_case(t, x - 1);
        root_case(t, x);
        root_case(t, x + 1);
    }
    for (j = 0; j < 2048; ++j) {
        root_case(t, next_word(t));
    }
    expect(t, length(scaled, 2, 1) == h, "large right triangle");
    expect(t, length(scaled, 3, 0) == h, "large lower endpoint");
    expect(t, length(scaled, 3, 1) == h + 1, "large upper endpoint");
    expect(t, magnitude(INT64_MIN) == (UINT64_C(1) << 63), "signed minimum");
    expect(t, nearest(-5, 2) == -3 && nearest(5, 2) == 3, "ties");
}

static void polar_case(Tests *t, int dim)
{
    int i;
    int64_t z[4], saved[4];
    int64_t norm = 0, ball[3];
    for (i = 0; i <= dim; ++i) {
        z[i] = sample(t, 50 * GFOLD_S);
    }
    unit_ball(z, ball);
    for (i = 0; i < 3; ++i) {
        norm += ball[i] * ball[i];
    }
    expect(t, norm <= GFOLD_S * GFOLD_S, "inward unit ball");
    expect(t, polar(z, dim), "polar range");
    norm = 0;
    for (i = 0; i < dim; ++i) {
        norm += z[i] * z[i];
    }
    expect(t, z[dim] <= 0 && norm <= z[dim] * z[dim], "polar membership");
    for (i = 0; i <= dim; ++i) {
        saved[i] = z[i];
    }
    expect(t, polar(z, dim), "polar replay range");
    for (i = 0; i <= dim; ++i) {
        expect(t, z[i] == saved[i], "polar idempotence");
    }
}

static void projection_case(Tests *t)
{
    Endpoint a;
    Primal x;
    int64_t before[GFOLD_N], c = 0, m = 0, v = 0, ksum = 0;
    int k;
    a.total[0] = a.moment[0] = 0;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t y = sample(t, 10 * GFOLD_S);
        before[k] = x.u[k][0] = sample(t, 2 * GFOLD_S);
        a.total[0] += y;
        a.moment[0] += (2 * k - 31) * y;
        c += y - before[k];
        m += (2 * k - 31) * (y - before[k]);
    }
    expect(t, project_axis(&x, &a, 0), "projector range");
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t correction = x.u[k][0] - before[k];
        const int64_t ideal = 341 * c + (2 * k - 31) * m;
        expect(t, within(10912 * correction - ideal, 30 * 10912), "repair size");
        v += x.u[k][0];
        ksum += k * x.u[k][0];
        before[k] = x.u[k][0];
    }
    expect(t, v == a.total[0] && 2 * ksum - 31 * v == a.moment[0], "moments");
    expect(t, project_axis(&x, &a, 0), "projector replay range");
    for (k = 0; k < GFOLD_N; ++k) {
        expect(t, before[k] == x.u[k][0], "projector idempotence");
    }
}

static void projections(Tests *t)
{
    int64_t z[3] = {3, 4, 1};
    int j;
    expect(t, polar(z, 2) && z[0] == 1 && z[1] == 1 && z[2] == -2,
           "polar middle branch");
    for (j = 0; j < 2048; ++j) {
        polar_case(t, 2);
        polar_case(t, 3);
        projection_case(t);
    }
}

static int same_packet(const GFoldCertificate *a, const GFoldCertificate *b)
{
    int i, k;
    for (i = 0; i < 3; ++i) {
        if (a->d[i] != b->d[i]) {
            return 0;
        }
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (a->sigma[k] != b->sigma[k]) {
            return 0;
        }
        for (i = 0; i < 3; ++i) {
            if (a->u[k][i] != b->u[k][i]) {
                return 0;
            }
        }
    }
    return 1;
}

static int exact_equalities(const GFoldCertificate *a)
{
    int k, i;
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t dot = 0, sq = 0;
        for (i = 0; i < 3; ++i) {
            dot += a->d[i] * a->u[k][i];
            sq += a->u[k][i] * a->u[k][i];
        }
        if (dot != GFOLD_S * a->sigma[k] || sq != a->sigma[k] * a->sigma[k]) {
            return 0;
        }
    }
    return 1;
}

static int recover_seed(const GFoldProblem *p, const GFoldCertificate *a)
{
    Search b;
    GFoldSolverReport r;
    int k, i;
    clear_report(&r);
    if (endpoints(p, &b.goal, &r) != GFOLD_SOLVED || !seed(&b)) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (b.x.s[k] != a->sigma[k]) {
            return 0;
        }
        for (i = 0; i < 3; ++i) {
            if (b.x.u[k][i] != a->u[k][i] || b.goal.direction[i] != a->d[i]) {
                return 0;
            }
        }
    }
    return 1;
}

/* Every integral arithmetic progression of length 32 in [665,1200]. */
static void affine_family(Tests *t)
{
    int a, step, count = 0;
    for (step = -17; step <= 17; ++step) {
        for (a = 665; a <= 1200; ++a) {
            GFoldProblem p;
            GFoldCertificate c;
            int64_t coeff[GFOLD_N];
            int k;
            const int last = a + 31 * step;
            if (last < 665 || last > 1200) {
                continue;
            }
            for (k = 0; k < GFOLD_N; ++k) {
                coeff[k] = a + step * k;
            }
            ++count;
            expect(t, gfold_exact_example(coeff, &p, &c) == GFOLD_OK, "affine gate");
            expect(t, exact_equalities(&c), "affine equalities");
            expect(t, recover_seed(&p, &c), "affine recovery");
            if ((a == 748 && step == 0) || (a == 717 && step == 2)) {
                GFoldCertificate packet;
                GFoldSolverReport report;
                expect(t, gfold_int_solve(&p, &packet, &report) == GFOLD_SOLVED,
                       "affine full solve");
                expect(t, same_packet(&packet, &c), "affine full packet");
            }
        }
    }
    expect(t, count == 9274, "number of arithmetic progressions");
}

static void arbitrary_family(Tests *t)
{
    GFoldProblem p;
    GFoldCertificate c;
    int64_t values[GFOLD_N];
    int i, k;
    for (i = 0; i < 512; ++i) {
        for (k = 0; k < GFOLD_N; ++k) {
            values[k] = 665 + (int64_t)(next_word(t) % 536);
        }
        expect(t, gfold_exact_example(values, &p, &c) == GFOLD_OK, "mixed gate");
        expect(t, exact_equalities(&c), "mixed equalities");
    }
    values[9] = 664;
    expect(t, gfold_exact_example(values, &p, &c) == GFOLD_PARAMETER_RANGE, "low");
    values[9] = 1201;
    expect(t, gfold_exact_example(values, &p, &c) == GFOLD_PARAMETER_RANGE, "high");
    values[9] = INT64_MIN;
    expect(t, gfold_exact_example(values, &p, &c) == GFOLD_PARAMETER_RANGE, "minimum");
    values[9] = INT64_MAX;
    expect(t, gfold_exact_example(values, &p, &c) == GFOLD_PARAMETER_RANGE, "maximum");
    expect(t, gfold_exact_example(0, &p, &c) == GFOLD_NULL, "null coefficients");
}

/* Check the moment equations and every dual cone directly after an update. */
static int invariants(const GFoldProblem *p, const Search *b)
{
    int64_t r[3], v[3];
    int i, k;
    for (i = 0; i < 3; ++i) {
        r[i] = p->r0[i] + 320 * p->v0[i];
        v[i] = p->v0[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        const Multipliers *m = &b->y.step[k];
        int64_t a = 0, g = 0;
        const int64_t t = m->thrust[3], z = m->slope[2];
        for (i = 0; i < 3; ++i) {
            const int64_t u = b->x.u[k][i] - (i == 2 ? p->g0 : 0);
            r[i] += 25 * (63 - 2 * k) * u;
            v[i] += 5 * u;
            a += m->thrust[i] * m->thrust[i];
            if (i < 2) {
                g += m->slope[i] * m->slope[i];
            }
        }
        if (t > 0 || z > 0 || t * t < a || z * z < g ||
            m->tilt < 0 || m->lower < 0 || m->upper < 0) {
            return 0;
        }
    }
    return !r[0] && !r[1] && !r[2] && !v[0] && !v[1] && !v[2] && b->y.dry >= 0;
}

static void trace_header(void)
{
    puts("# SPDX-License-Identifier: MIT");
    puts("# Copyright (c) 2026 Natsuki Yamaguchi (Copull)");
    puts("step\tgate\tfuel_sum\tsigma0\tbest");
}

static int64_t observe(Tests *t, const GFoldProblem *p, Search *b,
                       GFoldCertificate *c, GFoldSolverReport *r, int trace)
{
    int k;
    int64_t total = 0;
    candidate(p, b, c, r);
    expect(t, invariants(p, b), "iterate invariants");
    for (k = 0; k < GFOLD_N; ++k) {
        total += length(b->x.u[k], 3, 1);
    }
    if (trace) {
        printf("%" PRIu32 "\t%" PRIu32 "\t%" PRId64 "\t%" PRId64 "\t%" PRIu32 "\n",
               r->iterations, r->last_gate, total, length(b->x.u[0], 3, 1), r->selected);
    }
    return total;
}

static void check_active(Tests *t, const GFoldProblem *p, const GFoldCertificate *c,
                         const GFoldSolverReport *r, int64_t best)
{
    GFoldCertificate packet;
    GFoldSolverReport replay;
    expect(t, r->seed_gate == GFOLD_LINEAR_MAX, "initial violation");
    expect(t, r->selected == 61 && best == 374185429, "best active iterate");
    expect(t, c->sigma[0] == 11873432, "active first interval");
    expect(t, gfold_flight_gate(p, c) == GFOLD_OK, "active independent gate");
    expect(t, gfold_int_solve(p, &packet, &replay) == GFOLD_SOLVED, "active solve");
    expect(t, replay.selected == 61 && replay.iterations == 128, "active replay");
    expect(t, same_packet(&packet, c), "active replay packet");
}

static void active_case(Tests *t, int trace)
{
    GFoldProblem p;
    GFoldCertificate c;
    GFoldSolverReport r;
    Search b;
    uint32_t i, first = GFOLD_NOT_CHECKED;
    gfold_default_problem(&p);
    p.r0[2] = 32 * GFOLD_S * 1450;
    p.v0[1] = 4 * GFOLD_S;
    p.amax = 11874000;
    p.amin = 4749600;
    clear_report(&r);
    clear_packet(&c);
    if (endpoints(&p, &b.goal, &r) != GFOLD_SOLVED || !seed(&b)) {
        expect(t, 0, "active initialization");
        return;
    }
    if (trace) {
        trace_header();
    }
    for (i = 0; i <= GFOLD_SOLVER_ITERATIONS; ++i) {
        int64_t total;
        if (i && (!dual_update(&p, &b) || !primal_update(&p, &b))) {
            expect(t, 0, "active update");
            return;
        }
        r.iterations = i;
        total = observe(t, &p, &b, &c, &r, trace);
        if (!i) {
            expect(t, total == 374185432, "initial objective");
        }
        if (r.last_gate == GFOLD_OK && first == GFOLD_NOT_CHECKED) {
            first = i;
            expect(t, total == 374185435, "first feasible objective");
        }
    }
    expect(t, first == 14, "first feasible iteration");
    check_active(t, &p, &c, &r, b.best);
}

int main(int argc, char **argv)
{
    Tests t = {0, 0, UINT64_C(2726160115485201)};
    if (argc == 2 && argv[1][0] == 't' && argv[1][1] == '\0') {
        active_case(&t, 1);
    } else if (argc == 1) {
        arithmetic(&t);
        projections(&t);
        affine_family(&t);
        arbitrary_family(&t);
        active_case(&t, 0);
        printf("Solver tests completed with %" PRIu32 " checks, %" PRIu32
               " failures.\n", t.count, t.errors);
    } else {
        return 2;
    }
    return t.errors != 0;
}
