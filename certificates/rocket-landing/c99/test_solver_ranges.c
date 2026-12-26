/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted arithmetic audit. The dense transpose is evaluated directly
 * from later rows. No external numerical package is required.
 */
#include "gfold_int_solver.c"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    uint64_t state;
    uint32_t checks, errors, paths, comparisons;
} Counts;

static void check(Counts *s, int ok, const char *why)
{
    ++s->checks;
    if (!ok) {
        if (s->errors < 8) {
            printf("Check %" PRIu32 " failed at %s\n", s->checks, why);
        }
        ++s->errors;
    }
}

static int64_t random_value(Counts *s, int64_t radius)
{
    s->state ^= s->state << 13;
    s->state ^= s->state >> 7;
    s->state ^= s->state << 17;
    return (int64_t)(s->state % (uint64_t)(2 * radius + 1)) - radius;
}

/* Signed nearest division using the magnitude of the remainder. */
static int64_t rounded(int64_t x, int64_t d)
{
    const int64_t q = x / d, r = x % d;
    const int64_t f = r < 0 ? -r : r;
    if (f < d - f) {
        return q;
    }
    return q + (x < 0 ? -1 : 1);
}

static void residuals(Counts *s)
{
    int a, b;
    for (a = -16; a <= 16; ++a) {
        for (b = -256; b <= 256; ++b) {
            Primal x = {0};
            int64_t total = 0, first = 0;
            int k;
            const int ok = repair(&x, 0, a, b);
            check(s, ok == ((a + b) % 2 == 0), "parity and repair");
            if (!ok) {
                continue;
            }
            for (k = 0; k < GFOLD_N; ++k) {
                const int64_t v = x.u[k][0];
                total += v;
                first += k * v;
                check(s, -29 <= v && v <= 29, "repair magnitude");
            }
            check(s, total == a && 2 * first - 31 * total == b, "repair moments");
        }
    }
}

/* Apply a dense position derivative directly. The implementation uses
 * a reverse running sum. Their integer normalizations must coincide.
 */
static int64_t dense_control(const GFoldProblem *p, const Search *b, int k, int i)
{
    const int64_t c = i == 2 ? p->p_gs : p->q_gs;
    const int64_t d = 51200 * (p->p_gs > p->q_gs ? p->p_gs : p->q_gs);
    const Multipliers *m = &b->y.step[k];
    int64_t sum = 0;
    int j;
    for (j = k + 1; j < GFOLD_N; ++j) {
        sum += 25 * (2 * (j - k) - 1) * b->y.step[j].slope[i];
    }
    return b->x.u[k][i] - m->thrust[i] + (i == 2 ? m->tilt : 0) - rounded(c * sum, d);
}

static int64_t dense_slack(const GFoldProblem *p, const Search *b, int k)
{
    const Multipliers *m = &b->y.step[k];
    int64_t sum = 0;
    int j;
    for (j = k + 1; j < GFOLD_N; ++j) {
        sum += p->amin * b->y.step[j].lower - p->amax * b->y.step[j].upper;
    }
    return b->x.s[k] - GFOLD_S - m->thrust[3] + m->lower - m->upper -
           rounded(p->p_tilt * m->tilt, p->q_tilt) - rounded(sum, GFOLD_Z) -
           rounded(b->y.dry, 32);
}

static void dense_projection(Counts *s, Primal *x, const Endpoint *goal, int i)
{
    int64_t a = goal->total[i], b = goal->moment[i], t, h, q, r;
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        a -= x->u[k][i];
        b -= (2 * k - 31) * x->u[k][i];
    }
    t = goal->total[i];
    h = (goal->moment[i] + 31 * goal->total[i]) / 2;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t y = 341 * a + (2 * k - 31) * b;
        check(s, -INT64_C(13000000000000) < y && y < INT64_C(13000000000000),
              "projection numerator");
        x->u[k][i] += rounded(y,10912);
        t -= x->u[k][i];
        h -= k * x->u[k][i];
    }
    q = h / 31;
    r = h - q * 31;
    x->u[31][i] += q;
    if (r > 0) {
        ++x->u[r][i];
        --t;
    } else if (r < 0) {
        --x->u[-r][i];
        ++t;
    }
    x->u[0][i] += t - q;
}

static void compare(Counts *s, const GFoldProblem *p, Search *b, int extreme)
{
    Primal x;
    int i, k;
    for (k = 0; k < GFOLD_N; ++k) {
        x.s[k] = dense_slack(p,b,k);
        for (i = 0; i < 3; ++i) {
            const int64_t v = dense_control(p,b,k,i);
            check(s, -420 * GFOLD_S < v && v < 420 * GFOLD_S, "preprojection");
            x.u[k][i] = v;
        }
    }
    if (extreme) {
        check(s, x.u[0][2] == 416062500, "largest vertical update");
    }
    for (i = 0; i < 3; ++i) {
        dense_projection(s, &x, &b->goal, i);
    }
    if (!primal_update(p,b)) {
        check(s, 0, "valid dense comparison");
        return;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        check(s, x.s[k] == b->x.s[k], "slack transpose");
        for (i = 0; i < 3; ++i) {
            check(s, x.u[k][i] == b->x.u[k][i], "control transpose");
        }
    }
    ++s->comparisons;
}

static void primal_cases(Counts *s)
{
    int trial;
    for (trial = 0; trial <= 256; ++trial) {
        GFoldProblem p;
        Search b = {0};
        int i, k;
        gfold_default_problem(&p);
        p.p_gs = random_value(s,499) + 501;
        p.q_gs = random_value(s,499) + 501;
        b.goal.total[2] = 373920000;
        b.y.dry = random_value(s, 2 * GFOLD_S) + 2 * GFOLD_S;
        if (!trial) {
            p.p_tilt = 999;
            p.p_gs = p.q_gs = 1000;
            p.amin = p.amax;
            b.y.dry = DUAL_LIMIT;
        }
        for (k = 0; k < GFOLD_N; ++k) {
            Multipliers *m = &b.y.step[k];
            if (trial) {
                b.x.s[k] = random_value(s, 20 * GFOLD_S);
                for (i = 0; i < 3; ++i) {
                    b.x.u[k][i] = random_value(s, 20 * GFOLD_S);
                    m->thrust[i] = random_value(s, 5 * GFOLD_S);
                    m->slope[i] = random_value(s, 5 * GFOLD_S);
                }
                m->thrust[3] = -10 * GFOLD_S;
                m->slope[2] = -8 * GFOLD_S;
                m->lower = random_value(s, 4 * GFOLD_S) + 4 * GFOLD_S;
                m->upper = random_value(s, 4 * GFOLD_S) + 4 * GFOLD_S;
                m->tilt = random_value(s, 4 * GFOLD_S) + 4 * GFOLD_S;
            } else {
                b.x.s[k] = b.x.u[k][2] = PRIMAL_LIMIT;
                m->thrust[2] = m->thrust[3] = -DUAL_LIMIT;
                m->slope[0] = DUAL_LIMIT;
                m->slope[2] = -DUAL_LIMIT;
                m->lower = m->upper = m->tilt = DUAL_LIMIT;
            }
        }
        compare(s, &p, &b, !trial);
    }
}

/* The combinations here include state and iterate corners outside the
 * feasible model. Test the arithmetic before any endpoint rejection. */
static void dual_cases(Counts *s)
{
    int mask;
    for (mask = 0; mask < 32; ++mask) {
        const int64_t pos = mask & 1 ? GFOLD_MAX_POSITION : -GFOLD_MAX_POSITION;
        const int64_t vel = mask & 2 ? GFOLD_MAX_VELOCITY : -GFOLD_MAX_VELOCITY;
        const int64_t u = mask & 4 ? PRIMAL_LIMIT : -PRIMAL_LIMIT;
        const int64_t fuel = mask & 8 ? PRIMAL_LIMIT : -PRIMAL_LIMIT;
        const int64_t y = mask & 16 ? DUAL_LIMIT : -DUAL_LIMIT;
        Search b = {0};
        GFoldProblem p;
        Path f;
        int i, k;
        gfold_default_problem(&p);
        p.amin = p.amax = GFOLD_MAX_LIMIT;
        p.g0 = GFOLD_MAX_GRAVITY;
        p.p_gs = p.q_gs = p.q_tilt = GFOLD_MAX_RATIO;
        p.p_tilt = p.q_tilt - 1;
        f.burn = 0;
        for (i = 0; i < 3; ++i) {
            f.r[i] = p.r0[i] = pos;
            f.v[i] = p.v0[i] = vel;
        }
        for (k = 0; k < GFOLD_N; ++k) {
            const int64_t n = k + 1;
            Multipliers *m = &b.y.step[k];
            int64_t norm = 0;
            for (i = 0; i < 3; ++i) {
                b.x.u[k][i] = u;
                b.old.u[k][i] = -u;
            }
            b.x.s[k] = fuel;
            b.old.s[k] = -fuel;
            m->slope[0] = y;
            m->slope[2] = -DUAL_LIMIT;
            m->lower = m->upper = m->tilt = DUAL_LIMIT;
            (void)step_dual(&p,&b,&f,k);
            check(s, f.burn == 3 * n * fuel, "extrapolated burn");
            for (i = 0; i < 3; ++i) {
                const int64_t a = 3 * u - (i == 2 ? p.g0 : 0);
                const int64_t r = pos + 10 * n * vel + 25 * n * n * a;
                check(s, f.v[i] == vel + 5 * n * a, "velocity recurrence");
                check(s, f.r[i] == r &&
                         -INT64_C(31120000000000) <= r && r <= INT64_C(31120000000000),
                      "position recurrence");
                norm += m->thrust[i] * m->thrust[i];
            }
            check(s, m->thrust[3] <= 0 && norm <= m->thrust[3] * m->thrust[3],
                  "polar thrust");
            check(s, m->slope[2] <= 0 &&
                     m->slope[0] * m->slope[0] + m->slope[1] * m->slope[1] <=
                     m->slope[2] * m->slope[2], "polar slope");
            ++s->paths;
        }
    }
}

static void products(Counts *s)
{
    int sign;
    for (sign = -1; sign <= 1; sign += 2) {
        const int64_t f = sign * 9600 * GFOLD_S;
        int64_t v = DUAL_LIMIT;
        const int64_t y = sign * 600 * GFOLD_S;
        const int code = scalar_dual(&v, y);
        check(s, code == (sign < 0) && v == DUAL_LIMIT + y / 16,
              "dual clipping guard");
        check(s, ratio(f,GFOLD_MAX_LIMIT,GFOLD_Z) == sign * 80 * GFOLD_S,
              "largest fuel product");
        check(s, slope_scale(&(GFoldProblem){.p_gs=1000, .q_gs=1000},
                            sign * INT64_C(31120000000000), 2) ==
                 sign * INT64_C(607812500), "slope product");
    }
}

int main(void)
{
    Counts s = {UINT64_C(728514982319), 0, 0, 0, 0};
    residuals(&s);
    primal_cases(&s);
    dual_cases(&s);
    products(&s);
    printf("Dense comparisons %" PRIu32 ", extrapolated steps %" PRIu32 "\n",
           s.comparisons, s.paths);
    printf("Arithmetic checks %" PRIu32 ", failures %" PRIu32 "\n", s.checks, s.errors);
    return s.errors != 0;
}

