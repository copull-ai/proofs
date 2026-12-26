/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted validation of the integer moment maximum and the trajectory
 * generator. Compile with the affine gate as a separate unit.
 */
#include "gfold_moment.c"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

enum { max_total = 64, max_first = 992 };
typedef struct {
    uint32_t checks, errors, pairs, maxima, holes, accepted, rejected;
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

/* A direct subset recursion. Use one copy of i for each available unit
 * at that index. The entries are maxima of the uncentred second moment.
 */
static void fill(int table[max_total + 1][max_first + 1], const Box *b)
{
    int t, m, i, j, count = 0;
    for (t = 0; t <= max_total; ++t) {
        for (m = 0; m <= max_first; ++m) {
            table[t][m] = -1;
        }
    }
    table[0][0] = 0;
    for (i = 0; i < GFOLD_N; ++i) {
        for (j = 0; j < b->room[i]; ++j) {
            ++count;
            for (t = count; t > 0; --t) {
                for (m = i; m <= max_first; ++m) {
                    const int prior = table[t - 1][m - i];
                    if (prior >= 0 && prior + i * i > table[t][m]) {
                        table[t][m] = prior + i * i;
                    }
                }
            }
        }
    }
}

static void maximum_case(Tests *s, const Box *b, int value, int full)
{
    GFoldCertificate c;
    int64_t total = 0, moment = 0, square = 0;
    int i, valid = 1;
    const int found = allocate_vertical(b, &c);
    ++s->pairs;
    if (!found) {
        if (value >= 0) {
            ++s->holes;
        }
        check(s, !full || value < 0, "positive capacity completeness");
        return;
    }
    ++s->maxima;
    for (i = 0; i < GFOLD_N; ++i) {
        const int64_t x = c.u[i][2] - b->low[i];
        valid &= 0 <= x && x <= b->room[i];
        total += x;
        moment += i * x;
        square += i * i * x;
    }
    check(s, value >= 0 && valid && total == b->free_total && moment == b->free_first,
          "exact two moments");
    check(s, square == value, "exact integer maximum");
}

static void boxes(Tests *s)
{
    int table[max_total + 1][max_first + 1];
    Box b;
    int pattern, i, t, m;
    for (pattern = 0; pattern <= 3; ++pattern) {
        b.mass[0] = b.first[0] = 0;
        for (i = 0; i < GFOLD_N; ++i) {
            b.low[i] = 3 + i % 5;
            b.room[i] = pattern == 0 ? 1 : (pattern == 1 ? 2 :
                        (pattern == 2 ? 1 + i % 2 : i % 3));
            b.mass[i + 1] = b.mass[i] + b.room[i];
            b.first[i + 1] = b.first[i] + i * b.room[i];
        }
        fill(table, &b);
        for (t = 0; t <= b.mass[32]; ++t) {
            b.free_total = t;
            for (m = 0; m <= b.first[32]; ++m) {
                b.free_first = m;
                maximum_case(s, &b, table[t][m], pattern < 3);
            }
        }
    }
}

static int empty(const GFoldAffinePacket *x)
{
    int k, i;
    for (i = 0; i < 3; ++i) {
        if (x->base.d[i] || x->direction.left[i] || x->direction.right[i]) {
            return 0;
        }
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (x->base.sigma[k]) {
            return 0;
        }
        for (i = 0; i < 3; ++i) {
            if (x->base.u[k][i]) {
                return 0;
            }
        }
    }
    return 1;
}

static void cannot_recover(Tests *s, const GFoldProblem *p)
{
    GFoldAffinePacket x = {0};
    x.base.sigma[2] = INT64_MAX;
    x.direction.left[2] = INT64_MIN;
    check(s, gfold_moment_recover(p,&x) ==
          (p ? GFOLD_MOMENT_UNRESOLVED : GFOLD_MOMENT_NULL) && empty(&x),
          "no stale packet");
}

static void failures(Tests *s)
{
    GFoldProblem p;
    int i, j;
    gfold_default_problem(&p);
    cannot_recover(s, NULL);
    check(s, gfold_moment_recover(&p,NULL) == GFOLD_MOMENT_NULL, "null packet");
    for (i = 0; i < 15; ++i) {
        for (j = 0; j < 2; ++j) {
            GFoldProblem q = p;
            int64_t *field[15] = {q.r0, q.r0 + 1, q.r0 + 2, q.v0, q.v0 + 1,
                                 q.v0 + 2, &q.z0, &q.z_dry, &q.g0, &q.amin,
                                 &q.amax, &q.p_gs, &q.q_gs, &q.p_tilt, &q.q_tilt};
            *field[i] = j ? INT64_MAX : INT64_MIN;
            cannot_recover(s, &q);
        }
    }
    p.v0[0]++;
    cannot_recover(s, &p);
    gfold_default_problem(&p);
    p.r0[1] += 25;
    cannot_recover(s, &p);
    gfold_default_problem(&p);
    p.r0[2] += 50;
    cannot_recover(s, &p);
    gfold_default_problem(&p);
    p.z_dry = -200 * GFOLD_S;
    cannot_recover(s, &p);
    gfold_default_problem(&p);
    p.r0[1] = 465000 * GFOLD_S;
    cannot_recover(s, &p);
    gfold_default_problem(&p);
    p.v0[2] = 160 * p.g0 - 10;
    p.r0[2] = -160 * p.v0[2];
    cannot_recover(s, &p);
}

static void objective(Tests *s, const GFoldProblem *p, const GFoldAffinePacket *x,
                      int speed)
{
    const GFoldCertificate *c = &x->base;
    const GFoldAffineDirection *d = &x->direction;
    int64_t total = 0, direct = 0, endpoint = 0, gap;
    int k, i;
    for (i = 0; i < 3; ++i) {
        const int64_t u = (i == 2 ? 32 * p->g0 : 0) - p->v0[i] / 5;
        const int64_t m = (p->r0[i] + 160 * p->v0[i]) / 25;
        endpoint += ((31 * u - m) / 2) * d->left[i] + ((31 * u + m) / 2) * d->right[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        total += c->sigma[k];
        direct += (31 - k) * dot(d->left,c->u[k]) + k * dot(d->right,c->u[k]);
    }
    gap = 31 * GFOLD_S * total - endpoint;
    check(s, direct == endpoint && direct > 0 && gap >= 0 && gap <= (direct - 1) / 10000,
          "affine endpoint identity and gap");
    if (speed == 6000 || speed == -6000) {
        check(s, total == 374282938 && direct == INT64_C(11601612920560000) &&
                 gap == INT64_C(1158157440000), "six metre objective");
        check(s, gfold_flight_gate(p,c) == GFOLD_GAP, "constant direction at six");
    }
    if (speed == 6005 || speed == -6005) {
        check(s, total == 374283105 && direct == INT64_C(11601616204340000) &&
                 gap == INT64_C(1160050660000), "outer example objective");
        check(s, gfold_flight_gate(p,c) == GFOLD_GAP, "constant direction at outer example");
    }
}

static void sweep(Tests *s)
{
    GFoldProblem p;
    int i;
    gfold_default_problem(&p);
    for (i = -7000; i <= 7000; ++i) {
        GFoldAffinePacket x;
        const int expected = -6005 <= i && i <= 6005;
        uint32_t status;
        p.v0[1] = 4000 * i;
        status = gfold_moment_recover(&p, &x);
        if (status == GFOLD_MOMENT_FOUND) {
            ++s->accepted;
            check(s, expected, "recorded acceptance range");
            check(s, gfold_flight_gate_affine_continuous(&p, &x.base, &x.direction) == GFOLD_OK,
                  "whole-interval replay");
            objective(s,&p,&x,i);
        } else {
            ++s->rejected;
            check(s, !expected && status == GFOLD_MOMENT_UNRESOLVED && empty(&x),
                  "recorded undecided range");
        }
    }
}

int main(void)
{
    Tests s = {0, 0, 0, 0, 0, 0, 0};
    boxes(&s);
    failures(&s);
    sweep(&s);
    printf("Moment pairs %" PRIu32 ", maxima %" PRIu32 ", skipped attainable pairs %" PRIu32 "\n",
           s.pairs, s.maxima, s.holes);
    printf("Velocity grid accepted %" PRIu32 ", undecided %" PRIu32 "\n", s.accepted, s.rejected);
    printf("Moment search completed with %" PRIu32 " checks, %" PRIu32 " failures.\n",
           s.checks, s.errors);
    return s.errors != 0;
}

