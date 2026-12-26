/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted arithmetic, recovery, voting and separation checks. */
#include "gfold_symmetric.h"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    uint32_t checks, errors, accepted, ballots;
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

static int64_t dot(const int64_t a[3], const int64_t b[3])
{
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

static int empty(const GFoldCertificate *c)
{
    int i, k;
    for (i = 0; i < 3; ++i) {
        if (c->d[i]) {
            return 0;
        }
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (c->sigma[k]) {
            return 0;
        }
        for (i = 0; i < 3; ++i) {
            if (c->u[k][i]) {
                return 0;
            }
        }
    }
    return 1;
}

static int cleared(const GFoldAffineDirection *d)
{
    int i;
    for (i = 0; i < 3; ++i) {
        if (d->left[i] || d->right[i]) {
            return 0;
        }
    }
    return 1;
}

static void rejected(Tests *s, const GFoldProblem *p)
{
    GFoldCertificate c = {0};
    GFoldAffineDirection d = {0};
    const uint32_t expected = p ? GFOLD_SYMMETRIC_UNRESOLVED : GFOLD_SYMMETRIC_NULL;
    c.sigma[2] = INT64_MAX;
    check(s, gfold_symmetric_recover(p, &c) == expected &&
             empty(&c), "constant recovery clears the output");
    d.left[1] = INT64_MIN;
    d.right[0] = INT64_MAX;
    c.u[31][2] = -1;
    check(s, gfold_symmetric_recover_affine(p, &c, &d) == expected && empty(&c),
          "affine recovery clears the output");
    check(s, cleared(&d), "cleared endpoints");
}

static void errors(Tests *s)
{
    GFoldCertificate c = {0};
    GFoldAffineDirection d = {0};
    GFoldProblem p;
    int i, j;
    rejected(s, NULL);
    gfold_default_problem(&p);
    check(s, gfold_symmetric_recover(&p, NULL) == GFOLD_SYMMETRIC_NULL,
          "null packet");
    check(s, gfold_symmetric_recover_affine(&p, NULL, &d) == GFOLD_SYMMETRIC_NULL &&
             cleared(&d), "null affine packet");
    c.sigma[0] = 123;
    check(s, gfold_symmetric_recover_affine(&p, &c, NULL) == GFOLD_SYMMETRIC_NULL &&
             empty(&c), "null direction");
    for (i = 0; i < 15; ++i) {
        for (j = 0; j < 2; ++j) {
            GFoldProblem q = p;
            int64_t *field[15] = {q.r0, q.r0 + 1, q.r0 + 2, q.v0, q.v0 + 1,
                                 q.v0 + 2, &q.z0, &q.z_dry, &q.g0, &q.amin,
                                 &q.amax, &q.p_gs, &q.q_gs, &q.p_tilt, &q.q_tilt};
            *field[i] = j ? INT64_MAX : INT64_MIN;
            rejected(s, &q);
        }
    }
    p.r0[2] += 50;
    rejected(s, &p);
    gfold_default_problem(&p);
    p.v0[2] = 160 * p.g0 + 10;
    p.r0[2] = -160 * p.v0[2];
    rejected(s, &p);
    gfold_default_problem(&p);
    p.v0[0]++;
    rejected(s, &p);
    gfold_default_problem(&p);
    p.r0[1] += 25;
    rejected(s, &p);
    gfold_default_problem(&p);
    p.z_dry = -200 * GFOLD_S;
    rejected(s, &p);
    gfold_default_problem(&p);
    p.v0[1] = -3000 * GFOLD_S;
    p.r0[1] = 945000 * GFOLD_S;
    rejected(s, &p);
    p.v0[1] = -p.v0[1];
    p.r0[1] = -p.r0[1];
    rejected(s, &p);
}

/* Exact numerical premises of the constant-direction exclusion.
 * See the derivation in SymmetricSearch.md. Divide the final squared
 * comparison by 10^6 before multiplying the two sides.
 */
static void constant_limit(Tests *s, const GFoldProblem *p,
                           const int64_t u[3], const int64_t m[3])
{
    const int64_t v = p->v0[1] / 800000;
    const int64_t q[3] = {0, v < 0 ? -2337 : 2337, v < 0 ? -v : v};
    const int64_t h = q[2] == 25 ? INT64_C(374240800) : INT64_C(374248200);
    const int64_t w0 = INT64_C(4000000);
    int64_t scaled[3];
    const int64_t envelope = INT64_C(374500000);
    const int64_t top = INT64_C(375000000);
    const int64_t cap = INT64_C(202000000000);
    const int64_t projection = dot(q, m);
    const int64_t reduced = projection / 1000;
    int64_t charge = 0;
    int k;
    for (k = 0; k < 3; ++k) {
        scaled[k] = u[k] / 10000;
        check(s, 10000 * scaled[k] == u[k], "impulse scale");
    }
    check(s, dot(q, u) == 0, "orthogonal vector");
    check(s, INT64_C(10001) * 10001 * dot(scaled, scaled) < h * h && h < top,
          "sharper total limit");
    check(s, h * h - dot(u,u) < 75000 * h, "limiting residual");
    check(s, 2 * w0 * projection > w0 * w0 * 75000 + dot(q,q) * cap,
          "fixed multiplier contradiction");
    check(s, dot(u, u) < envelope * envelope, "impulse upper bound");
    check(s, 10001 * envelope < 10000 * top, "total upper bound");
    check(s, INT64_C(20001) * 5000 < INT64_C(10001) * 10001,
          "relative gap implication");
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t w = 2 * k - 31;
        charge += 961 - w * w;
    }
    check(s, charge == 19840 && 961 * top - charge * p->amin < cap,
          "second moment upper bound");
    check(s, projection % 1000 == 0 && cap % GFOLD_S == 0 && top % 5000 == 0,
          "exact scale reduction");
    check(s, reduced * reduced > dot(q,q) * (cap / GFOLD_S) * (top / 5000),
          "constant direction excluded");
}

static int64_t *word(GFoldAffinePacket *x, int k)
{
    if (k < 96) {
        return &x->base.u[k / 3][k % 3];
    }
    if (k < 128) {
        return &x->base.sigma[k - 96];
    }
    if (k < 131) {
        return &x->base.d[k - 128];
    }
    if (k < 134) {
        return &x->direction.left[k - 131];
    }
    return &x->direction.right[k - 134];
}

static void vote(Tests *s, const GFoldProblem *p, const GFoldAffinePacket *x)
{
    GFoldAffinePacket y = *x, z = *x;
    uint32_t lane;
    int i;
    for (i = 0; i < 137; ++i) {
        int64_t *a = word(&y, i);
        int64_t *b = word(&z, i);
        const int64_t value = *a;
        *a = value + 1;
        check(s, gfold_flight_vote_affine_continuous(p, &y, &z, x, &lane) == GFOLD_OK &&
                 lane == 1, "one changed word");
        *b = value - 1;
        check(s, gfold_flight_vote_affine_continuous(p, &y, &z, x, &lane) ==
                 GFOLD_NO_MAJORITY && lane == GFOLD_NO_LANE, "three different words");
        *a = *b = INT64_MIN;
        check(s, gfold_flight_vote_affine_continuous(p, &y, &z, x, &lane) != GFOLD_OK &&
                 lane == GFOLD_NO_LANE, "invalid majority");
        *a = *b = value;
        s->ballots += 3;
    }
}

static void verify(Tests *s, const GFoldProblem *p, const GFoldAffinePacket *x,
                   int64_t expected_sum, int64_t expected_dual, int64_t expected_affine)
{
    const GFoldCertificate *c = &x->base;
    const GFoldAffineDirection *d = &x->direction;
    int64_t u[3], m[3], left[3], right[3], affine, total = 0, direct = 0;
    int i, k;
    for (i = 0; i < 3; ++i) {
        int64_t actual = 0, moment = 0;
        u[i] = (i == 2 ? 32 * p->g0 : 0) - p->v0[i] / 5;
        m[i] = (p->r0[i] + 160 * p->v0[i]) / 25;
        left[i] = (31 * u[i] - m[i]) / 2;
        right[i] = (31 * u[i] + m[i]) / 2;
        for (k = 0; k < GFOLD_N; ++k) {
            actual += c->u[k][i];
            moment += (2 * k - 31) * c->u[k][i];
        }
        check(s, u[i] == actual && m[i] == moment, "endpoint equations");
    }
    for (k = 0; k < GFOLD_N; ++k) {
        total += c->sigma[k];
        direct += (31 - k) * dot(d->left,c->u[k]) + k * dot(d->right,c->u[k]);
        check(s, c->u[k][2] == c->u[31-k][2], "vertical reflection");
    }
    affine = dot(d->left, left) + dot(d->right, right);
    check(s, dot(d->left,d->left) <= GFOLD_S * GFOLD_S &&
             dot(d->right,d->right) <= GFOLD_S * GFOLD_S, "endpoint norms");
    check(s, affine == direct && affine > 0, "dual value by two formulas");
    check(s, affine <= 31 * GFOLD_S * total &&
             31 * GFOLD_S * total - affine <= (affine - 1) / 10000,
          "affine gap");
    check(s, expected_sum == total && expected_dual == dot(c->d,u) &&
             expected_affine == affine, "exact objective replay");
    if (p->v0[1] >= 20 * GFOLD_S || p->v0[1] <= -20 * GFOLD_S) {
        constant_limit(s, p, u, m);
    }
}

static void record(Tests *s, int tenths, int64_t cost, int64_t d, int64_t a)
{
    const int constant = tenths == 40 || tenths == -40;
    GFoldProblem p;
    GFoldCertificate original;
    GFoldAffinePacket x;
    GFoldAffineDirection y;
    uint32_t status;
    int i;
    gfold_default_problem(&p);
    p.v0[1] = 4 * (GFOLD_S / 10) * tenths;
    status = gfold_symmetric_recover(&p, &original);
    if (constant) {
        check(s, status == GFOLD_SYMMETRIC_FOUND &&
                 gfold_flight_gate_continuous(&p, &original) == GFOLD_OK,
              "constant certificate found");
    } else {
        check(s, status == GFOLD_SYMMETRIC_UNRESOLVED && empty(&original),
              "constant certificate absent");
    }
    if (gfold_symmetric_recover_affine(&p, &x.base, &x.direction) ||
        gfold_flight_gate_affine_continuous(&p, &x.base, &x.direction)) {
        check(s, 0, "affine certificate");
        return;
    }
    ++s->accepted;
    check(s, gfold_flight_gate_continuous(&p, &x.base) ==
             (constant ? GFOLD_OK : GFOLD_GAP), "constant gap status");
    verify(s, &p, &x, cost, d, a);
    for (i = 0; i < 3; ++i) {
        y.left[i] = y.right[i] = x.base.d[i];
    }
    check(s, gfold_flight_gate_affine_continuous(&p, &x.base, &y) ==
             (constant ? GFOLD_OK : GFOLD_GAP), "equal endpoint reduction");
    y = x.direction;
    y.left[1] = GFOLD_S;
    check(s, gfold_flight_gate_affine(&p, &x.base, &y) == GFOLD_DUAL_BALL,
          "invalid endpoint norm");
    vote(s, &p, &x);
}

static void varied(Tests *s)
{
    int i, j;
    for (i = -3; i <= 3; ++i) {
        for (j = -2; j <= 2; ++j) {
            GFoldProblem p;
            GFoldAffinePacket x;
            gfold_default_problem(&p);
            p.v0[0] += 4 * i * GFOLD_S;
            p.r0[0] = -160 * p.v0[0];
            p.v0[1] = (j < 0 ? -1 : 1) * (18 + j) * GFOLD_S;
            p.r0[1] = -j * 32 * GFOLD_S;
            p.v0[2] += j * GFOLD_S;
            p.r0[2] = -160 * p.v0[2];
            if (gfold_symmetric_recover_affine(&p, &x.base, &x.direction)) {
                check(s, 0, "varied input");
                continue;
            }
            ++s->accepted;
            check(s, gfold_flight_gate_affine_continuous(&p, &x.base,
                  &x.direction) == GFOLD_OK, "varied input replay");
        }
    }
}

int main(void)
{
    Tests s = {0, 0, 0, 0};
    int sign;
    for (sign = -1; sign <= 1; sign += 2) {
        record(&s, 40 * sign, 374227512, INT64_C(374195566160000),
               INT64_C(11600507817320000));
        record(&s, 50 * sign, 374253102, INT64_C(374203092640000),
               INT64_C(11601005562880000));
        record(&s, 58 * sign, 374277663, INT64_C(374210389600000),
               INT64_C(11601475368280000));
    }
    errors(&s);
    varied(&s);
    printf("Accepted %" PRIu32 " affine cases, %" PRIu32 " ballots.\n",
           s.accepted, s.ballots);
    printf("Symmetric search completed with %" PRIu32 " checks, %" PRIu32
           " failures.\n", s.checks, s.errors);
    return s.errors != 0;
}

