/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Additional search over symmetric vertical profiles. Weighted horizontal
 * corrections meet both endpoint equations. Every candidate passes through
 * an external whole-interval checker before it can enter the output.
 */
#include "gfold_symmetric.h"

#if GFOLD_N != 32
#error The moment formulas require 32 intervals.
#endif

typedef struct {
    int64_t sum[3], moment[3], d[3];
#ifdef GFOLD_AFFINE_API
    GFoldAffineDirection pair;
#endif
} Target;

static int inside(int64_t x, int64_t bound)
{
    return -bound <= x && x <= bound;
}

/* Every argument has magnitude at most 1200 S. */
static int64_t norm_up(const int64_t row[3])
{
    const uint64_t n = (uint64_t)(row[0] * row[0] + row[1] * row[1] + row[2] * row[2]);
    uint64_t x = 0;
    int j;
    for (j = 31; j >= 0; --j) {
        const uint64_t y = x | (UINT64_C(1) << j);
        if (y * y <= n) {
            x = y;
        }
    }
    return (int64_t)(x + (x * x < n));
}

static int64_t nearest(int64_t x, int64_t d)
{
    return (x + (x < 0 ? -(d / 2) : d / 2)) / d;
}

static void direction(const int64_t row[3], int64_t d[3])
{
    const int64_t n = norm_up(row);
    int i;
    for (i = 0; i < 3; ++i) {
        d[i] = n ? GFOLD_S * row[i] / n : 0;
    }
}

static int target(const GFoldProblem *p, Target *a)
{
    int i;
    if (p->g0 <= 0 || p->g0 > GFOLD_MAX_GRAVITY ||
        p->amax <= 0 || p->amax > GFOLD_MAX_LIMIT) {
        return 0;
    }
    for (i = 0; i < 3; ++i) {
        int64_t x, y;
        if (!inside(p->r0[i], GFOLD_MAX_POSITION) ||
            !inside(p->v0[i], GFOLD_MAX_VELOCITY)) {
            return 0;
        }
        x = (i == 2 ? 160 * p->g0 : 0) - p->v0[i];
        y = p->r0[i] + 160 * p->v0[i];
        if (x % 5 || y % 25) {
            return 0;
        }
        a->sum[i] = x / 5;
        a->moment[i] = y / 25;
        if ((a->sum[i] + a->moment[i]) % 2 ||
            !inside(a->sum[i], GFOLD_MAX_BURN) ||
            !inside(a->moment[i], 31 * GFOLD_MAX_BURN)) {
            return 0;
        }
    }
    if (a->sum[2] <= 0 || a->moment[2]) {
        return 0;
    }
    direction(a->sum, a->d);
#ifdef GFOLD_AFFINE_API
    {
        int64_t left[3], right[3];
        for (i = 0; i < 3; ++i) {
            const int64_t slope = nearest(a->moment[i], 31);
            left[i] = a->sum[i] - slope;
            right[i] = a->sum[i] + slope;
        }
        direction(left, a->pair.left);
        direction(right, a->pair.right);
    }
#endif
    return 1;
}

/* Bound |m| <= 18600 S, |w| <= 775 S and 1 <= v <= 961*600 S.
 * The unsigned numerator after rounding is below 1.45 times 10^19.
 * A row contributes at least |w| to v, so the quotient fits int64_t.
 */
static int64_t correction(int64_t m, int64_t w, int64_t v)
{
    const uint64_t x = (uint64_t)(m < 0 ? -m : m);
    const uint64_t y = (uint64_t)(w < 0 ? -w : w);
    const int64_t t = (int64_t)((x * y + (uint64_t)v / 2u) / (uint64_t)v);
    return (m < 0) != (w < 0) ? -t : t;
}

/* Two nearest divisions leave at most one unit per row before
 * correction. The residual index moment is (b + 31*a)/2.
 */
static int horizontal(const Target *goal, int i, int64_t v, GFoldCertificate *c)
{
    int64_t a = goal->sum[i], b = goal->moment[i];
    int64_t index, q, rem;
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t w = 2 * k - 31;
        const int64_t z = c->u[k][2];
        const int64_t x = nearest(goal->sum[i] * z, goal->sum[2]) +
                          correction(goal->moment[i], z * w, v);
        c->u[k][i] = x;
        a -= x;
        b -= w * x;
    }
    if (!inside(a, 32) || !inside(b, 512) || (b + 31 * a) % 2) {
        return 0;
    }
    index = (b + 31 * a) / 2;
    q = index / 31;
    rem = index % 31;
    c->u[31][i] += q;
    c->u[0][i] += a - q;
    if (rem) {
        const int sign = rem < 0 ? -1 : 1;
        c->u[rem * sign][i] += sign;
        c->u[0][i] -= sign;
    }
    return 1;
}

static int64_t profile(const Target *goal, int width, int64_t height,
                       GFoldCertificate *c)
{
    const int count = 16 - width;
    const int64_t remaining = goal->sum[2] / 2 - width * height;
    int64_t v = 0, cost = 0;
    int i, k;
    if (remaining < count || remaining > count * height) {
        return 0;
    }
    for (k = 0; k < 16; ++k) {
        const int64_t w = 2 * k - 31;
        const int64_t z = k < width ? height :
            remaining / count + (k - width < remaining % count);
        c->u[k][2] = z;
        c->u[31 - k][2] = z;
        v += 2 * z * w * w;
    }
    if (!horizontal(goal, 0, v, c) || !horizontal(goal, 1, v, c)) {
        return 0;
    }
    for (i = 0; i < 3; ++i) {
        c->d[i] = goal->d[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (!inside(c->u[k][0], GFOLD_MAX_CONTROL) ||
            !inside(c->u[k][1], GFOLD_MAX_CONTROL)) {
            return 0;
        }
        c->sigma[k] = norm_up(c->u[k]);
        cost += c->sigma[k];
    }
    return cost;
}

static void write_packet(GFoldCertificate *out, const GFoldCertificate *in)
{
    int i, k;
    for (i = 0; i < 3; ++i) {
        out->d[i] = in ? in->d[i] : 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        out->sigma[k] = in ? in->sigma[k] : 0;
        for (i = 0; i < 3; ++i) {
            out->u[k][i] = in ? in->u[k][i] : 0;
        }
    }
}

static int acceptable(const GFoldProblem *p, const GFoldCertificate *candidate,
                      const Target *goal, int affine)
{
#ifdef GFOLD_AFFINE_API
    if (affine) {
        return gfold_flight_gate_affine_continuous(p, candidate, &goal->pair) == GFOLD_OK;
    }
#else
    (void)goal;
    (void)affine;
#endif
    return gfold_flight_gate_continuous(p, candidate) == GFOLD_OK;
}

static uint32_t search(const GFoldProblem *p, GFoldCertificate *out, Target *a, int affine)
{
    GFoldCertificate trial;
    int64_t best = GFOLD_MAX_BURN + 1;
    int width, j;
    if (out) {
        write_packet(out, 0);
    }
    if (!p || !out) {
        return GFOLD_SYMMETRIC_NULL;
    }
    if (!target(p, a)) {
        return GFOLD_SYMMETRIC_UNRESOLVED;
    }
    for (width = 1; width < 16; ++width) {
        for (j = 0; j < 64; ++j) {
            const int64_t height = p->amax - p->amax * j / 256;
            const int64_t cost = profile(a, width, height, &trial);
            if (cost && cost < best && acceptable(p, &trial, a, affine)) {
                best = cost;
                write_packet(out, &trial);
            }
        }
    }
    return best <= GFOLD_MAX_BURN ? GFOLD_SYMMETRIC_FOUND : GFOLD_SYMMETRIC_UNRESOLVED;
}

uint32_t gfold_symmetric_recover(const GFoldProblem *problem, GFoldCertificate *packet)
{
    Target a;
    return search(problem, packet, &a, 0);
}

#ifdef GFOLD_AFFINE_API
uint32_t gfold_symmetric_recover_affine(const GFoldProblem *problem,
                                        GFoldCertificate *packet,
                                        GFoldAffineDirection *direction_out)
{
    Target a;
    uint32_t status;
    int i;
    if (!direction_out) {
        if (packet) {
            write_packet(packet, 0);
        }
        return GFOLD_SYMMETRIC_NULL;
    }
    status = search(problem, packet, &a, 1);
    for (i = 0; i < 3; ++i) {
        direction_out->left[i] = status == GFOLD_SYMMETRIC_FOUND ? a.pair.left[i] : 0;
        direction_out->right[i] = status == GFOLD_SYMMETRIC_FOUND ? a.pair.right[i] : 0;
    }
    return status;
}
#endif

