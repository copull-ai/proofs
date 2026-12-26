/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Search for high second moments with individual integer bounds.
 * The independent affine whole-interval checker is the acceptance test.
 */
#include "gfold_moment.h"

#if GFOLD_N != 32
#error The moment formulas require 32 intervals.
#endif

typedef struct {
    int64_t sum[3], moment[3];
} Target;

typedef struct {
    int64_t low[32], room[32], mass[33], first[33], free_total, free_first;
} Box;

static int inside(int64_t x, int64_t bound)
{
    return -bound <= x && x <= bound;
}

/* Signed inputs to this routine lie between zero and 4.32 times 10^18. */
static int64_t root(int64_t n, int up)
{
    uint64_t x = 0;
    int j;
    for (j = 31; j >= 0; --j) {
        const uint64_t y = x | (UINT64_C(1) << j);
        if (y * y <= (uint64_t)n) {
            x = y;
        }
    }
    return (int64_t)(x + (up && x * x < (uint64_t)n));
}

static int64_t dot(const int64_t x[3], const int64_t y[3])
{
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2];
}

static int64_t nearest(int64_t x, int64_t d)
{
    return (x + (x < 0 ? -(d / 2) : d / 2)) / d;
}

static int64_t least(int64_t x, int64_t y)
{
    return x < y ? x : y;
}

static int64_t most(int64_t x, int64_t y)
{
    return x > y ? x : y;
}

static void direction(const int64_t row[3], int64_t d[3])
{
    const int64_t n = most(1, root(dot(row,row), 1));
    int i;
    for (i = 0; i < 3; ++i) {
        d[i] = GFOLD_S * row[i] / n;
    }
}

/* The axial coordinate near a supporting point of the sphere is
 * rounded in both directions. Each trial uses the largest remaining
 * lateral coordinate with the desired sign. */
static void support(const Target *a, int sign, int64_t d[3])
{
    int64_t v[3], g[3], guess[3], best;
    int i, j;
    for (i = 0; i < 3; ++i) {
        g[i] = 31 * a->sum[i] + sign * a->moment[i];
        v[i] = nearest(g[i], 31);
    }
    direction(v,guess);
    for (i = 0; i < 3; ++i) {
        d[i] = guess[i];
    }
    best = dot(g,d);
    for (i = -12; i <= 12; ++i) {
        const int64_t x = guess[0] + i;
        const int64_t r = GFOLD_S * GFOLD_S - x * x;
        const int64_t h = root(most(0, r - guess[1] * guess[1]), 0);
        for (j = -1; j <= 1; ++j) {
            const int64_t z = h + j;
            if (z >= 0 && z * z <= r) {
                const int64_t t = root(r - z * z, 0);
                const int64_t y = g[1] < 0 ? -t : (g[1] ? t : 0);
                const int64_t value = x * g[0] + y * g[1] + z * g[2];
                if (value > best) {
                    best = value;
                    d[0] = x;
                    d[1] = y;
                    d[2] = z;
                }
            }
        }
    }
}

static int target(const GFoldProblem *p, Target *a)
{
    int i;
    if (p->g0 <= 0 || p->g0 > GFOLD_MAX_GRAVITY ||
        p->amin <= 0 || p->amin > p->amax || p->amax > GFOLD_MAX_LIMIT) {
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
    return a->sum[2] > 0 && !a->moment[2] && inside(a->sum[0], a->sum[2]) &&
           inside(a->sum[1], a->sum[2]);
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


#define SCALE INT64_C(10000000)
#define RESERVE INT64_C(16)

static int64_t lower_factor(int64_t f)
{
    if (f <= 150 * GFOLD_S) {
        return 93;
    }
    return f <= 300 * GFOLD_S ? 88 : (f <= 450 * GFOLD_S ? 82 : 77);
}

static int64_t upper_factor(int64_t f)
{
    if (f <= 150 * GFOLD_S) {
        return 100;
    }
    return f <= 300 * GFOLD_S ? 94 : (f <= 450 * GFOLD_S ? 89 : 83);
}

static int64_t ceil_ratio(int64_t x, int64_t y)
{
    return x / y + (x % y != 0);
}

/* Use the previous profile to estimate each interval's fuel and norm
 * factor. These estimates guide the search. All actual limits are
 * checked again on the final integer packet.
 */
static int limits(const GFoldProblem *p, const Target *a, int64_t v,
                  const GFoldCertificate *c, Box *box)
{
    int64_t f = 0;
    int i, k;
    if (!inside(31 * a->moment[0], v) || !inside(31 * a->moment[1], v)) {
        return 0;
    }
    box->free_total = a->sum[2];
    box->free_first = 31 * a->sum[2] / 2;
    box->mass[0] = box->first[0] = 0;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t low = most(ceil_ratio(p->amin * (GFOLD_Z + f), GFOLD_Z),
                                 ceil_ratio(100 * p->amin, lower_factor(f + c->sigma[k])));
        const int64_t high = least(GFOLD_MAX_CONTROL,
            least(p->amax * (GFOLD_Z + f) / GFOLD_Z,
                  100 * p->amax / upper_factor(most(0, f - k))));
        int64_t w[3], factor, bottom, top;
        w[2] = SCALE;
        for (i = 0; i < 2; ++i) {
            w[i] = nearest(SCALE * a->sum[i], a->sum[2]) +
                   nearest(SCALE * a->moment[i] * (2 * k - 31), v);
        }
        factor = root(dot(w,w), 1);
        bottom = ceil_ratio(SCALE * low, factor) + RESERVE;
        top = SCALE * high / factor - RESERVE;
        if (top < bottom) {
            return 0;
        }
        box->low[k] = bottom;
        box->room[k] = top - bottom;
        box->free_total -= bottom;
        box->free_first -= k * bottom;
        box->mass[k + 1] = box->mass[k] + box->room[k];
        box->first[k + 1] = box->first[k] + k * box->room[k];
        f += c->sigma[k];
    }
    return 1;
}

/* Place excess at both ends, solve for two pivot coefficients and
 * assign the remaining index residue at one interior position.
 */
static int pivots(const Box *b, int i, int j, GFoldCertificate *c)
{
    const int64_t d = j - i;
    const int64_t t = b->free_total - b->mass[i] - b->mass[32] + b->mass[j + 1];
    const int64_t m = b->free_first - b->first[i] - b->first[32] + b->first[j + 1];
    const int64_t v = m - i * t;
    int64_t r, q;
    int k;
    if (t < 0 || v < 0 || v > d * t ||
        v > d * b->room[j] || d * t - v > d * b->room[i]) {
        return 0;
    }
    r = v % d;
    q = v / d;
    if (r && !b->room[i + r]) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        c->u[k][2] = b->low[k] + (k < i || k > j ? b->room[k] : 0);
    }
    c->u[i][2] += t - q - (r != 0);
    c->u[j][2] += q;
    if (r) {
        ++c->u[i + r][2];
    }
    return 1;
}

static int allocate_vertical(const Box *b, GFoldCertificate *c)
{
    int i, j;
    for (i = 0; i < 31; ++i) {
        for (j = 31; j > i; --j) {
            if (pivots(b, i, j, c)) {
                return 1;
            }
        }
    }
    return 0;
}

static int complete(const Target *a, GFoldCertificate *c, int64_t *v)
{
    int k;
    *v = 0;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t w = 2 * k - 31;
        *v += w * w * c->u[k][2];
    }
    if (!horizontal(a, 0, *v, c) || !horizontal(a, 1, *v, c)) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (!inside(c->u[k][0], GFOLD_MAX_CONTROL) ||
            !inside(c->u[k][1], GFOLD_MAX_CONTROL)) {
            return 0;
        }
        c->sigma[k] = root(dot(c->u[k],c->u[k]), 1);
        if (c->sigma[k] > GFOLD_MAX_CONTROL) {
            return 0;
        }
    }
    return 1;
}

static void clear(GFoldAffinePacket *x)
{
    int i, k;
    for (i = 0; i < 3; ++i) {
        x->direction.left[i] = x->direction.right[i] = x->base.d[i] = 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        x->base.sigma[k] = 0;
        for (i = 0; i < 3; ++i) {
            x->base.u[k][i] = 0;
        }
    }
}

/* Spend less slack by reducing |u_x| except at the two outermost
 * vertically unsaturated rows. Leave these two rows for the correction
 * of both horizontal moments. Re-evaluate the independent interval gate
 * and restore the old iterate exactly on rejection.
 */
static int tighten(const GFoldProblem *p, const Box *box, GFoldAffinePacket *packet)
{
    GFoldCertificate *c = &packet->base;
    int64_t x[GFOLD_N], sum = 0, first = 0, q, m;
    int lo = 0, hi = GFOLD_N - 1, rem, k;
    while (lo < hi && c->u[lo][2] == box->low[lo] + box->room[lo]) {
        ++lo;
    }
    while (lo < hi && c->u[hi][2] == box->low[hi] + box->room[hi]) {
        --hi;
    }
    if (lo == hi) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t *row = c->u[k];
        const int64_t r = c->sigma[k] - 1;
        const int64_t d = r * r - row[1] * row[1] - row[2] * row[2];
        x[k] = row[0];
        if (d >= 0 && k != lo && k != hi) {
            const int64_t y = (row[0] < 0 ? -1 : 1) * root(d,0);
            sum += row[0] - y;
            first += k * (row[0] - y);
            x[k] = y;
        }
    }

    /* Each difference has magnitude at most 25 S. Hence |sum| <= 800 S
     * and |first - lo*sum| <= (496 + 31*32)*25 S. Check all repaired
     * coordinates before squaring. A nonzero remainder satisfies
     * 0 < |rem| < hi - lo, including for negative m.
     */
    m = first - lo * sum;
    q = m / (hi - lo);
    rem = (int)(m % (hi - lo));
    x[hi] += q;
    x[lo] += sum - q;
    if (rem) {
        const int sign = rem < 0 ? -1 : 1;
        x[lo] -= sign;
        x[lo + sign * rem] += sign;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (!inside(x[k],GFOLD_MAX_CONTROL)) {
            return 0;
        }
    }
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t old = c->u[k][0];
        c->u[k][0] = x[k];
        x[k] = old;
        c->sigma[k] = root(dot(c->u[k],c->u[k]), 1);
    }
    if (gfold_flight_gate_affine_continuous(p,c,&packet->direction) == GFOLD_OK) {
        return 1;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        c->u[k][0] = x[k];
        c->sigma[k] = root(dot(c->u[k],c->u[k]), 1);
    }
    return 0;
}

static uint32_t search(const GFoldProblem *problem, GFoldAffinePacket *packet, int repair)
{
    Target a;
    Box b;
    GFoldCertificate *c;
    int64_t v;
    int k, step;
    if (!packet) {
        return GFOLD_MOMENT_NULL;
    }
    clear(packet);
    if (!problem) {
        return GFOLD_MOMENT_NULL;
    }
    if (!target(problem, &a)) {
        return GFOLD_MOMENT_UNRESOLVED;
    }
    c = &packet->base;
    direction(a.sum, c->d);
    support(&a, -1, packet->direction.left);
    support(&a, 1, packet->direction.right);
    v = 341 * a.sum[2];
    for (k = 0; k < GFOLD_N; ++k) {
        c->sigma[k] = a.sum[2] / GFOLD_N;
    }
    for (step = 0; step < 8; ++step) {
        if (!limits(problem, &a, v, c, &b) || !allocate_vertical(&b,c) ||
            !complete(&a, c, &v)) {
            break;
        }
        {
            const uint32_t status = gfold_flight_gate_affine_continuous(
                problem,c,&packet->direction);
            if (status == GFOLD_OK ||
                (repair && status == GFOLD_GAP && tighten(problem,&b,packet))) {
                return GFOLD_MOMENT_FOUND;
            }
        }
    }
    clear(packet);
    return GFOLD_MOMENT_UNRESOLVED;
}

uint32_t gfold_moment_recover(const GFoldProblem *problem, GFoldAffinePacket *packet)
{
    return search(problem,packet,0);
}

uint32_t gfold_edge_recover(const GFoldProblem *problem, GFoldAffinePacket *packet)
{
    return search(problem,packet,1);
}
