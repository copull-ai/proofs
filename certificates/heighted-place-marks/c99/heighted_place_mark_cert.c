/*
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * "Copull"   https://github.com/copull-ai/proofs
 * Academic noncommercial evaluation. No patent license is granted.
 *
 * Independent finite checks for HeightedPlaceMarkThresholdCore.
 * cc -std=c99 -O2 -pedantic-errors -Wall -Wextra -Werror \
 *    heighted_place_mark_cert.c -o mark-cert
 *
 * No arguments runs the tests. --test N D R H [Q] prints 1 precisely
 * when the candidate passes the numerical checks with 2H + Q < 3DR.
 * Q defaults to zero. A zero answer includes out-of-range data.
 * Define CHECK_LEAN to additionally compare the exported Lean scalar.
 */
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t Word;
typedef unsigned long Mask;

enum { SPACE_LIMIT = 67, MARKS = 3, EDGE_COUNT = 18 };

typedef struct {
    int dim, size;
    Mask set[SPACE_LIMIT];
    int rank[SPACE_LIMIT];
    unsigned char meet[SPACE_LIMIT][SPACE_LIMIT];
    unsigned char join[SPACE_LIMIT][SPACE_LIMIT];
} Grid;

typedef struct {
    int mark[MARKS];
    int degree[MARKS];
} Sites;

typedef struct {
    Word cases, scores;
} Trials;

typedef struct {
    Trials one, two, three;
    Word triples, repeated;
} Census;

static void failure(int line, const char *test)
{
    fprintf(stderr, "Check failed at line %d (%s)\n", line, test);
    exit(EXIT_FAILURE);
}

#define CHECK(e) ((e) ? (void)0 : failure(__LINE__, #e))

static int larger(int x, int y)
{
    return x < y ? y : x;
}

/* Subspaces are sets of vectors, bit zero denoting the zero vector.
 * The largest shift below is 16. The sum of subspaces is computed by
 * forming all pairwise vector sums, independent of the dimension law. */
static Mask sums(Mask a, Mask b, int vectors)
{
    Mask out = 0;
    int x, y;
    for (x = 0; x < vectors; ++x) {
        if ((a & (1UL << x)) == 0) continue;
        for (y = 0; y < vectors; ++y) {
            if ((b & (1UL << y)) != 0) out |= 1UL << (x ^ y);
        }
    }
    return out;
}

static int dimension(Mask a)
{
    unsigned count = 0;
    int rank = 0;
    for (; a != 0; a >>= 1) count += (unsigned)(a & 1UL);
    while ((1U << rank) < count) ++rank;
    CHECK((1U << rank) == count);
    return rank;
}

static unsigned char locate(const Grid *g, Mask a)
{
    int i;
    for (i = 0; i < g->size; ++i) {
        if (g->set[i] == a) return (unsigned char)i;
    }
    failure(__LINE__, "lattice operation escaped the subspace list");
    return 0;
}

static void build_grid(Grid *g, int dim)
{
    static const int expected[5] = {0, 2, 5, 16, 67};
    Mask a;
    int vectors, i, j;
    CHECK(1 <= dim && dim <= 4);
    vectors = 1 << dim;
    g->dim = dim;
    g->size = 0;
    for (a = 1; a < (1UL << vectors); a += 2) {
        if (sums(a, a, vectors) != a) continue;
        CHECK(g->size < SPACE_LIMIT);
        g->set[g->size] = a;
        g->rank[g->size] = dimension(a);
        ++g->size;
    }
    CHECK(g->size == expected[dim]);
    CHECK(g->rank[0] == 0 && g->rank[g->size - 1] == dim);
    for (i = 0; i < g->size; ++i) {
        for (j = 0; j < g->size; ++j) {
            g->meet[i][j] = locate(g, g->set[i] & g->set[j]);
            g->join[i][j] = locate(g, sums(g->set[i], g->set[j], vectors));
            CHECK(g->rank[g->meet[i][j]] + g->rank[g->join[i][j]]
                  == g->rank[i] + g->rank[j]);
        }
    }
    printf("F2^%d  subspaces=%d\n", dim, g->size);
}

static int overlap(const Grid *g, int i, int y)
{
    return g->rank[g->meet[i][y]];
}

/* All scores use t = 2u and unnormalised dimensions. */
static int charge(const Grid *g, const Sites *s, int y)
{
    int i, h = 0;
    for (i = 0; i < MARKS; ++i) {
        h += s->degree[i] * (g->rank[y] - overlap(g, s->mark[i], y));
    }
    return h;
}

static void compare_all(const Grid *g, const Sites *s, int t,
                        int prediction, int bound, Trials *tr)
{
    int y, best = INT_MIN, greatest = 0;
    CHECK(t * g->rank[prediction] - 2 * charge(g, s, prediction) == bound);
    for (y = 0; y < g->size; ++y) {
        const int score = t * g->rank[y] - 2 * charge(g, s, y);
        if (best < score) {
            best = score;
            greatest = y;
        } else if (best == score) {
            greatest = g->join[greatest][y];
        }
    }
    CHECK(best == bound && greatest == prediction);
    ++tr->cases;
    tr->scores += (Word)g->size;
}

/* Take every affordable step, including equal prices and zero-width steps. */
static void flag(const Grid *g, int x, int y, int a, int b, Trials *tr)
{
    const int top = g->size - 1;
    const int at[] = {0, g->meet[x][y], x, g->join[x][y], top};
    const int price[] = {0, 2 * b, 2 * a, 2 * (a + b)};
    const Sites s = {{x, y, 0}, {a, b, 0}};
    int k, t;
    for (t = -2; t <= 14; ++t) {
        int upper = 0, last = 0;
        for (k = 0; k < 4; ++k) {
            int width = g->rank[at[k + 1]] - g->rank[at[k]];
            CHECK(width >= 0);
            upper += larger(0, t - price[k]) * width;
            if (price[k] <= t) last = k + 1;
        }
        compare_all(g, &s, t, at[last], upper, tr);
    }
}

static void small_flags(const Grid *g, Census *c)
{
    int x, y, a, b, t;
    for (x = 0; x < g->size; ++x) {
        for (a = 0; a <= 3; ++a) {
            const Sites s = {{x, 0, 0}, {a, 0, 0}};
            for (t = -2; t <= 14; ++t) {
                int best = t < 0 ? 0 : (t < 2 * a ? x : g->size - 1);
                int upper = larger(0, t) * g->rank[x]
                          + larger(0, t - 2 * a) * (g->dim - g->rank[x]);
                compare_all(g, &s, t, best, upper, &c->one);
            }
            for (y = 0; y < g->size; ++y) {
                for (b = 0; b <= a; ++b) flag(g, x, y, a, b, &c->two);
            }
        }
    }
}

static void three_sites(const Grid *g, int i, int j, int k, Census *c)
{
    int y, a, t;
    ++c->triples;
    for (y = 0; y < g->size; ++y) {
        const int x = g->rank[y];
        const int p = overlap(g, i, y), q = overlap(g, j, y), r = overlap(g, k, y);
        CHECK(p + q <= x && q + r <= x && r + p <= x);
        CHECK(2 * (p + q + r) <= 3 * x);
    }
    for (a = 1; a <= 3; ++a) {
        const Sites s = {{i, j, k}, {a, a, a}};
        for (t = -2; t <= 14; ++t) {
            compare_all(g, &s, t, t < 3 * a ? 0 : g->size - 1,
                        larger(0, t - 3 * a) * g->dim, &c->three);
        }
    }
}

static void complementary(const Grid *g, Census *c)
{
    int i, j, k;
    for (i = 0; i < g->size; ++i) {
        if (2 * g->rank[i] != g->dim) continue;
        for (j = 0; j < g->size; ++j) {
            if (2 * g->rank[j] != g->dim || g->meet[i][j] != 0) continue;
            for (k = 0; k < g->size; ++k) {
                if (2 * g->rank[k] != g->dim || g->meet[i][k] || g->meet[j][k]) continue;
                three_sites(g, i, j, k, c);
            }
            if (g->dim == 2) {
                /* Repeating i in the first two positions drops just one pair. */
                int x = g->rank[i], p = overlap(g, i, i), q = overlap(g, j, i);
                CHECK(x == 1 && p == 1 && q == 0 && 2 * (p + p + q) > 3 * x);
                ++c->repeated;
            }
        }
    }
}

static void print_trials(const char *label, const Trials *tr)
{
    printf("%-13s conditions=%" PRIu64 "  scores=%" PRIu64 "\n",
           label, tr->cases, tr->scores);
}

/* Dropping complementarity has a converse obstruction. Test every
 * half-dimensional triple, including coincident and intersecting ones.
 * For a nonzero intersection w the neutral layer w itself is an
 * admissible comparison, so its score can never be strictly higher. */
static void overlap_grid(const Grid *g)
{
    int i, j, k;
    long total = 0, good = 0, blocked = 0;
    for (i = 0; i < g->size; ++i) {
        if (2 * g->rank[i] != g->dim) continue;
        for (j = 0; j < g->size; ++j) {
            if (2 * g->rank[j] != g->dim) continue;
            for (k = 0; k < g->size; ++k) {
                const Sites s = {{i, j, k}, {1, 1, 1}};
                int w, y, best = 0;
                if (2 * g->rank[k] != g->dim) continue;
                ++total;
                w = g->meet[i][j];
                if (!w) w = g->meet[j][k];
                if (!w) w = g->meet[k][i];
                for (y = 0; y < g->size; ++y) {
                    int score = 3 * g->rank[y] - 2 * charge(g, &s, y);
                    best = larger(best, score);
                }
                CHECK((best == 0) == (w == 0));
                if (!w) {
                    ++good;
                } else {
                    int r = g->rank[w], h = charge(g, &s, w);
                    CHECK(r > 0 && h <= r && 0 < 3 * r - 2 * h);
                    CHECK(3 * r - 2 * h <= best);
                    ++blocked;
                }
            }
        }
    }
    CHECK(total == (g->dim == 2 ? 27 : 42875));
    CHECK(good == (g->dim == 2 ? 6 : 3360) && blocked == total - good);
    printf("all triples   n=%d  total=%ld  complementary=%ld  obstructed=%ld\n",
           g->dim, total, good, blocked);
}

static void subspace_trials(void)
{
    Grid g;
    Census c = {0};
    int n;
    for (n = 1; n <= 4; ++n) {
        build_grid(&g, n);
        small_flags(&g, &c);
        if (n % 2 == 0) overlap_grid(&g);
        complementary(&g, &c);
    }
    print_trials("one", &c.one);
    print_trials("two", &c.two);
    print_trials("three", &c.three);
    CHECK(c.one.cases == 6120 && c.one.scores == 324632);
    CHECK(c.two.cases == 811580 && c.two.scores == 51848640);
    CHECK(c.three.cases == 171666 && c.three.scores == 11482650);
    CHECK(c.triples == 3366 && c.repeated == 6);
}

/* A finite model with a genuine non-neutral saturation.
 * Generic ranks are 0,1,1,1,1,2. A layer (y,A) has A a subspace of
 * the cubic sections E(y) below. Order, meet and join are componentwise.
 * Its height is 4 rank(y) - dim A. The three ideals impose vanishing
 * at (1,0), (0,1), (1,1). See the derivation in the model note. */
enum { POINTS = 3, CHOICES = 8, LINES = 6, MOVING = 4, FULL = 5, BITS = 8 };

typedef struct {
    int target[POINTS];
    unsigned possible[256], fits[256], vanishes[256];
    int section_dim[LINES], bound[LINES][CHOICES];
    Word subspaces, layers, below[CHOICES], hit;
    Word by_dim[BITS + 1];
    unsigned attained[CHOICES];
} Cubics;

static int weight(unsigned v)
{
    int n = 0;
    for (; v != 0; v >>= 1) n += (int)(v & 1U);
    return n;
}

static int generic_rank(int y)
{
    return y == 0 ? 0 : (y == FULL ? 2 : 1);
}

/* Low to high coefficients of s^3, s^2 t, s t^2, t^3 for each homogeneous cubic. */
static unsigned at_point(unsigned p, int i)
{
    if (i == 0) return p & 1U;
    if (i == 1) return p >> 3;
    return (unsigned)weight(p) & 1U;
}

static void evaluate_cubics(Cubics *c)
{
    unsigned v;
    int i;
    for (v = 0; v < 256; ++v) {
        const unsigned p = v & 15U, q = v >> 4;
        unsigned lines = 1U << FULL;
        if (v == 0) lines |= 1U;
        if (q == 0) lines |= 1U << 1;
        if (p == 0) lines |= 1U << 2;
        if (p == q) lines |= 1U << 3;
        if (q == 2U * p) lines |= 1U << MOVING;
        CHECK(v == 0 || weight(lines) <= 2);
        c->possible[v] = lines;
        for (i = 0; i < POINTS; ++i) {
            unsigned ev = at_point(p, i) + 2U * at_point(q, i);
            if (ev == 0) c->vanishes[v] |= 1U << i;
            if (ev == 0 || ev == (unsigned)c->target[i]) c->fits[v] |= 1U << i;
            if ((lines & (1U << (i + 1))) != 0) CHECK(ev == 0 || ev == (unsigned)(i + 1));
        }
    }
}

static int log_size(unsigned size)
{
    int k = 0;
    CHECK(size >= 1 && size <= 256);
    while ((1U << k) < size) ++k;
    CHECK((1U << k) == size);
    return k;
}

/* Rank-nullity at each subset of places, also on the moving line. */
static void image_laws(Cubics *c)
{
    int y;
    for (y = 0; y < LINES; ++y) {
        const int r = generic_rank(y);
        unsigned sub, v;
        for (sub = 0; sub < CHOICES; ++sub) {
            unsigned kernel = 0, allowed = 0;
            for (v = 0; v < 256; ++v) {
                if ((c->possible[v] & (1U << y)) == 0) continue;
                if ((c->vanishes[v] & sub) == sub) ++kernel;
                if ((c->fits[v] & sub) == sub) ++allowed;
            }
            if (sub == 0) {
                c->section_dim[y] = log_size(kernel);
                CHECK(c->section_dim[y] == 4 * r - (y == MOVING));
            }
            CHECK(c->section_dim[y] - log_size(kernel) == r * weight(sub));
            c->bound[y][sub] = 4 * r - log_size(allowed);
        }
    }
}

/* The generic part of the predicted greatest layer. Its section space
 * is E(y) restricted by the selected marks. */
static int top_line(const Cubics *c, unsigned sub, int t)
{
    int count = weight(sub);
    if (count == 3) {
        if (c->bound[MOVING][7] != 1) return t < 3 ? 0 : FULL;
        return t < 2 ? 0 : (t < 4 ? MOVING : FULL);
    }
    if (count == 2) return t < 2 ? 0 : FULL;
    if (t < 0) return 0;
    if (count == 0 || t >= 2) return FULL;
    return c->target[sub == 1U ? 0 : (sub == 2U ? 1 : 2)];
}

/* A comparison layer need not contain every allowed section.
 * The three extra costs are measured on its saturation. */
static void realized_costs(const Cubics *c, int y, int h)
{
    const int r = generic_rank(y), base = c->bound[y][0];
    const int gain = 3 * r - 2 * h;
    int i, total = base, saved[POINTS], positive = 0;
    for (i = 0; i < POINTS; ++i) {
        int overlap_rank = y == c->target[i] || y == FULL;
        int local = c->bound[y][1U << i] - base;
        CHECK(local >= 0 && r + local <= h);
        saved[i] = r - overlap_rank - local;
        CHECK(saved[i] >= 0);
        if (saved[i] > 0) ++positive;
        total += local;
        if (h == r || 4 * r == 2 * h + 2) CHECK(r + local == h);
    }
    CHECK(total == c->bound[y][7] && total <= h);
    CHECK(gain <= base && gain <= r && gain + r <= 2);
    CHECK(gain <= saved[0] + saved[1] && gain <= saved[1] + saved[2]);
    CHECK(gain <= saved[2] + saved[0] && (gain <= 0 || positive >= 2));
    if (h == r || 4 * r == 2 * h + 2) CHECK(base == gain && total == h);
    if (h == r) CHECK(h == base);
}

static void inspect_layer(Cubics *c, int y, int dim, unsigned fits)
{
    unsigned sub;
    int t, r = generic_rank(y), h = 4 * r - dim;
    ++c->layers;
    CHECK(dim <= c->section_dim[y] && h >= 0);
    for (sub = 0; sub < CHOICES; ++sub) {
        if ((fits & sub) != sub) continue;
        ++c->below[sub];
        CHECK(h >= c->bound[y][sub]);
        if (sub == 7U) realized_costs(c, y, h);
        if (sub == 7U && 2 * h < 3 * r) {
            CHECK(y == MOVING && h == 1 && dim == c->section_dim[y]);
            ++c->hit;
        }
        for (t = -2; t <= 8; ++t) {
            int best = top_line(c, sub, t);
            int value = t * r - 2 * h;
            int upper = t * generic_rank(best) - 2 * c->bound[best][sub];
            CHECK(value <= upper);
            if (sub == 7U) {
                int ends = larger(0, 2 * (t - 3));
                CHECK(value - ends == 3 * r - 2 * h - larger((3 - t) * r, (t - 3) * (2 - r)));
                CHECK((best == MOVING) == (3 * generic_rank(best) > 2 * c->bound[best][7]));
                if (best != MOVING) CHECK(best == (t < 3 ? 0 : FULL));
            }
            if (value == upper) {
                CHECK(y == 0 || y == best || best == FULL);
                if (y == best) c->attained[sub] |= 1U << (t + 2);
            }
        }
    }
}

static void inspect_basis(Cubics *c, const unsigned row[], int dim)
{
    unsigned lines = c->possible[0], fits = c->fits[0];
    int i, y;
    ++c->subspaces;
    ++c->by_dim[dim];
    for (i = 0; i < dim; ++i) {
        lines &= c->possible[row[i]];
        fits &= c->fits[row[i]];
    }
    for (y = 0; y < LINES; ++y) {
        if ((lines & (1U << y)) != 0) inspect_layer(c, y, dim, fits);
    }
}

/* Every row space occurs once. Fix its pivot columns and independently
 * fill precisely the non-pivot entries strictly to the right of each pivot. */
static void enumerate_layers(Cubics *c)
{
    unsigned pivots;
    int i;
    for (pivots = 0; pivots < 256; ++pivots) {
        int col, dim = 0, cells = 0;
        unsigned row[BITS];
        int which[16], where[16];
        Mask choices;
        for (col = 0; col < BITS; ++col) {
            if ((pivots & (1U << col)) != 0) {
                row[dim++] = 1U << col;
            } else {
                for (i = 0; i < dim; ++i) {
                    CHECK(cells < 16);
                    which[cells] = i;
                    where[cells++] = col;
                }
            }
        }
        for (choices = 0; choices < (1UL << cells); ++choices) {
            unsigned basis[BITS];
            int k;
            for (i = 0; i < dim; ++i) basis[i] = row[i];
            for (k = 0; k < cells; ++k) {
                if ((choices & (1UL << k)) != 0) basis[which[k]] |= 1U << where[k];
            }
            inspect_basis(c, basis, dim);
        }
    }
}

/* The Gaussian binomial recurrence counts subspaces without generating
 * bases. Compare every subset of marked places with this second count. */
static Word space_count(int n)
{
    Word row[BITS + 1] = {1}, sum = 0;
    int j, k;
    CHECK(0 <= n && n <= BITS);
    for (j = 1; j <= n; ++j) {
        for (k = j; k >= 1; --k) row[k] += row[k - 1] * (UINT64_C(1) << (j - k));
    }
    for (k = 0; k <= n; ++k) sum += row[k];
    return sum;
}

static void arrangement(int a, int b, int d)
{
    static const Word expected[BITS + 1] = {
        1, 255, 10795, 97155, 200787, 97155, 10795, 255, 1
    };
    Cubics c = {0};
    unsigned sub;
    int i, fixed = (a == 1) + (b == 2) + (d == 3);
    c.target[0] = a;
    c.target[1] = b;
    c.target[2] = d;
    evaluate_cubics(&c);
    image_laws(&c);
    enumerate_layers(&c);
    for (i = 0; i <= BITS; ++i) CHECK(c.by_dim[i] == expected[i]);
    CHECK(c.subspaces == 417199 && c.layers == 417417);
    for (sub = 0; sub < CHOICES; ++sub) {
        Word total = 0;
        for (i = 0; i < LINES; ++i) total += space_count(4 * generic_rank(i) - c.bound[i][sub]);
        CHECK(c.below[sub] == total && c.attained[sub] == 2047U);
        if (fixed == 3 && weight(sub) == 1) CHECK(c.below[sub] == 29328);
        if (fixed == 3 && weight(sub) == 2) CHECK(c.below[sub] == 2879);
    }
    CHECK(c.bound[MOVING][7] == 4 - fixed);
    CHECK(c.below[7] == (fixed == 3 ? 406U : (fixed == 1 ? 392U : 391U)));
    CHECK(c.hit == (fixed == 3 ? 1U : 0U));
    printf("cubic %d%d%d     subspaces=%" PRIu64 "  layers=%" PRIu64
           "  under three=%" PRIu64 "  strict=%" PRIu64 "\n",
           a, b, d, c.subspaces, c.layers, c.below[7], c.hit);
}

/* In each of the 27 arrangements, keep the full allowed section
 * space for every generic line. Shrinking it can only raise height.
 * Compare the moving-line winner with the repeated-mark ties. */
static void cubic_comparison(void)
{
    int a, b, d, matched = 0, tied = 0, coincident = 0, strict = 0;
    for (a = 1; a <= POINTS; ++a) for (b = 1; b <= POINTS; ++b)
    for (d = 1; d <= POINTS; ++d) {
        Cubics c = {0};
        const int w = a == b || a == d ? a : (b == d ? b : 0);
        int y, best = 0;
        c.target[0] = a;
        c.target[1] = b;
        c.target[2] = d;
        evaluate_cubics(&c);
        image_laws(&c);
        for (y = 0; y < LINES; ++y) {
            if (y != MOVING) best = larger(best, 3 * generic_rank(y) - 2 * c.bound[y][7]);
        }
        CHECK((w == 0) == (best == 0));
        if (w == 0) {
            int gain = 3 * generic_rank(MOVING) - 2 * c.bound[MOVING][7];
            ++matched;
            if (gain > best) {
                CHECK(a == 1 && b == 2 && d == 3 && c.bound[MOVING][7] == 1);
                ++strict;
            }
        } else {
            int h = c.bound[w][7];
            CHECK(generic_rank(w) == 1 && 3 - 2 * h == best && best > 0);
            if (a == b && b == d) {
                CHECK(h == 0);
                ++coincident;
            } else {
                CHECK(h == 1 && best == 1);
                ++tied;
            }
        }
    }
    CHECK(matched == 6 && strict == 1 && tied == 18 && coincident == 3);
    printf("cubic triples distinct=%d  strict=%d  same (R,H) ties=%d  all equal=%d\n",
           matched, strict, tied, coincident);
}

static void cubic_model(void)
{
    int a, b;
    for (a = 1; a <= POINTS; ++a) for (b = 1; b <= POINTS; ++b) {
        if (a != b) arrangement(a, b, 6 - a - b);
    }
}

/* Check both sides of the loss of one intersection constraint.
 * The loop is in increasing lexicographic order. */
static void overlap_control(void)
{
    int x, a, b, c, cases = 0, relaxed = 0, full = 0, smaller = 0;
    for (x = 0; x <= 8; ++x) for (a = 0; a <= 4; ++a)
    for (b = 0; b <= 4; ++b) for (c = 0; c <= 4; ++c) {
        ++cases;
        if (a > x || b > x || c > x || x > 4 + a || x > 4 + b || x > 4 + c) continue;
        if (b + c > x || c + a > x || 2 * (a + b + c) <= 3 * x) continue;
        if (a + b <= x) ++full;
        if (x < 1 || (x == 1 && (a < 1 || (a == 1 && b < 1)))) ++smaller;
        if (relaxed == 0) CHECK(x == 1 && a == 1 && b == 1 && c == 0);
        CHECK(x >= 1 && a >= 1 && b >= 1);
        ++relaxed;
    }
    CHECK(cases == 1125 && full == 0 && relaxed == 16 && smaller == 0);
    printf("overlaps      tuples=%d  full=%d  relaxed=%d  least=(1,1,1,0)\n",
           cases, full, relaxed);
}

static int costs(int p, int z, int h, int base, int i, int j, int k)
{
    int l = i + j + k;
    return base >= 0 && i >= 0 && j >= 0 && k >= 0 &&
           base + i + j >= p && base + j + k >= p && base + k + i >= p &&
           base + l <= h && 2 * l + 3 * z >= 6 * p;
}

static int reconstruct(int p, int z, int h)
{
    if (2 * h < 3 * p) {
        int a = h - p;
        return costs(p, z, h, 3 * p - 2 * h, a, a, a);
    } else {
        int a = larger(0, 2 * p - h);
        return costs(p, z, h, 0, a, p - a, p - a);
    }
}

/* The last inequality matters at rank 3, degree 2 and total rank 4.
 * Enumerate unused height as well as equality in the budget. */
static void height_boundary(void)
{
    int b, i, j, k, h, relaxed = 0, seven = 0, eight = 0;
    for (h = 7; h <= 8; ++h) for (b = 0; b <= h; ++b)
    for (i = 0; i + b <= h; ++i) for (j = 0; j + i + b <= h; ++j)
    for (k = 0; k + j + i + b <= h; ++k) {
        if (b + i + j < 6 || b + j + k < 6 || b + k + i < 6) continue;
        if (h == 7) ++relaxed;
        if (!costs(6, 8, h, b, i, j, k)) continue;
        if (h == 7) ++seven;
        if (h == 8) {
            CHECK(b == 2 && i == 2 && j == 2 && k == 2);
            ++eight;
        }
    }
    CHECK(seven == 0 && relaxed == 9 && eight == 1);
    printf("height wall   H=7 full=%d  relaxed=%d  H=8 full=%d  costs=(2,2,2,2)\n",
           seven, relaxed, eight);
}

static void budget_box(int p, int z)
{
    int b, i, j, k, least = INT_MAX;
    for (b = 0; b <= p; ++b) for (i = 0; i <= p; ++i)
    for (j = 0; j <= p; ++j) for (k = 0; k <= p; ++k) {
        int h, total = b + i + j + k;
        for (h = total; h <= 4 * z; ++h) {
            int boundary, sharp;
            if (!costs(p, z, h, b, i, j, k)) continue;
            CHECK(3 * p <= b + 2 * h && p <= h && 4 * p <= 2 * h + z);
            CHECK(p + i <= h && p + j <= h && p + k <= h);
            sharp = b + 2 * h == 3 * p;
            boundary = h == p || 4 * p == 2 * h + z;
            CHECK(sharp == (p + i == h && p + j == h && p + k == h));
            if (boundary) CHECK(sharp);
            if (sharp) CHECK(total == h);
            if (h < least) least = h;
        }
    }
    CHECK(least == p + larger(0, p - z / 2));
}

static void projection(void)
{
    Word checked = 0, valid = 0, hit = 0;
    int p, z, h;
    for (z = 0; z <= 128; ++z) for (p = 0; p <= z; ++p) {
        if (z <= 12) budget_box(p, z);
        for (h = 0; h <= 2 * z; ++h) {
            int ok = p <= h && 4 * p <= 2 * h + z;
            ++checked;
            CHECK(ok == reconstruct(p, z, h));
            if (ok) {
                ++valid;
                if (2 * h < 3 * p) ++hit;
            }
        }
    }
    CHECK(checked == 1439425 && valid == 990145 && hit == 89440);
    printf("projection    triples=%" PRIu64 "  valid=%" PRIu64 "  strict=%" PRIu64 "\n",
           checked, valid, hit);
}

typedef struct {
    Word rows, valid, hit, sharp, prices, by_interval;
} Budgets;

static void price_bound(int d, int r, int base, int l, Budgets *tot)
{
    int t;
    const int h = base + l, gain = 3 * d * r - 2 * h;
    const int sharp = 2 * gain == 8 * d;
    ++tot->valid;
    CHECK(gain <= base && gain <= d * r && gain <= d * (8 - r));
    CHECK(2 * gain <= 8 * d);
    CHECK(sharp == (r == 4 && base == d * r && l == 0));
    if (gain > 0) ++tot->hit;
    if (sharp) ++tot->sharp;
    for (t = -1; t <= 4 * d + 1; ++t) {
        int endpoints = larger(0, 8 * (t - 3 * d));
        int upper = larger(endpoints, 4 * (t - 2 * d));
        int score = t * r - 2 * h;
        int penalty = larger((3 * d - t) * r, (t - 3 * d) * (8 - r));
        CHECK(score - endpoints == gain - penalty);
        CHECK(penalty >= 0 && (t != 3 * d || penalty == 0));
        CHECK(score <= upper);
        CHECK(!sharp || larger(score, endpoints) == upper);
        ++tot->prices;
    }
}

static void local_costs(void)
{
    Budgets tot = {0};
    int d, r, i, j, k, base;
    for (d = 1; d <= 4; ++d) for (r = 0; r <= 8; ++r) {
        const int p = d * r, z = 8 * d, cap = 3 * p / 2;
        for (i = 0; i <= p; ++i) for (j = 0; j <= p; ++j) for (k = 0; k <= p; ++k) {
            int l = i + j + k;
            int floor = larger(0, p + larger(i, larger(j, k)) - l);
            if (2 * l + 3 * z >= 6 * p && floor <= cap) {
                tot.by_interval += (Word)(cap - floor + 1);
            }
            for (base = 0; base <= cap; ++base) {
                ++tot.rows;
                if (costs(p, z, base + l, base, i, j, k)) price_bound(d, r, base, l, &tot);
            }
        }
    }
    CHECK(tot.rows == 5409984 && tot.valid == 3143448 && tot.by_interval == tot.valid);
    CHECK(tot.hit == 5328 && tot.sharp == 4 && tot.prices == 55340632);
    printf("local costs   rows=%" PRIu64 "  valid=%" PRIu64 "  strict=%" PRIu64
           "  sharp=%" PRIu64 "  scores=%" PRIu64 "\n",
           tot.rows, tot.valid, tot.hit, tot.sharp, tot.prices);
}

/* Three nonzero vectors of the binary plane, with all target permutations. */
static void maps(void)
{
    int a, b, i, j, constants = 0, linear = 0, wins = 0;
    for (a = 1; a <= 3; ++a) for (b = 1; b <= 3; ++b) if (a != b) {
        int unique = 0;
        for (i = 1; i <= 3; ++i) {
            int miss = (a != i) + (b != i) + ((a ^ b) != i);
            CHECK(miss == 2 && costs(1, 2, miss, 0, a != i, b != i, (a ^ b) != i));
            ++constants;
            for (j = 1; j <= 3; ++j) if (i != j) {
                int k = (a ^ b) != (i ^ j);
                int h = 1 + (a != i) + (b != j) + k;
                CHECK(costs(1, 2, h, 1, a != i, b != j, k));
                if (2 * h < 3) ++unique;
                ++linear;
            }
        }
        CHECK(unique == 1);
        wins += unique;
    }
    CHECK(constants == 18 && linear == 36 && wins == 6);
    printf("binary maps   constant=%d  invertible=%d  strict=%d\n", constants, linear, wins);
}

#define HEADER_MAX UINT64_C(2147483647)
#define HEIGHT_MAX UINT64_C(9223372036854775807)

/* Only sums, products and comparisons. Given 2H < 3P and Q <= P,
 * both guarded sums are below 4 HEADER_MAX^2 < 2^64. */
static Word clears(Word n, Word d, Word r, Word h, Word q)
{
    Word p;
    if (n < 1 || n > HEADER_MAX || d < 1 || d > HEADER_MAX ||
        r > n || h > HEIGHT_MAX) return 0;
    p = d * r;
    if (h < p || p < q || h + h >= p + p + p) return 0;
    if (h + h + d * n < (p + p) + (p + p)) return 0;
    return h + h + q < p + p + p ? 1 : 0;
}

/* Subtract only after an order check. On the lower half of the rank
 * axis the first height bound already implies the second. */
static Word difference_test(Word n, Word d, Word r, Word h, Word q)
{
    Word target;
    if (n == 0 || d == 0 || n >= (UINT64_C(1) << 31) ||
        d >= (UINT64_C(1) << 31) || r > n || h > UINT64_MAX / 2) return 0;
    if (h < r * d) return 0;
    if (r > n - r && 2 * h < d * (3 * r - (n - r))) return 0;
    target = 3 * d * r;
    return 2 * h < target && q < target - 2 * h ? 1 : 0;
}

/* A third calculation rounds the lower height bound up to the nearest
 * integer and the strict upper bound down. */
static Word interval(Word n, Word d, Word r, Word h, Word q)
{
    if (n > 0 && n <= HEADER_MAX && d > 0 && d <= HEADER_MAX &&
        r <= n && h <= HEIGHT_MAX) {
        const Word p = d * r, half = d * n / 2;
        const Word low = p <= half ? p : p + (p - half);
        if (q < 3 * p && h >= low) return h <= (3 * p - 1 - q) / 2 ? 1 : 0;
    }
    return 0;
}

#ifdef CHECK_LEAN
extern uint64_t l_Marked_Measurement_clears(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif

static Word checked_test(Word n, Word d, Word r, Word h, Word q)
{
    const Word yes = clears(n, d, r, h, q);
    CHECK(yes <= 1 && yes == difference_test(n, d, r, h, q));
    CHECK(yes == interval(n, d, r, h, q));
#ifdef CHECK_LEAN
    CHECK(yes == l_Marked_Measurement_clears(n, d, r, h, q));
#endif
    return yes;
}

/* Keep one candidate fixed. Check every nonempty closed interval of
 * doubled integer prices in the test range against just its two ends. */
static int one_band(int n, int d, int r, int h, int q, Word *tests)
{
    const int gain = 3 * d * r - 2 * h, last = 4 * d + 1;
    int a, b, anywhere = 0;
    for (a = -1; a <= last; ++a) {
        int ok = 1;
        for (b = a; b <= last; ++b) {
            int value = b * r - 2 * h;
            int both = value > q + larger(0, (b - 3 * d) * n);
            int low = gain > q + (3 * d - a) * r;
            int high = gain > q + (b - 3 * d) * (n - r);
            if (b > 0 && both) anywhere = 1;
            if (!both) ok = 0;
            CHECK(ok == (low && high));
            ++*tests;
        }
    }
    CHECK(anywhere == (gain > q));
    return anywhere;
}

static void price_bands(void)
{
    Word tests = 0, rows = 0;
    int n, d, r, h, q;
    for (n = 1; n <= 8; ++n) for (d = 1; d <= 4; ++d) {
        int k = n / 2;
        for (q = 0; q <= d * k + 1; ++q) {
            int found = 0;
            for (r = 0; r <= n; ++r) for (h = 0; h <= 2 * d * n; ++h) {
                int yes;
                if (!reconstruct(d * r, d * n, h)) continue;
                yes = one_band(n, d, r, h, q, &tests);
                if (yes) found = 1;
                if (r == k && h == d * k) CHECK(yes == (q < d * k));
                if (2 * (3 * d * r - 2 * h) == d * n) CHECK(2 * r == n && h == d * r);
                CHECK((Word)yes == checked_test((Word)n, (Word)d, (Word)r, (Word)h, (Word)q));
                ++rows;
            }
            CHECK(found == (q < d * k));
        }
    }
    CHECK(rows == 36392 && tests == 5194392);
    printf("price bands   rows=%" PRIu64 "  intervals=%" PRIu64 "\n", rows, tests);
}

static void word_edges(void)
{
    const Word z = HEADER_MAX * HEADER_MAX;
    const Word v[] = {0, 1, 2, 3, 4, 5, 6, 8, 16, HEADER_MAX - 1, HEADER_MAX,
                      HEADER_MAX + 1, z, (3 * z - 1) / 2, (3 * z + 1) / 2,
                      HEIGHT_MAX, HEIGHT_MAX + 1, UINT64_MAX};
    Word count[2] = {0}, q, n, d, r, h, dense = 0;
    int i, j, k, l, m;
    CHECK(sizeof v / sizeof v[0] == EDGE_COUNT);
    for (i = 1; i < EDGE_COUNT; ++i) CHECK(v[i - 1] < v[i]);
    for (i = 0; i < EDGE_COUNT; ++i) for (j = 0; j < EDGE_COUNT; ++j)
    for (k = 0; k < EDGE_COUNT; ++k) for (l = 0; l < EDGE_COUNT; ++l)
    for (m = 0; m < EDGE_COUNT; ++m) {
        ++count[checked_test(v[i], v[j], v[k], v[l], v[m])];
    }
    CHECK(count[0] + count[1] == 1889568);
    CHECK(count[0] == 1888111 && count[1] == 1457);
    printf("word edges    total=1889568  zero=%" PRIu64 "  one=%" PRIu64 "\n",
           count[0], count[1]);
    for (n = 0; n <= 24; ++n) for (d = 0; d <= 16; ++d)
    for (r = 0; r <= n + 1; ++r) for (h = 0; h <= 2 * d * n + 2; ++h)
    for (q = 0; q <= 3; ++q) {
        Word yes = checked_test(n, d, r, h, q);
        int valid = n > 0 && d > 0 && r <= n &&
                    reconstruct((int)(r * d), (int)(n * d), (int)h);
        CHECK((yes == 1) == (valid && 2 * h + q < 3 * d * r));
        ++dense;
    }
    CHECK(dense == 6055400);
    printf("small words   tuples=%" PRIu64 "\n", dense);
    CHECK(checked_test(4, 2, 3, 7, 0) == 0);
    CHECK(checked_test(4, 2, 3, 8, 0) == 1);
    CHECK(checked_test(4, 2, 2, 6, 0) == 0);
    CHECK(checked_test(4, 2, 2, 5, 1) == 1);
    CHECK(checked_test(4, 2, 2, 5, 2) == 0);
    CHECK(checked_test(2, 1, 1, 1, 0) == 1);
}

/* Enumerate tables with one fee at each rank. Direct maximization breaks
 * ties at the highest rank. At the fixed price 3d/2, every strict level
 * set of the resulting gains must be an interval of prices. */
static void maximizing_layers(void)
{
    enum { N = 6, D = 4, LAST = 4 * D + 2 };
    int r, t, q, lo[N + 1], width[N + 1];
    Word tables = 1, table, checks = 0;
    for (r = 0; r <= N; ++r) {
        lo[r] = larger(D * r, 2 * D * r - N * D / 2);
        width[r] = 3 * D * r / 2 - lo[r] + 1;
        CHECK(width[r] > 0);
        tables *= (Word)width[r];
    }
    for (table = 0; table < tables; ++table) {
        Word index = table;
        int h[N + 1], at[LAST + 3];
        for (r = 0; r <= N; ++r) {
            h[r] = lo[r] + (int)(index % (Word)width[r]);
            index /= (Word)width[r];
            CHECK(reconstruct(D * r, D * N, h[r]));
        }
        for (t = -2; t <= LAST; ++t) {
            int best = INT_MIN, chosen = 0;
            for (r = 0; r <= N; ++r) {
                int score = t * r - 2 * h[r];
                if (score >= best) {
                    best = score;
                    chosen = r;
                }
            }
            at[t + 2] = chosen;
            if (t > -2) CHECK(at[t + 1] <= chosen);
        }
        for (q = 0; q <= D * N / 2; ++q) {
            int first = LAST + 1, last = -3;
            for (t = -2; t <= LAST; ++t) {
                int k = at[t + 2];
                Word yes = checked_test(N, D, (Word)k, (Word)h[k], (Word)q);
                CHECK((yes == 1) == (2 * h[k] + q < 3 * D * k));
                if (yes) {
                    if (first > t) first = t;
                    last = t;
                }
                ++checks;
            }
            for (t = first; t <= last; ++t) {
                int k = at[t + 2];
                CHECK(2 * h[k] + q < 3 * D * k);
            }
            if (first <= last) CHECK(first <= 3 * D && 3 * D <= last);
        }
    }
    CHECK(tables == 1575 && checks == 429975);
    printf("price tables  tables=%" PRIu64 "  tests=%" PRIu64 "\n", tables, checks);
}

static int decimal(const char *p, Word *value)
{
    Word v = 0;
    if (*p == '\0') return 0;
    for (; *p != '\0'; ++p) {
        Word digit;
        if (*p < '0' || *p > '9') return 0;
        digit = (Word)(*p - '0');
        if (v > (UINT64_MAX - digit) / 10) return 0;
        v = 10 * v + digit;
    }
    *value = v;
    return 1;
}

static int single(int argc, char **argv)
{
    Word p[5] = {0};
    int i;
    if ((argc != 6 && argc != 7) || strcmp(argv[1], "--test") != 0) return 0;
    for (i = 2; i < argc; ++i) if (!decimal(argv[i], &p[i - 2])) return 0;
    printf("%" PRIu64 "\n", checked_test(p[0], p[1], p[2], p[3], p[4]));
    return 1;
}

int main(int argc, char **argv)
{
    if (argc > 1) {
        if (!single(argc, argv)) {
            fputs("Usage: mark-cert [--test N D R H [Q]]\n"
                  "Use unsigned 64-bit decimal integers.\n", stderr);
            return EXIT_FAILURE;
        }
    } else {
        subspace_trials();
        cubic_comparison();
        cubic_model();
        overlap_control();
        height_boundary();
        projection();
        local_costs();
        maps();
        word_edges();
        price_bands();
        maximizing_layers();
#ifdef CHECK_LEAN
        puts("Linked scalar agrees on all tested arguments.");
#endif
        puts("All finite checks passed.");
    }
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
