/*
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi, "Copull"
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 * No patent rights are granted.
 *
 * Exact integer checker for qubit stabilizer bounds. ISO C99.
 * The dual mode accepts 1 <= d <= n <= 1000 and a nonnegative g of
 * length d. All larger indices are zero. The dual multiplier is -g.
 * In tail mode supply n+1 magnitudes, with the opposite sign from d onwards.
 * Seed mode rebuilds the same signed polynomial up to a common scale.
 * Fixed storage with checked overflow. No numerical optimization is used.
 */
#include <ctype.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { CAP = 256, MAX_N = 1000, MAX_RECORDS = 1000000 };

typedef struct {
    uint32_t limb[CAP];
    unsigned used;
} Nat;

typedef struct {
    Nat pos;
    Nat neg;
    Nat g;
} Cell;

static void fail(const char *msg)
{
    (void)fprintf(stderr, "rejected: %s\n", msg);
    exit(EXIT_FAILURE);
}

static int first_byte(void)
{
    int c;
    do {
        c = getchar();
    } while (c != EOF && isspace((unsigned char)c));
    if (ferror(stdin)) fail("input error");
    return c;
}

static void end_number(int c)
{
    if (ferror(stdin)) fail("input error");
    if (c != EOF && !isspace((unsigned char)c)) fail("trailing data in integer");
}

/* Signed inputs are accepted only in the two torus coordinates. */
static uint64_t magnitude(uint64_t ceiling, int signed_coordinate)
{
    int c = first_byte();
    uint64_t a = 0;
    unsigned digits = 0;
    if (signed_coordinate && c == '-') c = getchar();
    while (c >= '0' && c <= '9') {
        uint64_t d = (uint64_t)(c - '0');
        if (++digits > 20u || d > ceiling || a > (ceiling-d)/10u) fail("integer range");
        a = 10u*a + d;
        c = getchar();
    }
    if (digits == 0u) fail("expected integer");
    end_number(c);
    return a;
}

static unsigned small(unsigned ceiling)
{
    return (unsigned)magnitude(ceiling, 0);
}

static uint32_t digit(const Nat *a, unsigned i)
{
    return i < a->used ? a->limb[i] : 0u;
}

static void normalize(Nat *a)
{
    while (a->used != 0u && a->limb[a->used-1u] == 0u) --a->used;
}

static void append(Nat *a, uint32_t x)
{
    if (a->used >= CAP) fail("integer overflow");
    a->limb[a->used++] = x;
}

static void read_nat(Nat *a)
{
    int c = first_byte();
    unsigned digits = 0;
    a->used = 0;
    while (c >= '0' && c <= '9') {
        unsigned i;
        uint64_t carry = (uint64_t)(c - '0');
        if (++digits > 10u*CAP) fail("too many digits");
        for (i = 0; i < a->used; ++i) {
            uint64_t z = 10u*(uint64_t)a->limb[i] + carry;
            a->limb[i] = (uint32_t)z;
            carry = z >> 32;
        }
        if (carry != 0u) append(a, (uint32_t)carry);
        c = getchar();
    }
    if (digits == 0u) fail("expected natural number");
    end_number(c);
}

static void show_hex(const Nat *a)
{
    unsigned i = a->used;
    if (i == 0u) {
        (void)putchar('0');
        return;
    }
    (void)printf("%" PRIx32, a->limb[--i]);
    while (i != 0u) (void)printf("%08" PRIx32, a->limb[--i]);
}

/* One executable step for both low-to-high integer comparison and
 * the simultaneous update of 64 coordinates. The fourth input is
 * reflected in the top of the unsigned range when x exceeds y. */
#ifdef USE_EXTRACTED_STEP
extern uint64_t checked_step(uint64_t s, uint64_t x, uint64_t y, uint64_t z);
#else
static uint64_t checked_step(uint64_t s, uint64_t x, uint64_t y, uint64_t z)
{
    return x < y ? 0u : (y < x ? UINT64_MAX - z : s);
}
#endif

static void single_step(void)
{
    uint64_t s = magnitude(UINT64_MAX, 0);
    uint64_t x = magnitude(UINT64_MAX, 0);
    uint64_t y = magnitude(UINT64_MAX, 0);
    uint64_t z = magnitude(UINT64_MAX, 0);
    (void)printf("S %" PRIu64 "\n", checked_step(s, x, y, z));
}

static uint64_t compare_step(uint64_t state, uint64_t x, uint64_t y)
{
    return checked_step(state, x, y, UINT64_MAX - 2u);
}

static uint64_t pair64(const Nat *a, unsigned i)
{
    return ((uint64_t)digit(a, i+1u) << 32) | (uint64_t)digit(a, i);
}

static uint64_t compare(const Nat *a, const Nat *b)
{
    unsigned m = a->used > b->used ? a->used : b->used;
    uint64_t state = 1u;
    unsigned i;
    for (i = 0; i < m || i == 0u; i += 2u)
        state = compare_step(state, pair64(a, i), pair64(b, i));
    return state;
}

/* dst += x * y * 2^(32*offset). Inputs are disjoint.
 * The carry is at most 2^32-1. Each inner value is at most
 * (2^32-1)^2 + 2*(2^32-1) = 2^64-1.
 */
static void add_scaled(Nat *dst, const Nat *x, uint32_t y, unsigned offset)
{
    unsigned i;
    uint64_t carry = 0u;
    if (y == 0u || x->used == 0u) return;
    if (offset >= CAP || x->used > CAP-offset) fail("product overflow");
    while (dst->used < offset+x->used) append(dst, 0u);
    for (i = 0; i < x->used; ++i) {
        unsigned j = offset+i;
        uint64_t z = (uint64_t)x->limb[i]*y + dst->limb[j] + carry;
        dst->limb[j] = (uint32_t)z;
        carry = z >> 32;
    }
    i += offset;
    while (carry != 0u) {
        if (i == dst->used) append(dst, 0u);
        carry += dst->limb[i];
        dst->limb[i++] = (uint32_t)carry;
        carry >>= 32;
    }
}

static void add_product(Nat *dst, const Nat *a, const Nat *b)
{
    unsigned i;
    for (i = 0; i < b->used; ++i) add_scaled(dst, a, b->limb[i], i);
}

/* Exact dst -= y*x. This is used to strip one factor 1+3z.
 * The subtrahend in a single digit is at most (2^32-1)*3+3.
 */
static void take_scaled(Nat *dst, const Nat *x, uint32_t y)
{
    uint64_t borrow = 0u;
    unsigned i = 0;
    if (x->used > dst->used || y == 0u || y > 3u) fail("negative difference or invalid factor");
    while (i < x->used || borrow != 0u) {
        uint64_t lo, sub;
        if (i >= dst->used) fail("negative difference");
        sub = (uint64_t)digit(x, i)*y + borrow;
        lo = (uint64_t)(uint32_t)sub;
        borrow = (sub >> 32) + (uint64_t)(dst->limb[i] < lo);
        dst->limb[i] = (uint32_t)(((uint64_t)1u << 32) + dst->limb[i] - lo);
        ++i;
    }
    normalize(dst);
}

static void initial(Cell *r, unsigned n, unsigned d)
{
    unsigned i, j;
    append(&r[0].pos, 1u);
    for (i = 0; i < n; ++i) {
        for (j = d-1u; j != 0u; --j)
            add_scaled(&r[j].pos, &r[j-1u].pos, 3u, 0u);
    }
}

/* At site weight i, pos-neg is the coefficient vector of
 * (1+3z)^(n-i)(1-z)^i. Work modulo z^d. The forward sweep removes
 * an inactive site, and the backward sweep adds an active site.
 */
static void replace_site(Cell *r, unsigned d)
{
    unsigned j;
    for (j = 1; j < d; ++j) {
        take_scaled(&r[j].pos, &r[j-1u].pos, 3u);
        take_scaled(&r[j].neg, &r[j-1u].neg, 3u);
    }
    for (j = d-1u; j != 0u; --j) {
        const Cell *prev = r+j-1u;
        add_scaled(&r[j].pos, &prev->pos, 1u, 0u);
        add_scaled(&r[j].pos, &prev->neg, 2u, 0u);
        add_scaled(&r[j].neg, &prev->neg, 1u, 0u);
        add_scaled(&r[j].neg, &prev->pos, 2u, 0u);
    }
}

static void account(const Cell *r, unsigned d, unsigned i, unsigned exponent,
                    Nat *lhs, Nat *rhs)
{
    unsigned j;
    lhs->used = 0;
    rhs->used = 0;
    if (i < d)
        add_scaled(lhs, &r[i].g, UINT32_C(1) << (exponent & 31u), exponent/32u);
    for (j = 0; j < d; ++j) {
        add_product(lhs, &r[j].neg, &r[j].g);
        add_product(rhs, &r[j].pos, &r[j].g);
    }
}

/* Coefficients in a nonempty tail are stored as absolute values.
 * From d onwards, reverse their sign. The full vector g satisfies
 * g[i] >= 0 before d and g[i] <= 0 afterwards.
 * For an array viewed as a sequence, write D for its left shift.
 * At row i the signed transform is
 *   (1+3D)^(n-i) (1-D)^i g at zero.
 * The first pass leaves h[j] = (1+3D)^(n-j) g at j.
 * Since 1-D = (1+3D)-4D, the second pass computes
 *   sum_j binomial(i,j) (-4)^j h[j].
 * Even when the result is small, every carry and borrow is checked.
 */
static void transform_tail(Cell *r, unsigned n, unsigned d, Nat *mass)
{
    unsigned i, j;
    for (i = 0; i <= n; ++i) {
        Nat *side = i < d ? &r[i].pos : &r[i].neg;
        add_scaled(side, &r[i].g, 1u, 0u);
    }
    for (i = n; i != 0u; --i) {
        for (j = 0; j < i; ++j) {
            add_scaled(&r[j].pos, &r[j+1u].pos, 3u, 0u);
            add_scaled(&r[j].neg, &r[j+1u].neg, 3u, 0u);
        }
    }
    mass->used = 0;
    add_scaled(mass, &r[0].pos, 1u, 0u);
    add_scaled(mass, &r[0].neg, 1u, 0u);
    for (i = 1u; i <= n; ++i) {
        for (j = n; j >= i; --j) {
            Nat p, q;
            p.used = q.used = 0u;
            add_scaled(&p, &r[j-1u].pos, 1u, 0u);
            add_scaled(&p, &r[j].neg, 4u, 0u);
            add_scaled(&q, &r[j-1u].neg, 1u, 0u);
            add_scaled(&q, &r[j].pos, 4u, 0u);
            r[j].pos.used = p.used;
            r[j].neg.used = q.used;
            for (unsigned k = 0u; k < p.used; ++k) r[j].pos.limb[k] = p.limb[k];
            for (unsigned k = 0u; k < q.used; ++k) r[j].neg.limb[k] = q.limb[k];
        }
    }
}

static void half(Nat *a)
{
    unsigned i = a->used;
    uint32_t carry = 0u;
    while (i != 0u) {
        uint32_t t = a->limb[--i];
        a->limb[i] = carry | (t >> 1);
        carry = (uint32_t)(t & 1u) << 31;
    }
    if (carry != 0u) fail("inexact half");
    normalize(a);
}

/* The unsigned total, sum |g[j]| binomial(n,j) 3^j, is independent of
 * row i. Together with the signed result it uniquely fixes both channels.
 * Discard the nonnegative term on the right associated with j >= d.
 */
static void tail_account(const Cell *r, const Nat *mass, unsigned d,
                         unsigned i, unsigned exponent, Nat *lhs, Nat *rhs)
{
    lhs->used = rhs->used = 0u;
    add_scaled(lhs, mass, 1u, 0u);
    add_scaled(rhs, mass, 1u, 0u);
    add_scaled(lhs, &r[i].neg, 1u, 0u);
    add_scaled(rhs, &r[i].pos, 1u, 0u);
    take_scaled(lhs, &r[i].pos, 1u);
    take_scaled(rhs, &r[i].neg, 1u);
    half(lhs);
    half(rhs);
    if (i < d)
        add_scaled(lhs, &r[i].g, UINT32_C(1) << (exponent & 31u), exponent/32u);
}

/* Positive-distance codes with k >= 1. Checks the shadow inequality
 * independently at all n+1 weights. The test only relies on the signs,
 * support and exact row equalities. Divisions are exact and checked.
 */
static void divide_small(Nat *a, unsigned y)
{
    uint64_t rem = 0u;
    unsigned i = a->used;
    if (y == 0u || y > MAX_N) fail("division range");
    while (i != 0u) {
        uint64_t t = (rem << 32) + a->limb[--i];
        a->limb[i] = (uint32_t)(t/y);
        rem = t%y;
    }
    if (rem != 0u) fail("nonintegral coefficient");
    normalize(a);
}

/* Read the first h+1 coefficients of (1+z)^t / (1-z^2)^(h+1) backwards.
 * k b[k] = t b[k-1] + (k+2h-t) b[k-2].
 */
static void leading_terms(Cell *v, unsigned h, unsigned t, unsigned factor)
{
    unsigned k;
    Nat prev, older;
    prev.used = older.used = 0u;
    append(&prev, 1u);
    add_scaled(&v[h].g, &prev, factor, 0u);
    for (k = 1u; k <= h; ++k) {
        Nat b;
        b.used = 0u;
        add_scaled(&b, &prev, t, 0u);
        if (k >= 2u) {
            if (k+2u*h < t) fail("coefficient range");
            add_scaled(&b, &older, k+2u*h-t, 0u);
        }
        divide_small(&b, k);
        add_scaled(&v[h-k].g, &b, factor, 0u);
        older = prev;
        prev = b;
    }
}

static void trailing_terms(Cell *w, unsigned n, unsigned h, unsigned factor, int subtract)
{
    Nat b;
    unsigned i;
    b.used = 0u;
    append(&b, factor);
    for (i = h; 2u*i < n; ++i) {
        unsigned j = n-2u*i-1u;
        Nat a;
        if (subtract) take_scaled(&w[j].g, &b, 1u);
        else add_scaled(&w[j].g, &b, 1u, 0u);
        a.used = 0u;
        add_scaled(&a, &b, i+1u, 0u);
        divide_small(&a, i+1u-h);
        b = a;
    }
}

static unsigned weights_for_shadow(Cell *v, Cell *w, unsigned n)
{
    unsigned h = 2u*((n+2u)/6u)+1u;
    if (n%6u == 4u) {
        --h;
        leading_terms(v, h-1u, 0u, 8u*n);
        leading_terms(v, h, 3u, 1u);
        trailing_terms(w, n, h-1u, 8u*n, 0);
        trailing_terms(w, n, h, 8u, 1);
    } else {
        unsigned t = 3u*h+1u-n;
        if (t > 6u) fail("polynomial degree");
        leading_terms(v, h, t, 1u);
        trailing_terms(w, n, h, 1u << t, 0);
    }
    if (h > n || v[0].g.used == 0u) fail("vanishing origin");
    return h;
}

static unsigned shadow(unsigned id, int detail)
{
    unsigned i, h, n = small(MAX_N);
    Cell *v, *w;
    Nat mv, mw;
    if (n == 0u) fail("zero length");
    v = (Cell *)calloc(n+1u, sizeof(*v));
    w = (Cell *)calloc(n+1u, sizeof(*w));
    if (!v || !w) fail("allocation");
    h = weights_for_shadow(v, w, n);
    transform_tail(v, n, n+1u, &mv);
    transform_tail(w, n, n+1u, &mw);
    for (i = 0u; i <= n; ++i) {
        Nat lhs, rhs, negative, positive;
        if (i > h && v[i].g.used != 0u) fail("coefficient outside support");
        tail_account(v, &mv, h+1u, i, n, &lhs, &rhs);
        tail_account(w, &mw, 0u, i, 0u, &negative, &positive);
        add_scaled(&lhs, (i & 1u) != 0u ? &negative : &positive, 1u, 0u);
        add_scaled(&rhs, (i & 1u) != 0u ? &positive : &negative, 1u, 0u);
        if (compare(&lhs, &rhs) != 1u) fail("shadow inequality");
        if (detail) {
            (void)printf("V %u %u ", id, i);
            show_hex(&v[i].g);
            (void)putchar(' ');
            show_hex(&w[i].g);
            (void)putchar(' ');
            show_hex(&rhs);
            (void)putchar('\n');
        }
    }
    free(v);
    free(w);
    (void)printf("H %u %u %u\n", id, n, h);
    return n+1u;
}

/* Compact signed certificates. The seed contains r and t.
 * Start with K_r(0) = 3^r binomial(n,r). At step i the recurrence is
 * 3(n-i) K_r(i+1) = (3n-4r-2i) K_r(i) - i K_r(i-1).
 * Only the initial positive segment i=0..t is requested.
 */
static void seed_terms(Cell *v, unsigned n, unsigned r, unsigned t)
{
    unsigned i;
    append(&v[0].g, 1u);
    for (i = 1u; i <= r; ++i) {
        Nat b;
        b.used = 0u;
        add_scaled(&b, &v[0].g, 3u*(n+1u-i), 0u);
        divide_small(&b, i);
        v[0].g = b;
    }
    for (i = 0u; i < t; ++i) {
        Nat *b = &v[i+1u].g;
        if (3u*n <= 4u*r+2u*i) fail("seed sign");
        add_scaled(b, &v[i].g, 3u*n-4u*r-2u*i, 0u);
        if (i != 0u) {
            Nat c;
            c.used = 0u;
            add_scaled(&c, &v[i-1u].g, i, 0u);
            take_scaled(b, &c, 1u);
        }
        divide_small(b, 3u);
        divide_small(b, n-i);
        if (b->used == 0u) fail("seed root");
    }
}

/* Rebuild |g[i]| = |d-i| times the square of the transform.
 * The check below still enforces every dual inequality independently.
 */
static void seeded(Cell *v, unsigned n, unsigned d)
{
    unsigned r = small(d-1u), t = small(n), i;
    Nat mass;
    seed_terms(v, n, r, t);
    transform_tail(v, n, n+1u, &mass);
    for (i = 0u; i <= n; ++i) {
        Nat square;
        Nat *a = &v[i].pos, *b = &v[i].neg;
        unsigned factor = i < d ? d-i : i-d;
        if (compare(a, b) == 0u) {
            a = &v[i].neg;
            b = &v[i].pos;
        }
        take_scaled(a, b, 1u);
        square.used = v[i].g.used = 0u;
        add_product(&square, a, a);
        add_scaled(&v[i].g, &square, factor, 0u);
        a->used = b->used = 0u;
    }
}

static unsigned dual(unsigned id, int trace, int full, int seed)
{
    unsigned n = small(MAX_N);
    unsigned d = small(n);
    unsigned bad = small(n);
    unsigned i;
    Cell *r;
    Nat lhs, rhs, origin, minimum, mass;
    unsigned width = full ? n+1u : d;
    int tight = 0;
    if (n == 0u || d == 0u || bad == 0u) fail("empty or unsupported bound");
    r = (Cell *)calloc(width, sizeof(*r));
    if (!r) fail("allocation");
    if (seed) seeded(r, n, d);
    else for (i = 0; i < width; ++i) read_nat(&r[i].g);
    read_nat(&origin);
    read_nat(&minimum);
    if (full) transform_tail(r, n, d, &mass);
    else initial(r, n, d);
    for (i = 0; i <= n; ++i) {
        uint64_t cmp;
        if (full) tail_account(r, &mass, d, i, n-bad, &lhs, &rhs);
        else account(r, d, i, n-bad, &lhs, &rhs);
        cmp = compare(&lhs, &rhs);
        if (cmp == 2u || (i == 0u && cmp != 0u)) fail("dual inequality");
        if (trace) {
            (void)printf("R %u %u ", id, i);
            show_hex(&lhs);
            (void)putchar(' ');
            show_hex(&rhs);
            (void)putchar('\n');
        }
        take_scaled(&rhs, &lhs, 1u);
        if (i == 0u) {
            if (compare(&rhs, &origin) != 1u) fail("origin slack");
        } else {
            cmp = compare(&rhs, &minimum);
            if (cmp == 0u) fail("other slack below minimum");
            if (cmp == 1u) tight = 1;
        }
        if (!full && i < n) replace_site(r, d);
    }
    if (!tight) fail("minimum not attained");
    free(r);
    (void)printf("D %u %u %u %u\n", id, n, d, bad-1u);
    return n+1u;
}

/* Integer bin side 141/200. For g = 6 or 10, a g-bin gap separates checks.
 * We compare against 999/1000 for spacing and radius+1/1000 for range.
 * Both relax the layout tolerances used for this application.
 */
static unsigned tile(unsigned m, unsigned g)
{
    unsigned x, y, p = m+g, leftover = 0u;
    unsigned h = m > g ? m-g : 0u;
    for (x = 0; x < p; ++x) {
        for (y = 0; y < p; ++y) {
            int a = x < m && y < m;
            int b = x >= g && y >= g && !a;
            if (!a && !b) ++leftover;
        }
    }
    if (leftover + 2u*m*m != p*p + h*h || leftover > 2u*g*g)
        fail("mask area");
    return leftover;
}

static void geometry(void)
{
    unsigned n = small(MAX_N);
    unsigned d = small(n);
    unsigned layers = small(2u);
    unsigned g = layers == 1u ? 6u : 10u;
    unsigned radius = layers == 1u ? 4u : 7u;
    unsigned m = 0u, a, p, left, side, k;
    uint64_t scale;
    if (d == 0u || layers == 0u) fail("geometry domain");
    if (2u*705u*705u >= 999u*999u || 705u*g < 1000u*radius+1u)
        fail("bin separation");
    a = (d-1u)/layers;
    while ((m+1u)*(m+1u) <= a) ++m;
    if (a >= 4u*g*g && m < g+a/(4u*g)) m = g+a/(4u*g);
    for (side = m; layers*side*side >= d; side -= 2u*g) {
        if (side < 2u*g || 4u*layers*g*(side-g) >= d) fail("uncorrectable shell");
    }
    p = m+g;
    left = tile(m, g);
    k = (unsigned)((uint64_t)n*left/(p*p));
    scale = 32u*(uint64_t)layers*layers*g*g*g*g;
    if ((uint64_t)k*d*d > scale*n) fail("tradeoff");
    (void)printf("B %u %u %u %u %u %u %u %u %" PRIu64 "\n",
                 n, d, layers, g, m, p, left, k, scale);
}

/* Use the enlarged space twice. At n <= 1000 and w <= 2000,
 * demand <= 16000004000 and budget <= 8000004002. All arithmetic
 * here fits uint64_t, including budget times the upper rounding. */
static unsigned two_counts(unsigned n, uint64_t w)
{
    uint64_t u = w-1u;
    uint64_t demand = 2u*(u*(2u*w)+2u)*n;
    uint64_t budget = u*w*w + (w+1u)*2u;
    uint64_t high = (demand+budget-1u)/budget;
    if (high == 0u || high > n) fail("two counts");
    if (budget*high < demand || (high-1u)*budget >= demand) fail("rank rounding");
    return (unsigned)high;
}

/* Return the largest k admitted by the incidence count. In binary
 * mode, check weight counts X and Z sites separately, including both
 * components of a Y. This agrees with ordinary weight for CSS checks.
 * For d >= 3, the loss from elementary degeneracy costs at most two
 * contacts for each one-site pivot in the dual counting argument.
 */
static void incidence(void)
{
    unsigned n = small(MAX_N);
    unsigned d = small(n);
    unsigned w = small(2u*MAX_N);
    unsigned c = small(2u);
    unsigned rank = 0u, wt, demand, budget, tight;
    if (d == 0u || w == 0u || c == 0u) fail("incidence domain");
    wt = w < 2u ? 2u : w;
    if (d >= 2u) rank = (2u*n+wt-1u)/wt;
    if (d >= 3u) {
        if (wt < 4u) wt = 4u;
        demand = 2u*(c+1u)*n;
        budget = c*wt+1u;
        tight = (demand+budget-1u)/budget;
        if (budget*tight < demand || (tight-1u)*budget >= demand) fail("rounding");
        if (rank < tight) rank = tight;
    }
    /* The binary bound counts a Y twice. Here wt <= 2000, so
     * demand+budget-1 <= 11997999. Check both sides of the ceiling. */
    if (c == 1u && d >= 4u) {
        demand = 2u*(2u*wt-1u)*n;
        budget = wt*wt;
        tight = (demand+budget-1u)/budget;
        if (budget*tight < demand || (tight-1u)*budget >= demand) fail("binary rounding");
        if (rank < tight) rank = tight;
    }
    if (c == 1u && d >= 5u) {
        tight = two_counts(n, wt);
        if (rank < tight) rank = tight;
    }
    if (c == 1u && d >= 5u && wt >= 5u) {
        demand = 4u*wt*n;
        budget = wt*wt+1u;
        tight = (demand+budget-1u)/budget;
        if (budget*tight < demand || (tight-1u)*budget >= demand) fail("fourth radius");
        if (rank < tight) rank = tight;
    }
    if (c == 1u && d >= 5u && wt == 4u) {
        tight = (12u*n+12u)/13u;
        if (n-tight != n/13u) fail("basis bound");
        if (rank < tight) rank = tight;
    }
    if (rank > n) fail("rank");
    (void)printf("I %u %u %u %u %u %u\n", n, d, w, c, rank, n-rank);
}

/* Euler data are counts. The topology and the incidence hypotheses
 * are separate obligations for the complex under consideration.
 */
static void euler(void)
{
    uint64_t v = magnitude(1000000000u, 0);
    uint64_t e = magnitude(1000000000u, 0);
    uint64_t f = magnitude(1000000000u, 0);
    uint64_t genus = magnitude(1000000000u, 0);
    uint64_t boundaries = magnitude(1000000000u, 0);
    uint64_t bx = magnitude(2000000000u, 0);
    uint64_t bz = magnitude(2000000000u, 0);
    if (v+f+2u*genus+boundaries != e+2u) fail("Euler data");
    if (2u*e > 4u*v+bx || 2u*e > 4u*f+bz) fail("incidence");
    if (8u*genus+4u*boundaries > 8u+bx+bz) fail("Euler conclusion");
    (void)printf("E %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", genus, boundaries,
                 (8u+bx+bz-4u*boundaries)/8u);
}

static void torus(void)
{
    uint64_t a = magnitude(1000000000u, 1);
    uint64_t b = magnitude(1000000000u, 1);
    uint64_t diff = a < b ? b-a : a-b;
    uint64_t n = 2u*(a*a+b*b);
    uint64_t d = a+b;
    if (d == 0u || d*d+diff*diff != n) fail("period");
    (void)printf("T %" PRIu64 " 2 %" PRIu64 " %" PRIu64 "\n", n, d, 2u*diff*diff);
}

/* Fixed 20-2-5-b example. Low 20 bits hold X, next 20 bits hold Z.
 * Every nonidentity single-site component contributes one to weight.
 */
static const uint64_t stabilizers[18] = {
    UINT64_C(0x0182100000),
    UINT64_C(0x0000021003),
    UINT64_C(0x0104200400),
    UINT64_C(0x0200400801),
    UINT64_C(0x000008200c),
    UINT64_C(0x0608800000),
    UINT64_C(0x0000004418),
    UINT64_C(0x0c11000000),
    UINT64_C(0x0000008830),
    UINT64_C(0x1822000000),
    UINT64_C(0x0000011060),
    UINT64_C(0x0000024180),
    UINT64_C(0x6010200000),
    UINT64_C(0x0000048300),
    UINT64_C(0xc020400000),
    UINT64_C(0x2008102080),
    UINT64_C(0x1004090200),
    UINT64_C(0x8040800440)
};
static const uint64_t logical = UINT64_C(0x0000046104);

static unsigned pop(uint64_t a)
{
    unsigned n = 0;
    while (a != 0u) {
        a &= a-1u;
        ++n;
    }
    return n;
}

static unsigned pauli_weight(uint64_t w)
{
    return pop((w | (w >> 20)) & UINT64_C(0xfffff));
}

static int central(uint64_t w)
{
    unsigned i;
    uint64_t flip = (w >> 20) | ((w & UINT64_C(0xfffff)) << 20);
    for (i = 0; i < 18u; ++i) {
        if ((pop(flip & stabilizers[i]) & 1u) != 0u) return 0;
    }
    return 1;
}

static uint64_t reduce(uint64_t w, const uint64_t *basis)
{
    unsigned j;
    for (j = 40; j != 0u; --j) {
        if (((w >> (j-1u)) & 1u) != 0u) w ^= basis[j-1u];
    }
    return w;
}

static uint64_t exhaust(const uint64_t *basis, unsigned q, unsigned left, uint64_t word)
{
    unsigned i;
    uint64_t tested = 0u;
    if (left == 0u) {
        if (central(word) && reduce(word, basis) != 0u) fail("lighter logical");
        return 1u;
    }
    for (i = q; i+left <= 20u; ++i) {
        uint64_t x = UINT64_C(1) << i;
        uint64_t z = x << 20;
        tested += exhaust(basis, i+1u, left-1u, word | x);
        tested += exhaust(basis, i+1u, left-1u, word | z);
        tested += exhaust(basis, i+1u, left-1u, word | x | z);
    }
    return tested;
}

static void boundary(void)
{
    uint64_t basis[40] = {0u};
    unsigned i, j;
    uint64_t tested = 0u;
    for (i = 0; i < 18u; ++i) {
        uint64_t row = stabilizers[i];
        uint64_t w = reduce(row, basis);
        if ((row >> 40) != 0u || !central(row) || pauli_weight(row) > 4u || w == 0u)
            fail("invalid generator");
        j = 0u;
        while ((w >> j) > 1u) ++j;
        basis[j] = w;
    }
    if ((logical >> 40) != 0u || !central(logical) || reduce(logical, basis) == 0u ||
        pauli_weight(logical) != 5u) fail("upper witness");
    for (i = 1u; i < 5u; ++i) tested += exhaust(basis, 0u, i, 0u);
    if (tested != 424995u) fail("exhaustion count");
    (void)printf("P 20 2 5 18 %" PRIu64 " 50 40\n", tested);
}

/* Four independent centralizing generators extend the stabilizer basis.
 * In block j, six low coefficients enumerate all lane indices. The other
 * coefficients follow reflected binary order. A transition changes one
 * generator, hence a coordinate plane stays fixed or is complemented.
 */
static const uint64_t extra[4] = {
    UINT64_C(0xe764001001), UINT64_C(0x75600c0002),
    UINT64_C(0x100401c008), UINT64_C(0x4020018010)
};

static uint64_t checked_plane_step(uint64_t s, uint64_t command)
{
    return checked_step(s, command, 0u, s);
}

#ifdef USE_EXTERNAL_POP
extern uint64_t checked_pop(uint64_t a);
#else
static uint64_t checked_pop(uint64_t a)
{
    uint64_t mask = UINT64_C(0x3333333333333333);
    uint64_t b = a - ((a >> 1) & UINT64_C(0x5555555555555555));
    uint64_t c = (b & mask) + ((b >> 2) & mask);
    uint64_t d = (c + (c >> 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (d*UINT64_C(0x0101010101010101)) >> 56;
}
#endif

static uint64_t generator(unsigned i)
{
    return i < 18u ? stabilizers[i] : extra[i-18u];
}

static void histogram(const uint64_t *planes, uint64_t *counts)
{
    uint64_t sum[5] = {0u};
    unsigned q, j;
    for (q = 0u; q < 20u; ++q) {
        uint64_t carry = planes[q] | planes[q+20u];
        for (j = 0u; j < 5u; ++j) {
            uint64_t bit = sum[j];
            sum[j] ^= carry;
            carry &= bit;
        }
        if (carry != 0u) fail("weight overflow");
    }
    for (q = 0u; q <= 20u; ++q) {
        uint64_t match = UINT64_MAX;
        for (j = 0u; j < 5u; ++j)
            match &= ((q >> j) & 1u) != 0u ? sum[j] : ~sum[j];
        counts[q] += checked_pop(match);
    }
}

static void enumerate(unsigned rank, uint64_t *counts)
{
    uint64_t planes[40] = {0u};
    uint64_t total = 0u;
    unsigned q, i;
    uint32_t step;
    if (rank != 18u && rank != 22u) fail("coset dimension");
    for (i = 0u; i < 64u; ++i) {
        uint64_t w = 0u;
        for (q = 0u; q < 6u; ++q) {
            if (((i >> q) & 1u) != 0u) w ^= generator(q);
        }
        for (q = 0u; q < 40u; ++q) planes[q] |= ((w >> q) & 1u) << i;
    }
    histogram(planes, counts);
    for (step = 1u; step < (UINT32_C(1) << (rank-6u)); ++step) {
        uint64_t w;
        unsigned r = 0;
        while (((step >> r) & 1u) == 0u) ++r;
        w = generator(r+6u);
        for (q = 0u; q < 40u; ++q)
            planes[q] = checked_plane_step(planes[q], (w >> q) & 1u);
        histogram(planes, counts);
    }
    for (q = 0u; q <= 20u; ++q) total += counts[q];
    if (total != (UINT64_C(1) << rank) || counts[0] != 1u) fail("histogram size");
}

static void spectrum(void)
{
    uint64_t basis[40] = {0u}, a[21] = {0u}, b[21] = {0u};
    unsigned i, j;
    for (i = 0u; i < 22u; ++i) {
        uint64_t s = generator(i);
        uint64_t t = reduce(s, basis);
        if ((s >> 40) != 0u || !central(s) || t == 0u) fail("centralizer basis");
        j = 0u;
        while ((t >> j) > 1u) ++j;
        basis[j] = t;
    }
    enumerate(18u, a);
    enumerate(22u, b);
    for (i = 0u; i <= 20u; ++i) {
        if (b[i] < a[i] || (i < 5u && a[i] != b[i]) || (i == 5u && a[i] == b[i]))
            fail("weight spectrum");
        (void)printf("W %u %" PRIu64 " %" PRIu64 "\n", i, a[i], b[i]);
    }
}

int main(int argc, char **argv)
{
    unsigned count, i;
    uint64_t rows = 0u;
    int trace, is_dual, full, seed;
    if (argc != 2) fail("expected step, dual, trace, tail, inspect, seed, seed-rows, shadow, shadow-rows, geometry, incidence, euler, torus, spectrum or boundary");
    seed = strcmp(argv[1], "seed") == 0 || strcmp(argv[1], "seed-rows") == 0;
    full = seed || strcmp(argv[1], "tail") == 0 || strcmp(argv[1], "inspect") == 0;
    trace = strcmp(argv[1], "seed-rows") == 0 || strcmp(argv[1], "trace") == 0 || strcmp(argv[1], "inspect") == 0;
    is_dual = full || trace || strcmp(argv[1], "dual") == 0;
    if (strcmp(argv[1], "boundary") == 0) {
        boundary();
        count = 1u;
    } else if (strcmp(argv[1], "spectrum") == 0) {
        spectrum();
        count = 1u;
    } else {
        count = small(MAX_RECORDS);
        if (count == 0u) fail("empty stream");
        for (i = 0; i < count; ++i) {
            if (is_dual) rows += dual(i, trace, full, seed);
            else if (strcmp(argv[1], "shadow") == 0) rows += shadow(i, 0);
            else if (strcmp(argv[1], "shadow-rows") == 0) rows += shadow(i, 1);
            else if (strcmp(argv[1], "step") == 0) single_step();
            else if (strcmp(argv[1], "incidence") == 0) incidence();
            else if (strcmp(argv[1], "geometry") == 0) geometry();
            else if (strcmp(argv[1], "euler") == 0) euler();
            else if (strcmp(argv[1], "torus") == 0) torus();
            else fail("unknown operation");
        }
        if (first_byte() != EOF) fail("surplus input");
    }
    (void)printf("OK %u %" PRIu64 "\n", count, rows);
    if (fflush(stdout) != 0 || ferror(stdout)) fail("output error");
    return EXIT_SUCCESS;
}
