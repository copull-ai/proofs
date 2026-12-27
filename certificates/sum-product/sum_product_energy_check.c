/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi (Copull) | https://copull.ai */
/* Zero-axiom Lean 4.36.0 proofs: https://github.com/copull-ai/proofs */
/* Exact integer check of Solymosi's energy and sum-product bounds on explicit finite sets.
 *
 *   usage: sum_product_energy_check        (no arguments; prints one line per set)
 *
 * For a set A of n positive integers, S = A+A, P = A.A and E = #{(x,y,z,w) : xy = zw} the program
 * computes |S|, |P| and E by sorting all n^2 sums and products, and checks
 *   (1)  n^4 <= |P| E
 *   (2)  harmDen E <= harmDen n^2 + harmNum |S| (|S|-1)     harmNum/harmDen = 1/2 + ... + 1/n
 *   (3)  n^4 <= |P| (n^2 + log2(n) |S| (|S|-1))
 *   (4)  n^4 <= (1 + log2(n)) max(|S|,|P|)^3
 * (2) is checked with the recursive pair of the Lean file (harmDen = n!) and with the reduced
 * fraction.  For n <= 24 the energy is recounted from the definition by rays, and every level set
 * is checked: 2 (T+1) #{points below the diagonal on a ray of >= T points} <= |S| (|S|-1).
 *
 * These are finite checks of a theorem that is proved in Lean for all sets; they are not a proof.
 * Integers only: elements have 17 limbs of 32 bits, harmonic numbers 80 limbs.
 * Exit status 0: all checks and all planted rejections as expected.  1: otherwise.  2: memory. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NMAX 256
#define EL 17      /* 544 bits: products of elements below 2^256 */
#define BL 80      /* 2560 bits: 256! has 1684 bits, the reduced denominator fewer than 400 */
#define RAYMAX 24

typedef struct { uint32_t d[EL]; } num;
typedef struct { uint32_t d[BL]; } big;
typedef struct { num a[NMAX]; size_t n; } set;
typedef struct { big num, den; } frac;
typedef struct { uint64_t energy, sums, products; frac harm; } claim;
typedef enum { OK = 0, BAD_SIZE, BAD_ZERO, BAD_REPEAT, BAD_SUMS, BAD_PRODUCTS, BAD_ENERGY,
               BAD_HARMONIC, BAD_CAUCHY, BAD_BOUND, BAD_LOG, BAD_POWER, BAD_RAYS } verdict;

static void stop(const char *why) {
    fprintf(stderr, "sum_product_energy_check: %s\n", why);
    exit(2);
}

/* ---------- elements ---------- */

static num num_of(uint64_t v) {
    num r;
    memset(&r, 0, sizeof r);
    r.d[0] = (uint32_t)(v & 0xFFFFFFFFu);
    r.d[1] = (uint32_t)(v >> 32);
    return r;
}

static int num_cmp(const void *x, const void *y) {
    const num *a = (const num *)x, *b = (const num *)y;
    int i;
    for (i = EL - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    }
    return 0;
}

static num num_add(const num *a, const num *b) {
    num r;
    uint64_t c = 0u;
    int i;
    for (i = 0; i < EL; ++i) {
        c += (uint64_t)a->d[i] + b->d[i];
        r.d[i] = (uint32_t)(c & 0xFFFFFFFFu);
        c >>= 32;
    }
    if (c != 0u) stop("element capacity exceeded in a sum");
    return r;
}

static int num_len(const num *a) {
    int n = EL;
    while (n > 0 && a->d[n - 1] == 0u) --n;
    return n;
}

static num num_mul(const num *a, const num *b) {
    num r;
    int i, j, la = num_len(a), lb = num_len(b);
    memset(&r, 0, sizeof r);
    if (la + lb > EL) stop("element capacity exceeded in a product");
    for (i = 0; i < la; ++i) {
        uint64_t c = 0u;
        for (j = 0; j < lb; ++j) {
            c += (uint64_t)a->d[i] * b->d[j] + r.d[i + j];
            r.d[i + j] = (uint32_t)(c & 0xFFFFFFFFu);
            c >>= 32;
        }
        if (i + lb < EL) r.d[i + lb] = (uint32_t)c;
    }
    return r;
}

/* ---------- harmonic numbers ---------- */

static void big_set(big *r, uint32_t v) {
    memset(r, 0, sizeof *r);
    r->d[0] = v;
}

static int big_cmp(const big *a, const big *b) {
    int i;
    for (i = BL - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    }
    return 0;
}

static void big_add(big *a, const big *b) {
    uint64_t c = 0u;
    int i;
    for (i = 0; i < BL; ++i) {
        c += (uint64_t)a->d[i] + b->d[i];
        a->d[i] = (uint32_t)(c & 0xFFFFFFFFu);
        c >>= 32;
    }
    if (c != 0u) stop("harmonic capacity exceeded in a sum");
}

/* a - b for a >= b */
static void big_sub(big *a, const big *b) {
    uint64_t w = 0u;
    int i;
    for (i = 0; i < BL; ++i) {
        uint64_t t = (uint64_t)a->d[i] - b->d[i] - w;
        a->d[i] = (uint32_t)(t & 0xFFFFFFFFu);
        w = (t >> 32) != 0u ? 1u : 0u;
    }
    if (w != 0u) stop("negative difference");
}

static void big_mul(big *a, uint32_t m) {
    uint64_t c = 0u;
    int i;
    for (i = 0; i < BL; ++i) {
        c += (uint64_t)a->d[i] * m;
        a->d[i] = (uint32_t)(c & 0xFFFFFFFFu);
        c >>= 32;
    }
    if (c != 0u) stop("harmonic capacity exceeded in a product");
}

/* multiplication by v < 2^48 as (v mod 2^16) + 2^16 (v div 2^16) */
static void big_scale(big *a, uint64_t v) {
    big low = *a;
    big_mul(&low, (uint32_t)(v & 0xFFFFu));
    big_mul(a, 65536u);
    big_mul(a, (uint32_t)(v >> 16));
    big_add(a, &low);
}

static uint32_t big_divmod(big *a, uint32_t m) {
    uint64_t r = 0u;
    int i;
    for (i = BL - 1; i >= 0; --i) {
        r = (r << 32) | a->d[i];
        a->d[i] = (uint32_t)(r / m);
        r %= m;
    }
    return (uint32_t)r;
}

static void big_full_mul(big *r, const big *a, const big *b) {
    int i;
    memset(r, 0, sizeof *r);
    for (i = BL - 1; i >= 0; --i) {
        big t = *a;
        big_mul(r, 65536u);
        big_mul(r, 65536u);
        big_mul(&t, b->d[i]);
        big_add(r, &t);
    }
}

/* The recursion of the Lean file: harmonic(k) = 1/2 + ... + 1/(k+1) with denominator (k+1)!. */
static frac harmonic(size_t k) {
    frac h;
    size_t t;
    big_set(&h.num, 0u);
    big_set(&h.den, 1u);
    for (t = 0u; t < k; ++t) {
        big_mul(&h.num, (uint32_t)(t + 2u));
        big_add(&h.num, &h.den);
        big_mul(&h.den, (uint32_t)(t + 2u));
    }
    return h;
}

/* The same number in lowest terms.  When num/den is reduced, a common prime of
 * num*m + den and den*m divides m, so only the primes of m have to be removed. */
static frac harmonic_reduced(size_t k) {
    frac h;
    size_t t;
    big_set(&h.num, 0u);
    big_set(&h.den, 1u);
    for (t = 0u; t < k; ++t) {
        uint32_t m = (uint32_t)(t + 2u), q;
        big_mul(&h.num, m);
        big_add(&h.num, &h.den);
        big_mul(&h.den, m);
        for (q = 2u; q <= m; ++q) {
            if (m % q != 0u) continue;
            while (m % q == 0u) m /= q;
            for (;;) {
                big x = h.num, y = h.den;
                if (big_divmod(&x, q) != 0u || big_divmod(&y, q) != 0u) break;
                h.num = x;
                h.den = y;
            }
        }
    }
    return h;
}

/* ---------- counting ---------- */

static uint64_t log2_floor(uint64_t n) {
    uint64_t k = 0u;
    while (n > 1u) { n >>= 1; ++k; }
    return k;
}

/* Sorts v and returns the number of distinct values; *squares gets the sum of r^2 over the
 * multiplicities r. */
static uint64_t runs(num *v, size_t len, uint64_t *squares) {
    size_t i = 0u;
    uint64_t distinct = 0u;
    *squares = 0u;
    qsort(v, len, sizeof *v, num_cmp);
    while (i < len) {
        size_t j = i + 1u;
        while (j < len && num_cmp(&v[i], &v[j]) == 0) ++j;
        *squares += (uint64_t)(j - i) * (uint64_t)(j - i);
        ++distinct;
        i = j;
    }
    return distinct;
}

static claim measure(const set *s, num *work) {
    claim c;
    uint64_t unused;
    size_t i, j, n = s->n;
    for (i = 0u; i < n; ++i)
        for (j = 0u; j < n; ++j) work[i * n + j] = num_add(&s->a[i], &s->a[j]);
    c.sums = runs(work, n * n, &unused);
    for (i = 0u; i < n; ++i)
        for (j = 0u; j < n; ++j) work[i * n + j] = num_mul(&s->a[i], &s->a[j]);
    c.products = runs(work, n * n, &c.energy);
    c.harm = harmonic_reduced(n > 0u ? n - 1u : 0u);
    return c;
}

/* ---------- the inequalities ---------- */

/* left = den E, right = den square + num pairs */
static void energy_sides(const frac *h, uint64_t e, uint64_t square, uint64_t pairs,
                         big *left, big *right) {
    big t = h->num;
    *left = h->den;
    *right = h->den;
    big_scale(left, e);
    big_scale(right, square);
    big_scale(&t, pairs);
    big_add(right, &t);
}

static int energy_bound(const frac *h, uint64_t e, uint64_t square, uint64_t pairs) {
    big l, r;
    energy_sides(h, e, square, pairs, &l, &r);
    return big_cmp(&l, &r) <= 0;
}

/* largest k with k right <= 1000 left */
static unsigned permille(const claim *c, size_t n) {
    big l, r, acc;
    unsigned k = 0u;
    energy_sides(&c->harm, c->energy, (uint64_t)n * n, c->sums * (c->sums - 1u), &l, &r);
    big_mul(&l, 1000u);
    acc = r;
    while (k < 1001u && big_cmp(&acc, &l) <= 0) { big_add(&acc, &r); ++k; }
    return k;
}

static int same_fraction(const frac *a, const frac *b) {
    big x, y;
    big_full_mul(&x, &b->num, &a->den);
    big_full_mul(&y, &b->den, &a->num);
    return big_cmp(&x, &y) == 0;
}

/* Recount by rays from the definition: hits(p) = #{q : p.2 q.1 = q.2 p.1}. */
static verdict check_rays(const set *s, const claim *c) {
    static const uint64_t two = 2u;
    uint64_t hits[RAYMAX * RAYMAX], total = 0u;
    size_t n = s->n, p, q, t;
    for (p = 0u; p < n * n; ++p) {
        hits[p] = 0u;
        for (q = 0u; q < n * n; ++q) {
            num l = num_mul(&s->a[p % n], &s->a[q / n]);
            num r = num_mul(&s->a[q % n], &s->a[p / n]);
            if (num_cmp(&l, &r) == 0) ++hits[p];
        }
        total += hits[p];
    }
    if (total != c->energy) return BAD_RAYS;
    for (t = 0u; t <= n; ++t) {
        uint64_t rich = 0u;
        for (p = 0u; p < n * n; ++p)
            if (num_cmp(&s->a[p % n], &s->a[p / n]) < 0 && hits[p] >= t) ++rich;
        if (two * (t + 1u) * rich > c->sums * (c->sums - 1u)) return BAD_RAYS;
        if (t == n && rich != 0u) return BAD_RAYS;   /* below the diagonal hits <= n - 1 */
    }
    return OK;
}

static verdict check_set(const set *s, num *work) {
    size_t i;
    if (s->n == 0u || s->n > NMAX) return BAD_SIZE;
    for (i = 0u; i < s->n; ++i) {
        if (num_len(&s->a[i]) == 0) return BAD_ZERO;
        work[i] = s->a[i];
    }
    qsort(work, s->n, sizeof *work, num_cmp);
    for (i = 1u; i < s->n; ++i)
        if (num_cmp(&work[i - 1u], &work[i]) == 0) return BAD_REPEAT;
    return OK;
}

/* Recomputes everything from the set; a claim is accepted only when it agrees and the bounds hold. */
static verdict check_claim(const set *s, const claim *c, num *work) {
    verdict v = check_set(s, work);
    claim m;
    frac full;
    uint64_t n2, n4, pairs, log, top;
    if (v != OK) return v;
    m = measure(s, work);
    if (m.sums != c->sums) return BAD_SUMS;
    if (m.products != c->products) return BAD_PRODUCTS;
    if (m.energy != c->energy) return BAD_ENERGY;
    full = harmonic(s->n - 1u);
    if (big_cmp(&m.harm.num, &c->harm.num) != 0 || big_cmp(&m.harm.den, &c->harm.den) != 0 ||
        !same_fraction(&full, &c->harm)) return BAD_HARMONIC;
    n2 = (uint64_t)s->n * s->n;
    n4 = n2 * n2;
    pairs = c->sums * (c->sums - 1u);
    log = log2_floor((uint64_t)s->n);
    top = c->sums > c->products ? c->sums : c->products;
    if (n4 > c->products * c->energy) return BAD_CAUCHY;
    if (!energy_bound(&full, c->energy, n2, pairs) ||
        !energy_bound(&c->harm, c->energy, n2, pairs)) return BAD_BOUND;
    if (n4 > c->products * (n2 + log * pairs)) return BAD_LOG;
    if (n4 > (1u + log) * top * top * top) return BAD_POWER;
    return s->n <= RAYMAX ? check_rays(s, c) : OK;
}

/* ---------- families ---------- */

typedef enum { AP, GP, PRIMES, SIDON, GRID, FAMILIES } family;

static int is_prime(uint64_t v) {
    uint64_t q;
    if (v < 2u) return 0;
    for (q = 2u; q * q <= v; ++q)
        if (v % q == 0u) return 0;
    return 1;
}

static void build(set *s, family f, size_t n) {
    static const uint64_t erdos_turan = 257u;   /* prime >= NMAX */
    uint64_t next = 2u;
    size_t i, side = 1u;
    while (side * side < n) ++side;
    memset(s, 0, sizeof *s);
    s->n = n;
    for (i = 0u; i < n; ++i) {
        uint64_t k = (uint64_t)i;
        if (f == AP) s->a[i] = num_of(k + 1u);
        else if (f == GP) s->a[i].d[i / 32u] = (uint32_t)1u << (i % 32u);
        else if (f == PRIMES) {
            while (!is_prime(next)) ++next;
            s->a[i] = num_of(next++);
        } else if (f == SIDON) {
            s->a[i] = num_of(2u * erdos_turan * k + (k * k) % erdos_turan + 1u);
        } else {                                /* 2^x 3^y in a square of exponents */
            uint64_t v = (uint64_t)1u << (i % side);
            size_t y;
            for (y = 0u; y < i / side; ++y) v *= 3u;
            s->a[i] = num_of(v);
        }
    }
}

static int run_families(num *work) {
    static const char *const name[FAMILIES] = { "AP", "GP", "primes", "Sidon", "grid" };
    static const size_t size[] = { 1u, 2u, 3u, 4u, 5u, 8u, 13u, 16u, 24u, 32u, 64u, 100u, 128u,
                                   255u, 256u };
    int bad = 0, f;
    size_t k;
    puts("family       n      |A+A|     |A.A|       energy  bound used (permille)  verdict");
    for (f = 0; f < FAMILIES; ++f) {
        for (k = 0u; k < sizeof size / sizeof size[0]; ++k) {
            set s;
            claim c;
            verdict v;
            uint64_t n = (uint64_t)size[k];
            build(&s, (family)f, size[k]);
            c = measure(&s, work);
            v = check_claim(&s, &c, work);
            if (f == SIDON && c.sums != n * (n + 1u) / 2u) v = BAD_SUMS;
            printf("%-8s %5lu %10lu %9lu %12lu %22u  %s\n", name[f], (unsigned long)n,
                   (unsigned long)c.sums, (unsigned long)c.products, (unsigned long)c.energy,
                   permille(&c, size[k]), v == OK ? "ok" : "FAIL");
            if (v != OK) { printf("  reason %d\n", (int)v); ++bad; }
        }
    }
    return bad;
}

/* ---------- values proved in the Lean file ---------- */

static int expect(const char *what, int ok) {
    printf("  %-58s %s\n", what, ok ? "ok" : "FAIL");
    return ok ? 0 : 1;
}

static int lean_vector(const char *what, family f, uint64_t e, uint64_t sums, uint64_t products,
                       uint32_t slack, num *work) {
    set s;
    claim c;
    frac h = harmonic(7u);
    big l, r, want;
    build(&s, f, 8u);
    c = measure(&s, work);
    energy_sides(&h, c.energy, 64u, c.sums * (c.sums - 1u), &l, &r);
    if (big_cmp(&l, &r) > 0) return expect(what, 0);
    big_sub(&r, &l);
    big_set(&want, slack);
    return expect(what, c.energy == e && c.sums == sums && c.products == products &&
                  big_cmp(&r, &want) == 0);
}

/* ---------- planted errors ---------- */

static int reject_sets(num *work) {
    set s;
    claim c;
    int bad = 0;
    build(&s, AP, 8u);
    c = measure(&s, work);
    bad += expect("control: the unmodified claim is accepted", check_claim(&s, &c, work) == OK);
    s.a[7] = s.a[2];
    bad += expect("repeated element", check_claim(&s, &c, work) == BAD_REPEAT);
    s.a[7] = num_of(0u);
    bad += expect("zero element", check_claim(&s, &c, work) == BAD_ZERO);
    s.a[7] = num_of(9u);
    bad += expect("claim for another set", check_claim(&s, &c, work) == BAD_SUMS);
    s.n = 0u;
    bad += expect("empty set (outside the range of the checker)", check_claim(&s, &c, work) == BAD_SIZE);
    s.n = NMAX + 1u;
    bad += expect("too many elements", check_claim(&s, &c, work) == BAD_SIZE);
    return bad;
}

static int reject_claims(num *work) {
    set s;
    claim good, c;
    big one;
    int bad = 0;
    build(&s, GRID, 16u);
    good = measure(&s, work);
    big_set(&one, 1u);
    c = good; c.energy += 1u;
    bad += expect("energy raised by one", check_claim(&s, &c, work) == BAD_ENERGY);
    c = good; c.energy -= 1u;
    bad += expect("energy lowered by one", check_claim(&s, &c, work) == BAD_ENERGY);
    c = good; c.sums -= 1u;
    bad += expect("sum set one too small", check_claim(&s, &c, work) == BAD_SUMS);
    c = good; c.products += 1u;
    bad += expect("product set one too large", check_claim(&s, &c, work) == BAD_PRODUCTS);
    c = good; big_sub(&c.harm.num, &one);
    bad += expect("harmonic numerator lowered by one", check_claim(&s, &c, work) == BAD_HARMONIC);
    c = good; big_add(&c.harm.den, &one);
    bad += expect("harmonic denominator raised by one", check_claim(&s, &c, work) == BAD_HARMONIC);
    c = good; c.harm = harmonic_reduced(14u);
    bad += expect("harmonic number of n-1", check_claim(&s, &c, work) == BAD_HARMONIC);
    c = good; c.harm = harmonic(15u);
    bad += expect("harmonic fraction not in lowest terms", check_claim(&s, &c, work) == BAD_HARMONIC);
    return bad;
}

/* Weakened statements that are false; the comparison itself has to say so. */
static int reject_statements(num *work) {
    set s;
    claim c;
    frac h0 = harmonic(0u), h1 = harmonic(1u);
    int bad = 0;
    build(&s, AP, 2u);
    c = measure(&s, work);
    bad += expect("{1,2}: true bound holds", energy_bound(&h1, c.energy, 4u, c.sums * (c.sums - 1u)));
    bad += expect("{1,2}: false with H_(n-1)", !energy_bound(&h0, c.energy, 4u, c.sums * (c.sums - 1u)));
    bad += expect("{1,2}: false with |S|(|S|-2)", !energy_bound(&h1, c.energy, 4u, c.sums * (c.sums - 2u)));
    s.a[0] = num_of(0u);
    s.a[1] = num_of(1u);
    c = measure(&s, work);
    bad += expect("{0,1}: false without positivity", !energy_bound(&h1, c.energy, 4u, c.sums * (c.sums - 1u)));
    s.a[0] = num_of(1u);
    c = measure(&s, work);
    bad += expect("[1,1]: false with a repeated element", !energy_bound(&h1, c.energy, 4u, c.sums * (c.sums - 1u)));
    build(&s, AP, 1u);
    c = measure(&s, work);
    bad += expect("{1}: equality", energy_bound(&h0, c.energy, 1u, 0u));
    bad += expect("{1}: false without the term n^2", !energy_bound(&h0, c.energy, 0u, 0u));
    return bad;
}

int main(void) {
    num *work = (num *)malloc((size_t)NMAX * NMAX * sizeof *work);
    int bad;
    if (work == NULL) stop("out of memory");
    bad = run_families(work);
    puts("values proved in the Lean file:");
    bad += lean_vector("AP n=8: E=160 |S|=15 |P|=30 slack=10674720", AP, 160u, 15u, 30u, 10674720u, work);
    bad += lean_vector("GP n=8: E=344 |S|=36 |P|=15 slack=75983040", GP, 344u, 36u, 15u, 75983040u, work);
    puts("planted errors:");
    bad += reject_sets(work);
    bad += reject_claims(work);
    bad += reject_statements(work);
    free(work);
    printf("RESULT %s (failures: %d)\n", bad == 0 ? "PASS" : "FAIL", bad);
    return bad == 0 ? 0 : 1;
}
