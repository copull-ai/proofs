/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Zero-axiom Lean 4.36.0 proofs: https://github.com/copull-ai/proofs */
/* Checker for certificates of large l-rank in class groups of imaginary quadratic fields.
 *
 *   usage: class_group_rank_check CERTIFICATES.txt [FACTORS.txt]
 *
 * Every line  l|r|D|a1,b1,c1|...|ar,br,cr  of CERTIFICATES.txt is accepted only when
 *   1. l is an odd prime and -D is a fundamental discriminant: D = 3 mod 4 with D squarefree, or
 *      D = 4m with m = 1, 2 mod 4 and m squarefree;
 *   2. every (a, b, c) has a > 0, b^2 - 4ac = -D and gcd(a, b, c) = 1;
 *   3. the class of every form is not the principal class and its l-th power is;
 *   4. none of the l^r - 1 products g1^e1 ... gr^er with (e1, ..., er) != 0, 0 <= ei < l, is the
 *      principal class, so that the classes generate a subgroup (Z/l)^r of the class group.
 * Classes are compared through their unique reduced forms (Gauss reduction), products are
 * Dirichlet compositions.
 *
 * Squarefreeness is decided by this program alone when the number is below 2^96: trial division
 * up to the cube root, then the cofactor has at most two prime factors and is squarefree unless
 * it is a perfect square.  A larger number needs a line of FACTORS.txt:
 *      F|m|p1,p2,...,pk        m is the product of the distinct primes p1 < ... < pk
 *      P|p|w|q1,q2,...,qk      p - 1 = q1 ... qk (with multiplicity), w^(p-1) = 1 mod p and
 *                              w^((p-1)/qi) != 1 mod p for every i  (Lucas, Pratt)
 * where a prime below 2^32 is checked by trial division and a larger one must have been proved
 * by an earlier P line.
 *
 * Only integers are used: fixed-capacity numbers of 32-bit limbs, no floating point.
 * Exit status 0: every line accepted.  1: a line rejected.  2: usage, input or capacity. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define NL 96            /* limbs per number: 3072 bits */
#define DMAX_LIMBS 20    /* D below 2^640: every intermediate value stays below 2^3072 */
#define LINE_MAX_LEN 262144
#define MAX_PRIMES 512

typedef struct { uint32_t d[NL]; int n; int neg; } big;
typedef struct { big a, b, c; } form;
typedef struct { big p[MAX_PRIMES]; int n; } primes;

static void stop(const char *why) {
    fprintf(stderr, "class_group_rank_check: %s\n", why);
    exit(2);
}

/* ---------- natural numbers ---------- */

static void big_set(big *r, uint32_t v) {
    memset(r, 0, sizeof *r);
    if (v != 0u) { r->d[0] = v; r->n = 1; }
}

static void trim(big *r) {
    while (r->n > 0 && r->d[r->n - 1] == 0u) r->n--;
    if (r->n == 0) r->neg = 0;
}

static int mag_cmp(const big *a, const big *b) {
    int i;
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (i = a->n - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    }
    return 0;
}

static void mag_add(big *r, const big *a, const big *b) {
    uint64_t carry = 0u;
    int i, n = a->n > b->n ? a->n : b->n;
    big t;
    memset(&t, 0, sizeof t);
    for (i = 0; i < n; ++i) {
        carry += (uint64_t)(i < a->n ? a->d[i] : 0u) + (uint64_t)(i < b->n ? b->d[i] : 0u);
        t.d[i] = (uint32_t)(carry & 0xFFFFFFFFu);
        carry >>= 32;
    }
    if (carry != 0u) {
        if (n >= NL) stop("capacity exceeded in a sum");
        t.d[n++] = (uint32_t)carry;
    }
    t.n = n;
    *r = t;
}

/* a >= b as magnitudes */
static void mag_sub(big *r, const big *a, const big *b) {
    uint64_t borrow = 0u;
    int i;
    big t;
    memset(&t, 0, sizeof t);
    for (i = 0; i < a->n; ++i) {
        const uint64_t x = (uint64_t)a->d[i];
        const uint64_t y = (uint64_t)(i < b->n ? b->d[i] : 0u) + borrow;
        if (x >= y) { t.d[i] = (uint32_t)(x - y); borrow = 0u; }
        else { t.d[i] = (uint32_t)((x + 0x100000000u) - y); borrow = 1u; }
    }
    t.n = a->n;
    trim(&t);
    *r = t;
}

static void mag_mul(big *r, const big *a, const big *b) {
    int i, j;
    big t;
    memset(&t, 0, sizeof t);
    if (a->n == 0 || b->n == 0) { *r = t; return; }
    if (a->n + b->n > NL) stop("capacity exceeded in a product");
    for (i = 0; i < a->n; ++i) {
        uint64_t carry = 0u;
        for (j = 0; j < b->n; ++j) {
            carry += (uint64_t)a->d[i] * (uint64_t)b->d[j] + (uint64_t)t.d[i + j];
            t.d[i + j] = (uint32_t)(carry & 0xFFFFFFFFu);
            carry >>= 32;
        }
        t.d[i + b->n] = (uint32_t)carry;
    }
    t.n = a->n + b->n;
    trim(&t);
    *r = t;
}

/* quotient and remainder of a by a 32-bit number */
static uint32_t mag_divmod_small(big *q, const big *a, uint32_t v) {
    uint64_t rem = 0u;
    int i;
    big t;
    if (v == 0u) stop("division by zero");
    memset(&t, 0, sizeof t);
    for (i = a->n - 1; i >= 0; --i) {
        const uint64_t cur = (rem << 32) | (uint64_t)a->d[i];
        t.d[i] = (uint32_t)(cur / v);
        rem = cur % v;
    }
    t.n = a->n;
    trim(&t);
    if (q != NULL) *q = t;
    return (uint32_t)rem;
}

static unsigned leading_zeros(uint32_t x) {
    unsigned s = 0u;
    while (s < 32u && (x & 0x80000000u) == 0u) { x <<= 1; s++; }
    return s;
}

/* Knuth, algorithm D: a = q b + r with 0 <= r < b, for natural numbers, b != 0 */
static void mag_divmod(big *q, big *r, const big *a, const big *b) {
    uint32_t u[NL + 1], v[NL];
    big qq, rr;
    int i, j;
    const int n = b->n, m = a->n - b->n;
    unsigned s;
    uint64_t carry;
    if (n == 0) stop("division by zero");
    memset(&qq, 0, sizeof qq);
    memset(&rr, 0, sizeof rr);
    if (mag_cmp(a, b) < 0) { rr = *a; rr.neg = 0; *q = qq; *r = rr; return; }
    if (n == 1) {
        const uint32_t rem = mag_divmod_small(&qq, a, b->d[0]);
        big_set(&rr, rem);
        *q = qq; *r = rr;
        return;
    }
    s = leading_zeros(b->d[n - 1]);
    carry = 0u;
    for (i = 0; i < n; ++i) {
        const uint64_t t = ((uint64_t)b->d[i] << s) | carry;
        v[i] = (uint32_t)(t & 0xFFFFFFFFu);
        carry = t >> 32;
    }
    carry = 0u;
    for (i = 0; i < a->n; ++i) {
        const uint64_t t = ((uint64_t)a->d[i] << s) | carry;
        u[i] = (uint32_t)(t & 0xFFFFFFFFu);
        carry = t >> 32;
    }
    u[a->n] = (uint32_t)carry;
    for (j = m; j >= 0; --j) {
        const uint64_t top = ((uint64_t)u[j + n] << 32) | (uint64_t)u[j + n - 1];
        uint64_t qhat = top / v[n - 1], rhat = top % v[n - 1], borrow = 0u, k = 0u;
        while (qhat > 0xFFFFFFFFu || qhat * v[n - 2] > ((rhat << 32) | (uint64_t)u[j + n - 2])) {
            qhat--;
            rhat += v[n - 1];
            if (rhat > 0xFFFFFFFFu) break;
        }
        for (i = 0; i < n; ++i) {
            const uint64_t p = qhat * v[i] + k;
            const uint64_t sub = (p & 0xFFFFFFFFu) + borrow;
            k = p >> 32;
            if ((uint64_t)u[i + j] >= sub) { u[i + j] = (uint32_t)((uint64_t)u[i + j] - sub); borrow = 0u; }
            else { u[i + j] = (uint32_t)(((uint64_t)u[i + j] + 0x100000000u) - sub); borrow = 1u; }
        }
        if ((uint64_t)u[j + n] >= k + borrow) {
            u[j + n] = (uint32_t)((uint64_t)u[j + n] - (k + borrow));
        } else {
            /* qhat was one too large: add the divisor back */
            uint64_t c2 = 0u;
            u[j + n] = (uint32_t)(((uint64_t)u[j + n] + 0x100000000u) - (k + borrow));
            qhat--;
            for (i = 0; i < n; ++i) {
                c2 += (uint64_t)u[i + j] + (uint64_t)v[i];
                u[i + j] = (uint32_t)(c2 & 0xFFFFFFFFu);
                c2 >>= 32;
            }
            u[j + n] = (uint32_t)(((uint64_t)u[j + n] + c2) & 0xFFFFFFFFu);
        }
        qq.d[j] = (uint32_t)qhat;
    }
    qq.n = m + 1;
    trim(&qq);
    for (i = 0; i < n; ++i) {
        const uint64_t t = ((uint64_t)u[i + 1] << 32) | (uint64_t)u[i];
        rr.d[i] = (uint32_t)((t >> s) & 0xFFFFFFFFu);
    }
    rr.n = n;
    trim(&rr);
    *q = qq; *r = rr;
}

/* ---------- integers ---------- */

static int big_cmp(const big *a, const big *b) {
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    return a->neg ? -mag_cmp(a, b) : mag_cmp(a, b);
}

static void big_add(big *r, const big *a, const big *b) {
    big t;
    if (a->neg == b->neg) { mag_add(&t, a, b); t.neg = a->neg; }
    else if (mag_cmp(a, b) >= 0) { mag_sub(&t, a, b); t.neg = a->neg; }
    else { mag_sub(&t, b, a); t.neg = b->neg; }
    trim(&t);
    *r = t;
}

static void big_neg(big *r, const big *a) {
    big t = *a;
    if (t.n > 0) t.neg = !t.neg;
    *r = t;
}

static void big_sub(big *r, const big *a, const big *b) {
    big nb;
    big_neg(&nb, b);
    big_add(r, a, &nb);
}

static void big_mul(big *r, const big *a, const big *b) {
    big t;
    mag_mul(&t, a, b);
    t.neg = (t.n > 0) && (a->neg != b->neg);
    *r = t;
}

/* floor division by a positive number: a = q b + r, 0 <= r < b */
static void big_fdivmod(big *q, big *r, const big *a, const big *b) {
    big qq, rr, one;
    if (b->neg || b->n == 0) stop("divisor is not positive");
    mag_divmod(&qq, &rr, a, b);
    if (a->neg) {
        qq.neg = qq.n > 0;
        if (rr.n > 0) {
            big_set(&one, 1u);
            big_sub(&qq, &qq, &one);
            mag_sub(&rr, b, &rr);
        }
    }
    rr.neg = 0;
    if (q != NULL) *q = qq;
    if (r != NULL) *r = rr;
}

/* exact quotient by a positive number; returns 0 when the division leaves a remainder */
static int big_div_exact(big *q, const big *a, const big *b) {
    big rr;
    big_fdivmod(q, &rr, a, b);
    return rr.n == 0;
}

static void big_double(big *r, const big *a) { big_add(r, a, a); }

static int big_is_one(const big *a) { return a->n == 1 && a->d[0] == 1u && !a->neg; }

static void big_abs(big *r, const big *a) { *r = *a; r->neg = 0; }

/* greatest common divisor of two natural numbers, with g = s x + t y */
static void big_xgcd(big *g, big *s, big *t, const big *x, const big *y) {
    big r0 = *x, r1 = *y, s0, s1, t0, t1, q, rem, tmp;
    big_set(&s0, 1u); big_set(&s1, 0u); big_set(&t0, 0u); big_set(&t1, 1u);
    while (r1.n != 0) {
        big_fdivmod(&q, &rem, &r0, &r1);
        r0 = r1; r1 = rem;
        big_mul(&tmp, &q, &s1); big_sub(&tmp, &s0, &tmp); s0 = s1; s1 = tmp;
        big_mul(&tmp, &q, &t1); big_sub(&tmp, &t0, &tmp); t0 = t1; t1 = tmp;
    }
    *g = r0; *s = s0; *t = t0;
}

/* decimal number with an optional minus sign, ended by one of the characters in `ends` */
static const char *big_parse(big *r, const char *p, const char *ends) {
    int neg = 0, digits = 0;
    big ten, dig;
    big_set(r, 0u);
    big_set(&ten, 10u);
    if (*p == '-') { neg = 1; p++; }
    while (*p >= '0' && *p <= '9') {
        big_mul(r, r, &ten);
        big_set(&dig, (uint32_t)(*p - '0'));
        big_add(r, r, &dig);
        p++; digits++;
    }
    if (digits == 0 || *p == '\0' || strchr(ends, *p) == NULL) return NULL;
    r->neg = neg && r->n > 0;
    return p;
}

static void big_print(FILE *f, const big *a) {
    uint32_t chunk[NL * 2];
    int k = 0;
    big t = *a;
    if (a->n == 0) { fputc('0', f); return; }
    if (a->neg) fputc('-', f);
    while (t.n > 0) chunk[k++] = mag_divmod_small(&t, &t, 1000000000u);
    fprintf(f, "%lu", (unsigned long)chunk[--k]);
    while (k > 0) fprintf(f, "%09lu", (unsigned long)chunk[--k]);
}

/* ---------- binary quadratic forms of discriminant -D ---------- */

/* Gauss reduction: -a < b <= a <= c, and b >= 0 when a = c */
static void form_reduce(form *f, const big *D) {
    big two_a, r, t, four_a;
    for (;;) {
        big na;
        big_neg(&na, &f->a);
        if (big_cmp(&f->b, &na) <= 0 || big_cmp(&f->b, &f->a) > 0) {
            big_double(&two_a, &f->a);
            big_fdivmod(NULL, &r, &f->b, &two_a);
            if (big_cmp(&r, &f->a) > 0) big_sub(&r, &r, &two_a);
            f->b = r;
            big_mul(&t, &r, &r);
            big_add(&t, &t, D);
            big_double(&four_a, &two_a);
            if (!big_div_exact(&f->c, &t, &four_a)) stop("internal: inexact c in the reduction");
        }
        if (big_cmp(&f->a, &f->c) > 0) {
            t = f->a; f->a = f->c; f->c = t;
            big_neg(&f->b, &f->b);
        } else {
            if (big_cmp(&f->a, &f->c) == 0 && f->b.neg) big_neg(&f->b, &f->b);
            return;
        }
    }
}

static void form_identity(form *f, const big *D) {
    big one, four, t;
    big_set(&one, 1u); big_set(&four, 4u);
    f->a = one;
    if ((D->d[0] & 1u) == 0u) { big_set(&f->b, 0u); t = *D; }
    else { f->b = one; big_add(&t, D, &one); }
    if (!big_div_exact(&f->c, &t, &four)) stop("internal: D is not 0 or 3 mod 4");
}

static int form_eq(const form *x, const form *y) {
    return big_cmp(&x->a, &y->a) == 0 && big_cmp(&x->b, &y->b) == 0 && big_cmp(&x->c, &y->c) == 0;
}

/* Dirichlet composition followed by reduction */
static void form_compose(form *out, const form *f1, const form *f2, const big *D) {
    big s, n, g1, u1, v1, g, u2, v2, sabs, m, a2g, k, t, t2, two, four;
    form r;
    big_set(&two, 2u); big_set(&four, 4u);
    big_add(&t, &f1->b, &f2->b);
    if (!big_div_exact(&s, &t, &two)) stop("internal: b1 + b2 is odd");
    big_sub(&t, &f1->b, &f2->b);
    if (!big_div_exact(&n, &t, &two)) stop("internal: b1 - b2 is odd");
    big_xgcd(&g1, &u1, &v1, &f1->a, &f2->a);
    big_abs(&sabs, &s);
    big_xgcd(&g, &u2, &v2, &g1, &sabs);
    if (s.neg) big_neg(&v2, &v2);
    /* g = u2 u1 a1 + u2 v1 a2 + v2 s */
    if (!big_div_exact(&m, &f1->a, &g)) stop("internal: g does not divide a1");
    if (!big_div_exact(&a2g, &f2->a, &g)) stop("internal: g does not divide a2");
    big_mul(&t, &u2, &v1);
    big_mul(&t, &t, &n);
    big_mul(&t2, &v2, &f2->c);
    big_sub(&t, &t, &t2);
    big_fdivmod(NULL, &k, &t, &m);
    big_mul(&r.a, &m, &a2g);
    big_mul(&t, &a2g, &k);
    big_double(&t, &t);
    big_add(&r.b, &f2->b, &t);
    big_mul(&t, &r.b, &r.b);
    big_add(&t, &t, D);
    big_mul(&t2, &r.a, &four);
    if (!big_div_exact(&r.c, &t, &t2)) stop("internal: inexact c in the composition");
    form_reduce(&r, D);
    *out = r;
}

static void form_pow(form *out, const form *f, uint32_t e, const big *D) {
    form r, b = *f;
    form_identity(&r, D);
    while (e != 0u) {
        if ((e & 1u) != 0u) form_compose(&r, &r, &b, D);
        e >>= 1;
        if (e != 0u) form_compose(&b, &b, &b, D);
    }
    *out = r;
}

/* ---------- primes and squarefree numbers ---------- */

static int small_prime(uint32_t p) {
    uint32_t q;
    if (p < 2u) return 0;
    if (p % 2u == 0u) return p == 2u;
    for (q = 3u; q <= 65535u && q * q <= p; q += 2u) {
        if (p % q == 0u) return 0;
    }
    return 1;
}

static int known_prime(const big *p, const primes *ps) {
    int i;
    if (p->neg) return 0;
    if (p->n <= 1) return small_prime(p->n == 0 ? 0u : p->d[0]);
    for (i = 0; i < ps->n; ++i) {
        if (mag_cmp(p, &ps->p[i]) == 0) return 1;
    }
    return 0;
}

static void big_powmod(big *r, const big *base, const big *e, const big *mod) {
    big acc, b, t;
    int i, bit;
    big_set(&acc, 1u);
    big_fdivmod(NULL, &b, base, mod);
    for (i = e->n - 1; i >= 0; --i) {
        for (bit = 31; bit >= 0; --bit) {
            big_mul(&t, &acc, &acc);
            big_fdivmod(NULL, &acc, &t, mod);
            if (((e->d[i] >> bit) & 1u) != 0u) {
                big_mul(&t, &acc, &b);
                big_fdivmod(NULL, &acc, &t, mod);
            }
        }
    }
    *r = acc;
}

/* P|p|w|q1,...,qk : Lucas test with the complete factorisation of p - 1 */
static int accept_prime_line(const char *p, primes *ps) {
    big pr, w, pm1, prod, q, e, x, one;
    const char *c;
    big_set(&one, 1u);
    p = big_parse(&pr, p, "|");
    if (p == NULL) return 0;
    p = big_parse(&w, p + 1, "|");
    if (p == NULL || pr.neg || pr.n > DMAX_LIMBS || pr.n < 2) return 0;
    big_sub(&pm1, &pr, &one);
    big_powmod(&x, &w, &pm1, &pr);
    if (!big_is_one(&x)) return 0;
    big_set(&prod, 1u);
    c = p;
    do {
        c = big_parse(&q, c + 1, ",\n\r");
        if (c == NULL || !known_prime(&q, ps)) return 0;
        if (!big_div_exact(&e, &pm1, &q)) return 0;
        big_powmod(&x, &w, &e, &pr);
        if (big_is_one(&x)) return 0;
        big_mul(&prod, &prod, &q);
        if (mag_cmp(&prod, &pm1) > 0) return 0;
    } while (*c == ',');
    if (mag_cmp(&prod, &pm1) != 0 || ps->n >= MAX_PRIMES) return 0;
    ps->p[ps->n++] = pr;
    return 1;
}

/* F|m|p1,...,pk : m is the product of the strictly increasing primes p1 < ... < pk */
static int factor_line_proves(const char *p, const big *m, const primes *ps) {
    big mm, prod, q, last;
    const char *c;
    p = big_parse(&mm, p, "|");
    if (p == NULL || big_cmp(&mm, m) != 0) return 0;
    big_set(&prod, 1u);
    big_set(&last, 1u);
    c = p;
    do {
        c = big_parse(&q, c + 1, ",\n\r");
        if (c == NULL || !known_prime(&q, ps) || big_cmp(&q, &last) <= 0) return 0;
        last = q;
        big_mul(&prod, &prod, &q);
        if (mag_cmp(&prod, m) > 0) return 0;
    } while (*c == ',');
    return mag_cmp(&prod, m) == 0;
}

/* squarefree by the lines of FACTORS.txt: 1 proved, 0 no line proves it */
static int squarefree_by_file(const big *m, const char *path, char *line) {
    primes *ps;
    FILE *f;
    int ok = 0;
    if (path == NULL) return 0;
    f = fopen(path, "r");
    ps = (primes *)calloc(1u, sizeof *ps);
    if (f == NULL || ps == NULL) stop("cannot read the factor file");
    while (!ok && fgets(line, LINE_MAX_LEN, f) != NULL) {
        if (line[0] == 'P' && line[1] == '|') {
            if (!accept_prime_line(line + 2, ps)) { fclose(f); free(ps); stop("a P line of the factor file is wrong"); }
        } else if (line[0] == 'F' && line[1] == '|') {
            ok = factor_line_proves(line + 2, m, ps);
        }
    }
    fclose(f);
    free(ps);
    return ok;
}

/* largest c with c^3 <= n, for n < 2^96 */
static uint32_t cube_root(const big *n) {
    uint32_t lo = 0u, hi = 0xFFFFFFFFu;
    while (lo < hi) {
        const uint32_t mid = lo + (hi - lo) / 2u + 1u;
        big x, y;
        big_set(&x, mid);
        big_mul(&y, &x, &x);
        big_mul(&y, &y, &x);
        if (mag_cmp(&y, n) <= 0) lo = mid; else hi = mid - 1u;
    }
    return lo;
}

static int is_square(const big *n) {
    big lo, hi, mid, sq, one, two;
    big_set(&lo, 0u); big_set(&one, 1u); big_set(&two, 2u);
    hi = *n;
    while (big_cmp(&lo, &hi) < 0) {
        big_add(&mid, &lo, &hi);
        big_add(&mid, &mid, &one);
        big_fdivmod(&mid, NULL, &mid, &two);
        big_mul(&sq, &mid, &mid);
        if (big_cmp(&sq, n) <= 0) lo = mid; else big_sub(&hi, &mid, &one);
    }
    big_mul(&sq, &lo, &lo);
    return big_cmp(&sq, n) == 0;
}

/* squarefree by trial division up to the cube root; m < 2^96 */
static int squarefree_by_division(const big *m) {
    big n = *m, q;
    uint32_t p = 2u, bound = cube_root(&n), step = 1u;
    while (p <= bound) {
        if (mag_divmod_small(&q, &n, p) == 0u) {
            n = q;
            if (mag_divmod_small(NULL, &n, p) == 0u) return 0;
            bound = cube_root(&n);
        }
        if (p == 0xFFFFFFFFu) break;
        p += step;
        if (p == 3u) step = 2u;
    }
    /* every prime factor of n exceeds its cube root: n is 1, a prime, a product of two distinct
       primes, or the square of a prime */
    return n.n == 0 || big_is_one(&n) || !is_square(&n);
}

/* -D is a fundamental discriminant */
static int fundamental(const big *D, const char *factors, char *scratch, const char **why) {
    big m = *D, four;
    const uint32_t low = D->d[0] & 3u;
    big_set(&four, 4u);
    if (low == 0u) {
        big_fdivmod(&m, NULL, D, &four);
        if ((m.d[0] & 3u) != 1u && (m.d[0] & 3u) != 2u) { *why = "D/4 is not 1 or 2 mod 4"; return 0; }
    } else if (low != 3u) { *why = "D is not 0 or 3 mod 4"; return 0; }
    if (m.n <= 3) {
        if (!squarefree_by_division(&m)) { *why = "D has a square factor"; return 0; }
        return 1;
    }
    if (!squarefree_by_file(&m, factors, scratch)) { *why = "no F line proves that D is squarefree"; return 0; }
    return 1;
}

/* ---------- one certificate ---------- */

static int parse_u32(const char **pp, uint32_t *v) {
    big x;
    const char *p = big_parse(&x, *pp, "|");
    if (p == NULL || x.neg || x.n > 1) return 0;
    *v = x.n == 0 ? 0u : x.d[0];
    *pp = p + 1;
    return 1;
}

/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) { return a - b; }
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) { return a << (b % 64u); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
#define COPULL_Q_l_ClassRank_discWord static inline
COPULL_Q_l_ClassRank_discWord uint64_t l_ClassRank_discWord(uint64_t v_a_6613_, uint64_t v_b_6614_, uint64_t v_c_6615_){
_start:
{
uint64_t v___x_6616_; uint64_t v___x_6617_; uint64_t v___x_6618_; uint64_t v___x_6619_; uint64_t v___x_6620_; 
v___x_6616_ = lean_uint64_mul(v_b_6614_, v_b_6614_);
v___x_6617_ = 2ULL;
v___x_6618_ = lean_uint64_shift_left(v_a_6613_, v___x_6617_);
v___x_6619_ = lean_uint64_mul(v___x_6618_, v_c_6615_);
v___x_6620_ = lean_uint64_sub(v___x_6616_, v___x_6619_);
return v___x_6620_;
}
}
#undef COPULL_Q_l_ClassRank_discWord
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

/* A separate word check of the signed discriminant, modulo 2^64. */
static uint64_t low_word(const big *a) {
    uint64_t word = a->n ? a->d[0] : 0u;
    if (a->n > 1) word |= (uint64_t)a->d[1] << 32;
    return a->neg ? UINT64_C(0) - word : word;
}

/* a > 0, b^2 - 4ac = -D, gcd(a, b, c) = 1 */
static int form_valid(const form *f, const big *D) {
    big t, u, four, g, s, w, babs;
    big_set(&four, 4u);
    if (f->a.neg || f->a.n == 0) return 0;
    big_mul(&t, &f->b, &f->b);
    big_mul(&u, &f->a, &f->c);
    big_mul(&u, &u, &four);
    big_sub(&t, &u, &t);
    if (big_cmp(&t, D) != 0) return 0;
    if (l_ClassRank_discWord(low_word(&f->a), low_word(&f->b), low_word(&f->c)) !=
        UINT64_C(0) - low_word(D)) return 0;
    big_abs(&babs, &f->b);
    big_xgcd(&g, &s, &w, &f->a, &babs);
    big_xgcd(&g, &s, &w, &g, &f->c);
    return big_is_one(&g);
}

/* no product g1^e1 ... gr^er with a nonzero exponent vector is the principal class */
static int independent(const form *gen, uint32_t l, uint32_t r, const big *D) {
    form *pw, *part, one;
    uint32_t *e;
    uint32_t i, k;
    int ok = 1;
    form_identity(&one, D);
    pw = (form *)calloc((size_t)l * r, sizeof *pw);
    part = (form *)calloc((size_t)r + 1u, sizeof *part);
    e = (uint32_t *)calloc((size_t)r, sizeof *e);
    if (pw == NULL || part == NULL || e == NULL) stop("out of memory");
    for (i = 0u; i < r; ++i) {
        pw[(size_t)i * l] = one;
        for (k = 1u; k < l; ++k) form_compose(&pw[(size_t)i * l + k], &pw[(size_t)i * l + k - 1u], &gen[i], D);
    }
    for (i = 0u; i <= r; ++i) part[i] = one;
    for (;;) {
        /* next exponent vector, last coordinate fastest */
        uint32_t j = r;
        while (j > 0u && e[j - 1u] == l - 1u) { e[j - 1u] = 0u; j--; }
        if (j == 0u) break;
        e[j - 1u]++;
        for (i = j - 1u; i < r; ++i) form_compose(&part[i + 1u], &part[i], &pw[(size_t)i * l + e[i]], D);
        if (form_eq(&part[r], &one)) { ok = 0; break; }
    }
    free(pw); free(part); free(e);
    return ok;
}

static int check_line(const char *line, const char *factors, char *scratch, const char **why) {
    const char *p = line;
    uint32_t l, r, i;
    big D;
    form *gen, one, t;
    int ok = 1;
    *why = "malformed line";
    if (!parse_u32(&p, &l) || !parse_u32(&p, &r)) return 0;
    if (l < 3u || !small_prime(l)) { *why = "l is not an odd prime"; return 0; }
    if (r == 0u || r > 64u || l > 65535u) { *why = "l or r out of range"; return 0; }
    p = big_parse(&D, p, "|");
    if (p == NULL || D.neg || D.n == 0) return 0;
    if (D.n > DMAX_LIMBS) { *why = "D is too large for this program"; return 0; }
    if (!fundamental(&D, factors, scratch, why)) return 0;
    gen = (form *)calloc((size_t)r, sizeof *gen);
    if (gen == NULL) stop("out of memory");
    form_identity(&one, &D);
    *why = "malformed line";
    for (i = 0u; ok && i < r; ++i) {
        const char *q = big_parse(&gen[i].a, p + 1, ",");
        if (q != NULL) q = big_parse(&gen[i].b, q + 1, ",");
        if (q != NULL) q = big_parse(&gen[i].c, q + 1, i + 1u < r ? "|" : "\n\r");
        if (q == NULL) { ok = 0; break; }
        p = q;
        if (!form_valid(&gen[i], &D)) { *why = "a form is not primitive of discriminant -D with a > 0"; ok = 0; break; }
        form_reduce(&gen[i], &D);
        if (form_eq(&gen[i], &one)) { *why = "a generator is principal"; ok = 0; break; }
        form_pow(&t, &gen[i], l, &D);
        if (!form_eq(&t, &one)) { *why = "the l-th power of a generator is not principal"; ok = 0; break; }
    }
    if (ok && !independent(gen, l, r, &D)) { *why = "a nontrivial product of the generators is principal"; ok = 0; }
    free(gen);
    if (ok) {
        printf("ACCEPT l=%lu r=%lu D=", (unsigned long)l, (unsigned long)r);
        big_print(stdout, &D);
        printf(" : (Z/%lu)^%lu embeds in the class group\n", (unsigned long)l, (unsigned long)r);
    }
    return ok;
}

int main(int argc, char **argv) {
    FILE *f;
    char *line, *scratch;
    unsigned long lineno = 0u, accepted = 0u, rejected = 0u;
    if (argc != 2 && argc != 3) { fprintf(stderr, "usage: class_group_rank_check CERTIFICATES.txt [FACTORS.txt]\n"); return 2; }
    f = fopen(argv[1], "r");
    line = (char *)malloc(LINE_MAX_LEN);
    scratch = (char *)malloc(LINE_MAX_LEN);
    if (f == NULL || line == NULL || scratch == NULL) stop("cannot read the certificate file");
    while (fgets(line, LINE_MAX_LEN, f) != NULL) {
        const char *why = "";
        lineno++;
        if (line[0] == '#' || line[0] == '\n' || line[0] == '\r') continue;
        if (strchr(line, '\n') == NULL) {
            const size_t len = strlen(line);
            if (len + 2u > LINE_MAX_LEN) stop("line too long");
            line[len] = '\n'; line[len + 1u] = '\0';
        }
        if (check_line(line, argc == 3 ? argv[2] : NULL, scratch, &why)) accepted++;
        else { rejected++; printf("REJECT line %lu: %s\n", lineno, why); }
    }
    fclose(f);
    free(line); free(scratch);
    printf("%s accepted=%lu rejected=%lu\n", (rejected == 0u && accepted > 0u) ? "CLASS_GROUP_RANK_OK" : "CLASS_GROUP_RANK_FAIL",
           accepted, rejected);
    return (rejected == 0u && accepted > 0u) ? 0 : 1;
}
