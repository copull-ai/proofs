/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Zero-axiom Lean 4.36.0 proofs: https://github.com/copull-ai/proofs */
/* Independent checker for the function of BarnardSteinerbergerComplete: ISO C99, one core, its
   own multi-word integers (32-bit limbs, 64-bit products) and no library besides libc. Every
   type, constant and operation of this file is an integer one.

   The measure is a point mass a at 0 plus b(x) dx with b a piecewise polynomial on [t0, 1]. For
   0 < t <= 1 its autocorrelation density is  Phi(t) = a b(t) + int b(x) b(x + t) dx. The
   function of the crystal is  f(x) = (mu * T)((1 - eps) x)  with T the tent of width eps, and
   the theorem is  int f(x) f(x + t) dx >= (1 - eps) (cnum / cden) (int f)^2  on 0 <= t <= 1.

   Part A, the measure. With plain coefficient lists (schoolbook products, Ruffini shifts,
   Chebyshev recurrences) the program recomputes the integer Chebyshev coefficient lists of
   Phi - (cnum / cden) M^2  on every interval between consecutive differences of breakpoints
   and of b on its pieces: the lists that the Lean program obtains through digit arithmetic.
   For each list it tests
     1. c_0 >= |c_1| + ... + |c_n|  exactly, so the polynomial is nonnegative on its interval;
     2. the leading words stored in the crystal against the list:  h_0 2^e <= c_0,
        |c_k| < (h_k + 1) 2^e,  and  (h_1 + 1) + ... + (h_n + 1) <= h_0.
   It also tests what the tent average needs of the measure: a >= 0, a positive mass, the
   breakpoints increasing from t0 to 1, every difference of two breakpoints listed, and the
   listed differences increasing, so that the intervals cover (0, 1] up to finitely many points.

   Part B, the step to the function, in integers:  1 - eps > 0,
     lowNum = cnum (10^E - 1),  lowDen = cden 10^E,
     lowNum 10^P > bound lowDen           ((1 - eps)(cnum / cden) > c = bound / 10^P),
     bound 10^R > record 10^P             (c > record / 10^R).

   usage: acorr_complete_check INPUT.txt [-p]     (-p prints one fingerprint line per list)
   exit 0 accept, 1 reject (a test fails), 3 unreadable input, 4 refused (shape of the input). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

/* ---------------------------------------------------------------- multi-word integers */
typedef struct { int neg; size_t n; uint32_t *d; } big;      /* value = (-1)^neg sum d[i] 2^(32 i), d[n-1] != 0 */

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(3); }
static uint32_t *limbs(size_t n) {
    uint32_t *p = (uint32_t *)calloc(n ? n : 1u, sizeof *p);
    if (p == NULL) die("out of memory");
    return p;
}
static void b_trim(big *a) { while (a->n > 0u && a->d[a->n - 1u] == 0u) a->n--; if (a->n == 0u) a->neg = 0; }
static big b_zero(void) { big r; r.neg = 0; r.n = 0; r.d = limbs(0); return r; }
static void b_free(big *a) { free(a->d); a->d = NULL; a->n = 0; }
static big b_copy(const big *a) {
    big r; r.neg = a->neg; r.n = a->n; r.d = limbs(a->n);
    if (a->n) memcpy(r.d, a->d, a->n * sizeof *r.d);
    return r;
}
static big b_small(int64_t v) {
    big r; uint64_t m = v < 0 ? (uint64_t)(-(v + 1)) + 1u : (uint64_t)v;
    r.neg = v < 0; r.n = 2; r.d = limbs(2);
    r.d[0] = (uint32_t)(m & 0xffffffffu); r.d[1] = (uint32_t)(m >> 32);
    b_trim(&r); return r;
}
static int cmp_abs(const big *a, const big *b) {
    size_t i;
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (i = a->n; i-- > 0u;) if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}
static big add_abs(const big *a, const big *b) {
    big r; size_t i, n = a->n > b->n ? a->n : b->n; uint64_t c = 0;
    r.neg = 0; r.n = n + 1u; r.d = limbs(n + 1u);
    for (i = 0; i < n; ++i) {
        c += (uint64_t)(i < a->n ? a->d[i] : 0u) + (uint64_t)(i < b->n ? b->d[i] : 0u);
        r.d[i] = (uint32_t)(c & 0xffffffffu); c >>= 32;
    }
    r.d[n] = (uint32_t)c; b_trim(&r); return r;
}
static big sub_abs(const big *a, const big *b) {       /* |a| >= |b| */
    big r; size_t i; uint64_t borrow = 0;
    r.neg = 0; r.n = a->n; r.d = limbs(a->n);
    for (i = 0; i < a->n; ++i) {
        uint64_t x = (uint64_t)a->d[i], y = (uint64_t)(i < b->n ? b->d[i] : 0u) + borrow;
        if (x >= y) { r.d[i] = (uint32_t)(x - y); borrow = 0; }
        else { r.d[i] = (uint32_t)(x + 0x100000000u - y); borrow = 1; }
    }
    b_trim(&r); return r;
}
static big b_add(const big *a, const big *b) {
    big r;
    if (a->neg == b->neg) { r = add_abs(a, b); r.neg = a->neg; }
    else if (cmp_abs(a, b) >= 0) { r = sub_abs(a, b); r.neg = a->neg; }
    else { r = sub_abs(b, a); r.neg = b->neg; }
    b_trim(&r); return r;
}
static big b_neg(const big *a) { big r = b_copy(a); if (r.n) r.neg = !r.neg; return r; }
static big b_sub(const big *a, const big *b) { big nb = b_neg(b), r = b_add(a, &nb); b_free(&nb); return r; }
static big b_mul(const big *a, const big *b) {
    big r; size_t i, j;
    r.neg = a->neg != b->neg; r.n = a->n + b->n; r.d = limbs(a->n + b->n);
    for (i = 0; i < a->n; ++i) {
        uint64_t c = 0, x = a->d[i];
        if (x == 0u) continue;
        for (j = 0; j < b->n; ++j) {
            c += x * (uint64_t)b->d[j] + (uint64_t)r.d[i + j];
            r.d[i + j] = (uint32_t)(c & 0xffffffffu); c >>= 32;
        }
        r.d[i + b->n] = (uint32_t)c;
    }
    b_trim(&r); return r;
}
static big b_shl(const big *a, size_t bits) {
    big r; size_t w = bits / 32u, s = bits % 32u, i;
    r.neg = a->neg; r.n = a->n + w + 1u; r.d = limbs(r.n);
    for (i = 0; i < a->n; ++i) {
        uint64_t v = (uint64_t)a->d[i] << s;
        r.d[i + w] |= (uint32_t)(v & 0xffffffffu);
        r.d[i + w + 1u] |= (uint32_t)(v >> 32);
    }
    b_trim(&r); return r;
}
static size_t b_bits(const big *a) {
    size_t k = 0; uint32_t t;
    if (a->n == 0u) return 0;
    for (t = a->d[a->n - 1u]; t; t >>= 1) k++;
    return (a->n - 1u) * 32u + k;
}
static uint64_t b_mod61(const big *a) {                 /* a mod 2^61 - 1, in [0, 2^61 - 1) */
    const uint64_t P = ((uint64_t)1 << 61) - 1u; uint64_t r = 0; size_t i;
    for (i = a->n; i-- > 0u;) {
        r = (r >> 29) + ((r & (((uint64_t)1 << 29) - 1u)) << 32) + (uint64_t)a->d[i];
        r = (r & P) + (r >> 61); if (r >= P) r -= P;
    }
    if (a->neg && r != 0u) r = P - r;
    return r;
}
static big b_div_small(const big *a, uint32_t q) {      /* exact quotients only are used */
    big r; size_t i; uint64_t rem = 0;
    r.neg = a->neg; r.n = a->n; r.d = limbs(a->n);
    for (i = a->n; i-- > 0u;) { rem = (rem << 32) | a->d[i]; r.d[i] = (uint32_t)(rem / q); rem %= q; }
    if (rem != 0u) die("inexact division");
    b_trim(&r); return r;
}
static big b_hex(const char *s) {
    big r; size_t len, i, pos; int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    len = strlen(s); r.neg = 0; r.n = len / 8u + 1u; r.d = limbs(r.n);
    for (i = 0; i < len; ++i) {
        char c = s[len - 1u - i]; uint32_t v;
        if (c >= '0' && c <= '9') v = (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') v = (uint32_t)(c - 'a') + 10u;
        else { die("bad hexadecimal digit"); v = 0; }
        pos = i / 8u; r.d[pos] |= v << (4u * (i % 8u));
    }
    b_trim(&r); if (r.n) r.neg = neg;
    return r;
}

/* ---------------------------------------------------------------- polynomials (lowest degree first) */
typedef struct { size_t n; big *c; } poly;
static poly p_new(size_t n) {
    poly p; size_t i; p.n = n; p.c = (big *)calloc(n ? n : 1u, sizeof *p.c);
    if (p.c == NULL) die("out of memory");
    for (i = 0; i < n; ++i) p.c[i] = b_zero();
    return p;
}
static void p_free(poly *p) { size_t i; for (i = 0; i < p->n; ++i) b_free(&p->c[i]); free(p->c); p->c = NULL; p->n = 0; }
static void set(big *dst, big v) { b_free(dst); *dst = v; }
static poly p_copy(const poly *a) { poly r = p_new(a->n); size_t i; for (i = 0; i < a->n; ++i) set(&r.c[i], b_copy(&a->c[i])); return r; }
static poly p_add(const poly *a, const poly *b) {
    size_t n = a->n > b->n ? a->n : b->n, i; poly r = p_new(n);
    for (i = 0; i < n; ++i) {
        if (i < a->n && i < b->n) set(&r.c[i], b_add(&a->c[i], &b->c[i]));
        else set(&r.c[i], b_copy(i < a->n ? &a->c[i] : &b->c[i]));
    }
    return r;
}
static poly p_scale(const big *s, const poly *a) { poly r = p_new(a->n); size_t i; for (i = 0; i < a->n; ++i) set(&r.c[i], b_mul(s, &a->c[i])); return r; }
static poly p_mul(const poly *a, const poly *b) {
    poly r; size_t i, j;
    if (a->n == 0u || b->n == 0u) return p_new(0);
    r = p_new(a->n + b->n - 1u);
    for (i = 0; i < a->n; ++i)
        for (j = 0; j < b->n; ++j) { big t = b_mul(&a->c[i], &b->c[j]); set(&r.c[i + j], b_add(&r.c[i + j], &t)); b_free(&t); }
    return r;
}
/* coefficients of a(u + h): repeated synthetic division */
static poly p_shift(const big *h, const poly *a) {
    poly w = p_copy(a); size_t start, j;
    for (start = 0; start < w.n; ++start)
        for (j = w.n - 1u; j-- > start;) { big t = b_mul(h, &w.c[j + 1u]); set(&w.c[j], b_add(&w.c[j], &t)); b_free(&t); }
    return w;
}
/* Chebyshev coefficients of 2 zeta sum a_k T_k */
static poly mulzeta2(const poly *a) {
    poly r; size_t k; big two = b_small(2);
    if (a->n == 0u) { b_free(&two); return p_new(0); }
    r = p_new(a->n + 1u);
    for (k = 0; k < a->n; ++k) {
        if (k == 0u) { big t = b_mul(&two, &a->c[0]); set(&r.c[1], b_add(&r.c[1], &t)); b_free(&t); }
        else { set(&r.c[k + 1u], b_add(&r.c[k + 1u], &a->c[k])); set(&r.c[k - 1u], b_add(&r.c[k - 1u], &a->c[k])); }
    }
    b_free(&two); return r;
}
/* 4^deg times the Chebyshev coefficients of r(Z), Z = w (zeta + sigma) / 2 */
static poly cheb_h(const big *w, int sigma, const poly *r) {
    poly acc = p_new(0); big pw = b_small(1), four = b_small(4), s2 = b_small(2 * sigma); size_t i;
    for (i = r->n; i-- > 0u;) {
        poly z = mulzeta2(&acc), s = p_scale(&s2, &acc), t = p_add(&z, &s), u = p_scale(w, &t), one = p_new(1), v;
        set(&one.c[0], b_mul(&pw, &r->c[i]));
        v = p_add(&u, &one);
        p_free(&z); p_free(&s); p_free(&t); p_free(&u); p_free(&one); p_free(&acc); acc = v;
        set(&pw, b_mul(&pw, &four));
    }
    b_free(&pw); b_free(&four); b_free(&s2); return acc;
}

/* ---------------------------------------------------------------- the state of one run */
#define MAXTOK 8192
typedef struct {
    FILE *f; int print; char tok[MAXTOK];
    size_t QB, D, NLAT, NP, ND, NW, N, EPSDIG, BEXP, REXP;
    big T0, A, cnum, cden, bound, record, F, mh, K, sc, aterm, one, zero;
    big *S, *dl, *fact;                       /* breakpoints, listed differences, factorials */
    poly *P, *J, *al, *be, *grp;              /* pieces, jumps, weighted jumps, kernels by difference */
    size_t n_lists, n_words, failures, word_failures, pairs;
    uint64_t min_slack_ppm;
} ctx;

static const char *next(ctx *c) { if (fscanf(c->f, "%8191s", c->tok) != 1) die("short input"); return c->tok; }
static size_t next_size(ctx *c) { return (size_t)strtoull(next(c), NULL, 10); }
static big next_big(ctx *c) { return b_hex(next(c)); }
static big b_pow10(size_t e) { big r = b_small(1), ten = b_small(10); size_t i; for (i = 0; i < e; ++i) { big t = b_mul(&r, &ten); b_free(&r); r = t; } b_free(&ten); return r; }
/* a < b for signed values */
static int b_lt(const big *a, const big *b) { big d = b_sub(a, b); int r = d.neg && d.n > 0u; b_free(&d); return r; }
static uint64_t low64(const big *a) { return a->n == 0u ? 0u : (uint64_t)a->d[0] | (a->n > 1u ? (uint64_t)a->d[1] << 32 : 0u); }
static void *table(size_t n, size_t size) { void *p = calloc(n ? n : 1u, size); if (p == NULL) die("out of memory"); return p; }
/* m T0 + j 2^QB for the next two integers of the input */
static big lattice(ctx *c) {
    big m = next_big(c), j = next_big(c), a = b_mul(&m, &c->T0), b = b_shl(&j, c->QB), r = b_add(&a, &b);
    b_free(&m); b_free(&j); b_free(&a); b_free(&b); return r;
}

/* ---------------------------------------------------------------- input */
static int read_input(ctx *c) {
    size_t i, k;
    c->QB = next_size(c); c->D = next_size(c); (void)next_size(c); c->NLAT = next_size(c); c->NP = next_size(c);
    c->ND = next_size(c); c->NW = next_size(c);
    c->EPSDIG = next_size(c); c->BEXP = next_size(c); c->REXP = next_size(c);
    if (c->NLAT != c->NP + 1u || c->NP == 0u || c->ND == 0u || c->D > 200u) return 0;
    if (c->EPSDIG > 4000u || c->BEXP > 4000u || c->REXP > 4000u) return 0;
    c->bound = next_big(c); c->record = next_big(c);
    c->T0 = next_big(c); c->A = next_big(c); c->cnum = next_big(c); c->cden = next_big(c);
    c->one = b_small(1); c->zero = b_zero(); c->N = 2u * c->D + 1u; c->min_slack_ppm = 1000000u;
    c->S = (big *)table(c->NLAT, sizeof *c->S); c->dl = (big *)table(c->ND, sizeof *c->dl);
    c->P = (poly *)table(c->NP, sizeof *c->P); c->J = (poly *)table(c->NLAT, sizeof *c->J);
    c->al = (poly *)table(c->NLAT, sizeof *c->al); c->be = (poly *)table(c->NLAT, sizeof *c->be);
    c->grp = (poly *)table(c->ND, sizeof *c->grp); c->fact = (big *)table(c->N + 2u, sizeof *c->fact);
    for (i = 0; i < c->NLAT; ++i) c->S[i] = lattice(c);
    for (i = 0; i < c->NP; ++i) {            /* P_i(U) = sum C_ik 2^(QB (D - k)) U^k */
        c->P[i] = p_new(c->D + 1u);
        for (k = 0; k <= c->D; ++k) { big v = next_big(c); set(&c->P[i].c[k], b_shl(&v, c->QB * (c->D - k))); b_free(&v); }
    }
    for (i = 0; i < c->ND; ++i) c->dl[i] = lattice(c);
    c->fact[0] = b_small(1);
    for (i = 1; i <= c->N + 1u; ++i) { big q = b_small((int64_t)i); c->fact[i] = b_mul(&c->fact[i - 1u], &q); b_free(&q); }
    c->F = b_copy(&c->fact[c->D + 1u]);
    return 1;
}

/* what the tent average needs of the measure */
static int shape_ok(const ctx *c) {
    size_t i, k; big top = b_shl(&c->one, c->QB);
    int ok = cmp_abs(&c->S[0], &c->T0) == 0 && !c->S[0].neg && c->S[0].n > 0u;
    ok = ok && cmp_abs(&c->S[c->NLAT - 1u], &top) == 0 && !c->S[c->NLAT - 1u].neg;
    for (i = 0; i + 1u < c->NLAT; ++i) ok = ok && b_lt(&c->S[i], &c->S[i + 1u]);
    ok = ok && !c->dl[0].neg && c->dl[0].n > 0u;
    for (i = 0; i + 1u < c->ND; ++i) ok = ok && b_lt(&c->dl[i], &c->dl[i + 1u]);
    ok = ok && b_lt(&c->dl[c->ND - 1u], &top);                    /* the plateau is not empty */
    ok = ok && c->P[0].c[0].n == 0u && !c->A.neg && !c->cnum.neg && c->cnum.n > 0u && !c->cden.neg && c->cden.n > 0u;
    for (k = 1; k <= c->D; ++k) ok = ok && c->P[c->NP - 1u].c[k].n == 0u;
    b_free(&top);
    return ok;
}

/* ---------------------------------------------------------------- the lists */
/* jumps J_i = P_i - P_(i-1)(. + S_i - S_(i-1)) and their weighted copies */
static void make_jumps(ctx *c) {
    size_t i, k;
    for (i = 0; i < c->NLAT; ++i) {
        poly cur = i < c->NP ? p_copy(&c->P[i]) : p_new(0);
        if (i > 0u) {
            big h = b_sub(&c->S[i], &c->S[i - 1u]), m1 = b_small(-1); poly sh = p_shift(&h, &c->P[i - 1u]), ng = p_scale(&m1, &sh);
            c->J[i] = p_add(&cur, &ng); p_free(&sh); p_free(&ng); p_free(&cur); b_free(&h); b_free(&m1);
        } else c->J[i] = cur;
        c->al[i] = p_new(c->J[i].n); c->be[i] = p_new(c->J[i].n);
        for (k = 0; k < c->J[i].n; ++k) {
            set(&c->al[i].c[k], b_mul(&c->fact[k], &c->J[i].c[k]));
            set(&c->be[i].c[k], b_mul(&c->fact[k], &c->J[i].c[k]));
            if ((k & 1u) && c->be[i].c[k].n) c->be[i].c[k].neg = !c->be[i].c[k].neg;
        }
    }
}
/* the kernel of the pair (i, j): entry k + 1 is  N! / (k + 1)!  times entry k of the product */
static poly pair_kernel(const ctx *c, size_t i, size_t j) {
    poly p = p_mul(&c->al[i], &c->be[j]), kk = p_new(p.n + 1u); size_t k, q;
    for (k = 0; k < p.n; ++k) {
        big wt = b_copy(&c->fact[c->N]);
        for (q = 2; q <= k + 1u; ++q) { big t = b_div_small(&wt, (uint32_t)q); b_free(&wt); wt = t; }
        set(&kk.c[k + 1u], b_mul(&wt, &p.c[k])); b_free(&wt);
    }
    p_free(&p); return kk;
}
/* pair kernels, summed by difference; 0 when the list of differences is not the set of them */
static int group_pairs(ctx *c) {
    size_t i, j, r;
    for (i = 0; i < c->ND; ++i) c->grp[i] = p_new(0);
    for (i = 0; i < c->NLAT; ++i)
        for (j = 0; j < i; ++j) {
            big d = b_sub(&c->S[i], &c->S[j]); poly kk = pair_kernel(c, i, j), s; size_t hit = c->ND;
            for (r = 0; r < c->ND; ++r) { big t = b_sub(&d, &c->dl[r]); if (t.n == 0u) hit = r; b_free(&t); }
            if (hit == c->ND) { printf("ACORR_COMPLETE_REFUSED a pair difference is not listed\n"); return 0; }
            s = p_add(&c->grp[hit], &kk); p_free(&c->grp[hit]); c->grp[hit] = s; c->pairs++;
            p_free(&kk); b_free(&d);
        }
    for (r = 0; r < c->ND; ++r)
        if (c->grp[r].n == 0u) { printf("ACORR_COMPLETE_REFUSED a listed difference has no pair\n"); return 0; }
    return 1;
}
/* mass and the scalars  K = cnum N! Mhat^2,  sc = cden F^2 2^QB,  aterm = N! A 2^(QB D + QB) */
static void mass_scalars(ctx *c) {
    size_t i, k; big tmp = b_mul(&c->F, &c->A), tmp2;
    c->mh = b_shl(&tmp, c->QB * c->D + c->QB); b_free(&tmp);
    for (i = 0; i < c->NP; ++i) {
        big lam = b_sub(&c->S[i + 1u], &c->S[i]), h = b_zero();
        for (k = c->D + 1u; k-- > 0u;) {
            big fk = b_div_small(&c->F, (uint32_t)(k + 1u)), t1 = b_mul(&h, &lam), t2 = b_mul(&fk, &c->P[i].c[k]);
            set(&h, b_add(&t1, &t2)); b_free(&fk); b_free(&t1); b_free(&t2);
        }
        tmp = b_mul(&h, &lam); set(&c->mh, b_add(&c->mh, &tmp)); b_free(&tmp); b_free(&h); b_free(&lam);
    }
    tmp = b_mul(&c->mh, &c->mh); tmp2 = b_mul(&c->cnum, &c->fact[c->N]); c->K = b_mul(&tmp2, &tmp); b_free(&tmp); b_free(&tmp2);
    tmp = b_mul(&c->F, &c->F); tmp2 = b_mul(&c->cden, &tmp); c->sc = b_shl(&tmp2, c->QB); b_free(&tmp); b_free(&tmp2);
    tmp = b_mul(&c->fact[c->N], &c->A); c->aterm = b_shl(&tmp, c->QB * c->D + c->QB); b_free(&tmp);
}

/* ---------------------------------------------------------------- the tests on one list */
/* c_0 >= |c_1| + ... + |c_n| */
static int exact_test(const poly *p) {
    big sum = b_zero(); size_t k; int ok;
    for (k = 1; k < p->n; ++k) { big a = b_copy(&p->c[k]); a.neg = 0; set(&sum, b_add(&sum, &a)); b_free(&a); }
    ok = !p->c[0].neg && p->c[0].n > 0u && cmp_abs(&sum, &p->c[0]) <= 0;
    b_free(&sum); return ok;
}
/* the stored leading words e, count, h_0, h_1, ... against the list; *slack = h_0 - caps when they fit in a word */
static int words_test(ctx *c, const poly *p, uint64_t *h0w, uint64_t *capw) {
    big cap = b_zero(), h0 = b_zero(); size_t k, e = next_size(c), count = next_size(c); int ok = count == p->n;
    for (k = 0; k < count; ++k) {
        big h = next_big(c), t;
        if (h.neg || h.n > 2u) ok = 0;                                     /* a word has 64 bits */
        if (k == 0u) {
            t = b_shl(&h, e);                                              /* h_0 2^e <= c_0 */
            if (p->c[0].neg || cmp_abs(&t, &p->c[0]) > 0) ok = 0;
            set(&h0, b_copy(&h));
        } else {
            big h1 = b_add(&h, &c->one);
            t = b_shl(&h1, e);                                             /* |c_k| < (h_k + 1) 2^e */
            if (k < p->n && cmp_abs(&p->c[k], &t) >= 0) ok = 0;
            set(&cap, b_add(&cap, &h1)); b_free(&h1);
        }
        b_free(&t); b_free(&h); c->n_words++;
    }
    if (cmp_abs(&cap, &h0) > 0) ok = 0;                                    /* the caps fit under h_0 */
    *h0w = low64(&h0); *capw = cap.n <= 2u ? low64(&cap) : UINT64_MAX;
    b_free(&cap); b_free(&h0); return ok;
}
static void judge(ctx *c, const poly *p) {
    uint64_t h0w = 0, capw = 0; int exact_ok, words_ok;
    if (p->n == 0u) die("empty certificate");
    exact_ok = exact_test(p); words_ok = words_test(c, p, &h0w, &capw);
    if (!exact_ok) c->failures++;
    if (!words_ok) c->word_failures++;
    if (exact_ok && words_ok && h0w >= 1000000u && capw <= h0w) {
        uint64_t ppm = (h0w - capw) / (h0w / 1000000u);
        if (ppm < c->min_slack_ppm) c->min_slack_ppm = ppm;
    }
    if (c->print) {
        big s = b_zero(); uint64_t first = b_mod61(&p->c[0]); size_t k;
        for (k = 0; k < p->n; ++k) set(&s, b_add(&s, &p->c[k]));
        printf("%lu %llu %llu\n", (unsigned long)p->n, (unsigned long long)first, (unsigned long long)b_mod61(&s));
        b_free(&s);
    }
    c->n_lists++;
}

/* ---------------------------------------------------------------- Part A: the intervals and the pieces */
/* sc Phi - K on the interval (lo, hi], around hi; run is the sum of the kernels of the larger differences */
static poly residual(const ctx *c, const big *hi, const big *lo, const poly *run) {
    poly phi = p_copy(run), R; big tmp = b_sub(lo, &c->S[0]), mK = b_neg(&c->K);
    if (!tmp.neg) {                                  /* lo >= S_0: add a b(t) */
        size_t best = 0, k; big h; poly sh, scd, t;
        for (k = 0; k + 1u < c->NLAT; ++k) { big q = b_sub(lo, &c->S[k]); if (!q.neg) best = k; b_free(&q); }
        h = b_sub(hi, &c->S[best]); sh = p_shift(&h, &c->P[best]); scd = p_scale(&c->aterm, &sh);
        t = p_add(&phi, &scd); p_free(&phi); phi = t; p_free(&sh); p_free(&scd); b_free(&h);
    }
    R = p_scale(&c->sc, &phi); set(&R.c[0], b_add(&R.c[0], &mK));
    b_free(&tmp); b_free(&mK); p_free(&phi); return R;
}
/* the interval that ends at the first breakpoint: R = R(0) + (-Z)(-Q(Z)) */
static void judge_split(ctx *c, const big *w, const poly *R) {
    poly r0 = p_new(1), q = p_new(R->n - 1u), ch; big m1 = b_small(-1); size_t k;
    set(&r0.c[0], b_copy(&R->c[0]));
    for (k = 1; k < R->n; ++k) set(&q.c[k - 1u], b_mul(&m1, &R->c[k]));
    judge(c, &r0); ch = cheb_h(w, -1, &q); judge(c, &ch);
    p_free(&r0); p_free(&q); p_free(&ch); b_free(&m1);
}
/* the intervals between consecutive differences, from the largest difference down */
static void intervals(ctx *c) {
    poly run = p_new(0); size_t r;
    for (r = c->ND; r-- > 0u;) {
        const big *hi = &c->dl[r], *lo = r > 0u ? &c->dl[r - 1u] : &c->zero; poly R, t; big w = b_sub(hi, lo), at;
        if (r + 1u < c->ND) { big h = b_sub(hi, &c->dl[r + 1u]); poly sh = p_shift(&h, &run); p_free(&run); run = sh; b_free(&h); }
        t = p_add(&run, &c->grp[r]); p_free(&run); run = t;
        R = residual(c, hi, lo, &run);
        at = b_sub(hi, &c->S[0]);
        if (at.n == 0u) judge_split(c, &w, &R);
        else { poly ch = cheb_h(&w, -1, &R); judge(c, &ch); p_free(&ch); }
        b_free(&at); p_free(&R); b_free(&w);
    }
    p_free(&run);
}
/* the plateau (1 - t0, 1], where Phi = a b, and b >= 0 on every piece (the first one divided by u) */
static void plateau_and_pieces(ctx *c) {
    poly top = p_new(1); size_t i, k; big tmp = b_mul(&c->sc, &c->aterm), tmp2 = b_mul(&tmp, &c->P[c->NP - 1u].c[0]);
    set(&top.c[0], b_sub(&tmp2, &c->K)); b_free(&tmp); b_free(&tmp2); judge(c, &top); p_free(&top);
    for (i = 0; i < c->NP; ++i) {
        big lam = b_sub(&c->S[i + 1u], &c->S[i]); poly src = p_copy(&c->P[i]), ch;
        if (i == 0u) { poly q = p_new(src.n - 1u); for (k = 1; k < src.n; ++k) set(&q.c[k - 1u], b_copy(&src.c[k])); p_free(&src); src = q; }
        ch = cheb_h(&lam, 1, &src); judge(c, &ch); p_free(&ch); p_free(&src); b_free(&lam);
    }
}

/* ---------------------------------------------------------------- Part B: the step to the function */
static int smoothing(const ctx *c) {
    big eps_inv = b_pow10(c->EPSDIG), em1 = b_sub(&eps_inv, &c->one), low_num = b_mul(&c->cnum, &em1), low_den = b_mul(&c->cden, &eps_inv);
    big p10 = b_pow10(c->BEXP), r10 = b_pow10(c->REXP), l = b_mul(&low_num, &p10), rr = b_mul(&c->bound, &low_den);
    big l2 = b_mul(&c->bound, &r10), r2 = b_mul(&c->record, &p10);
    int rho_ok = !em1.neg && em1.n > 0u;                        /* 1 - eps > 0 */
    int smooth_ok = !c->bound.neg && b_lt(&rr, &l);             /* (1 - eps)(cnum / cden) > bound / 10^P */
    int record_ok = !c->record.neg && b_lt(&r2, &l2);           /* bound / 10^P > record / 10^R */
    if (!c->print)
        printf("smoothing: eps=10^-%lu rho_positive=%d bound_improves=%d bound_exceeds_record=%d low_num_bits=%lu low_den_bits=%lu\n",
               (unsigned long)c->EPSDIG, rho_ok, smooth_ok, record_ok, (unsigned long)b_bits(&low_num), (unsigned long)b_bits(&low_den));
    b_free(&eps_inv); b_free(&em1); b_free(&low_num); b_free(&low_den); b_free(&p10); b_free(&r10);
    b_free(&l); b_free(&rr); b_free(&l2); b_free(&r2);
    return (!rho_ok) + (!smooth_ok) + (!record_ok);
}

int main(int argc, char **argv) {
    ctx *c = (ctx *)table(1, sizeof *c); int smooth_failures, bad;
    if (argc < 2) { fprintf(stderr, "usage: acorr_complete_check INPUT.txt [-p]\n"); return 2; }
    c->print = argc > 2 && strcmp(argv[2], "-p") == 0;
    c->f = fopen(argv[1], "r"); if (c->f == NULL) die("cannot open input");
    if (!read_input(c)) { printf("ACORR_COMPLETE_REFUSED sizes\n"); return 4; }
    if (!shape_ok(c)) { printf("ACORR_COMPLETE_REFUSED shape\n"); return 4; }
    make_jumps(c);
    if (!group_pairs(c)) return 4;
    mass_scalars(c);
    if (c->mh.neg || c->mh.n == 0u) { printf("ACORR_COMPLETE_REFUSED the mass is not positive\n"); return 4; }
    intervals(c);
    plateau_and_pieces(c);
    fclose(c->f);
    if (c->n_lists != c->NW) c->word_failures++;
    smooth_failures = smoothing(c);
    bad = c->failures || c->word_failures || smooth_failures;
    if (!c->print)
        printf("%s lists=%lu words=%lu pairs=%lu exact_failures=%lu word_failures=%lu min_word_slack_ppm=%llu smoothing_failures=%d\n",
               bad ? "ACORR_COMPLETE_REJECT" : "ACORR_COMPLETE_ACCEPT", (unsigned long)c->n_lists,
               (unsigned long)c->n_words, (unsigned long)c->pairs, (unsigned long)c->failures, (unsigned long)c->word_failures,
               (unsigned long long)c->min_slack_ppm, smooth_failures);
    return bad ? 1 : 0;
}
