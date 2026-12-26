/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Zero-axiom Lean 4.36.0 proofs: https://github.com/copull-ai/proofs */
/* Recompute the autocorrelation certificate using signed integers with
   32-bit limbs and 64-bit products. No external arithmetic library.
   This independent program uses jumps of polynomials at the knots, groups
   their products by pair difference, and converts the resulting polynomials
   to Chebyshev coefficients without packing. For each list it checks
   c[0] >= sum_{k > 0} |c[k]| and a sufficient leading-word inequality.
   --leads prints the reconstructed envelopes for comparison with the Lean
   literals. --strengthened recomputes at c + 10^-80 for the smoothing proof.

   Run: acorr_check witness.json [--leads | --strengthened]
   The reader accepts this fixed schema and key order only. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>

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
/* |a| >> e as a 64-bit word; the caller makes sure it fits */
static uint64_t b_word_at(const big *a, size_t e) {
    size_t w = e / 32u, s = e % 32u, i; uint64_t lo = 0, hi = 0;
    for (i = 0; i < 3u; ++i) {
        uint64_t v = w + i < a->n ? (uint64_t)a->d[w + i] : 0u;
        if (i == 0u) lo |= v; else if (i == 1u) lo |= v << 32; else hi = v;
    }
    return s == 0u ? lo : (lo >> s) | (hi << (64u - s));
}
static big b_div_small(const big *a, uint32_t q) {      /* exact quotients only are used */
    big r; size_t i; uint64_t rem = 0;
    r.neg = a->neg; r.n = a->n; r.d = limbs(a->n);
    for (i = a->n; i-- > 0u;) { rem = (rem << 32) | a->d[i]; r.d[i] = (uint32_t)(rem / q); rem %= q; }
    if (rem != 0u) die("inexact division");
    b_trim(&r); return r;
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

/* The witness has at most 97 decimal digits in any integer. Limit the
   reader to 128, keep leading zeros out and reject truncated arrays. */
static int token(FILE *f) {
    int c;
    do { c = fgetc(f); } while (c == ' ' || c == '\n' || c == '\r' || c == '\t');
    return c;
}
static void expect(FILE *f, int c) {
    if (token(f) != c) die("unexpected token in witness");
}
static void key(FILE *f, const char *name) {
    expect(f, '"');
    while (*name) if (fgetc(f) != *name++) die("missing or misplaced key");
    if (fgetc(f) != '"') die("unexpected key");
    expect(f, ':');
}
static big number(FILE *f, const char *expected) {
    int c = token(f), negative = c == '-';
    size_t i, n = 0;
    big r;
    if (negative) c = fgetc(f);
    if (negative && expected) die("unexpected negative field");
    r.neg = 0; r.n = 0; r.d = limbs(16u); /* 10^128 < 2^512 */
    do {
        uint64_t carry;
        if (++n > 128u || c < '0' || c > '9') die("invalid decimal integer");
        if (expected && c != *expected++) die("unexpected field value");
        carry = (uint64_t)(c - '0');
        for (i = 0; i < r.n; ++i) {
            carry += 10u * (uint64_t)r.d[i];
            r.d[i] = (uint32_t)carry;
            carry >>= 32;
        }
        if (carry) r.d[r.n++] = (uint32_t)carry;
        c = fgetc(f);
        if (!r.n) break;
    } while (c >= '0' && c <= '9');
    if (expected && *expected) die("truncated constant");
    if (ungetc(c, f) == EOF) die("short integer");
    if (r.n) r.neg = negative;
    return r;
}
static void constant(FILE *f, const char *name, const char *value) {
    big x;
    key(f, name);
    x = number(f, value);
    b_free(&x);
    expect(f, ',');
}
static void read_grid(FILE *f, big *grid, size_t count, const big *t0, size_t qb) {
    size_t i;
    expect(f, '[');
    for (i = 0; i < count; ++i) {
        big m, j, a, b;
        if (i) expect(f, ',');
        expect(f, '[');
        m = number(f, NULL);
        expect(f, ',');
        j = number(f, NULL);
        expect(f, ']');
        a = b_mul(&m, t0); b = b_shl(&j, qb);
        grid[i] = b_add(&a, &b);
        b_free(&m); b_free(&j); b_free(&a); b_free(&b);
    }
    expect(f, ']'); expect(f, ',');
}

typedef struct {
    size_t lists, words, max_bits;
    int print;
} summary;

static void judge(const poly *c, summary *out) {
    big sum = b_zero();
    size_t k, e;
    uint64_t h0, acc = 0;
    if (!c->n || c->c[0].neg || !c->c[0].n) die("nonpositive leading coefficient");
    for (k = 1; k < c->n; ++k) {
        big a = c->c[k]; /* read-only view of the magnitude */
        a.neg = 0;
        set(&sum, b_add(&sum, &a));
    }
    if (cmp_abs(&sum, &c->c[0]) > 0) die("failed exact Chebyshev bound");
    b_free(&sum);
    e = b_bits(&c->c[0]);
    if (e > out->max_bits) out->max_bits = e;
    e = e > 62u ? e - 62u : 0u;
    h0 = b_word_at(&c->c[0], e);
    if (out->print) printf("%zu %" PRIu64, e, h0);
    for (k = 1; k < c->n; ++k) {
        uint64_t h = b_word_at(&c->c[k], e);
        /* Exact dominance above implies each magnitude is at most c[0].
           Each tail coefficient is strictly below (h+1) * 2^e. */
        if (h >= UINT64_MAX - acc) die("leading words exceed 64 bits");
        acc += h + 1u;
        if (out->print) printf(" %" PRIu64, h);
    }
    if (acc > h0) die("failed leading-word bound");
    if (out->print) putchar('\n');
    out->lists++;
    out->words += c->n;
}

int main(int argc, char **argv) {
    const size_t QB = 158, D = 32, NLAT = 19, NP = 18, ND = 32, N = 65;
    size_t i, j, k, r, pairs = 0;
    int stronger = argc == 3 && strcmp(argv[2], "--strengthened") == 0;
    summary out = {0, 0, 0, 0};
    FILE *f;
    big T0, A, cnum, cden, one, *S, *dl, *fact, F, mh, K, sc, aterm, tmp, tmp2, zero;
    poly *P, *J, *al, *be, *grp, run;
    out.print = argc == 3 && strcmp(argv[2], "--leads") == 0;
    if (argc != 2 && !out.print && !stronger) {
        fprintf(stderr, "usage: acorr_check witness.json [--leads | --strengthened]\n");
        return 2;
    }
    f = fopen(argv[1], "r");
    if (!f) die("cannot open witness");
    expect(f, '{'); constant(f, "QB", "158");
    key(f, "T0"); T0 = number(f, NULL); expect(f, ',');
    constant(f, "BC", "320");
    key(f, "A"); A = number(f, NULL); expect(f, ',');
    constant(f, "D", "32");
    one = b_small(1); zero = b_zero();
    S = (big *)calloc(NLAT, sizeof *S); dl = (big *)calloc(ND, sizeof *dl);
    P = (poly *)calloc(NP, sizeof *P); J = (poly *)calloc(NLAT, sizeof *J);
    al = (poly *)calloc(NLAT, sizeof *al); be = (poly *)calloc(NLAT, sizeof *be); grp = (poly *)calloc(ND, sizeof *grp);
    fact = (big *)calloc(N + 2u, sizeof *fact);
    if (!S || !dl || !P || !J || !al || !be || !grp || !fact) die("out of memory");
    key(f, "lat"); read_grid(f, S, NLAT, &T0, QB);
    key(f, "pieces"); expect(f, '[');
    for (i = 0; i < NP; ++i) {
        P[i] = p_new(D + 1u);
        if (i) expect(f, ',');
        expect(f, '[');
        for (k = 0; k <= D; ++k) {
            big c;
            if (k) expect(f, ',');
            c = number(f, NULL);
            set(&P[i].c[k], b_shl(&c, QB * (D - k)));
            b_free(&c);
        }
        expect(f, ']');
    }
    expect(f, ']'); expect(f, ',');
    key(f, "deltas"); read_grid(f, dl, ND, &T0, QB);
    key(f, "cnum");
    cnum = number(f, "4103781957225154566209597054434251857438050263112890056497048678810129421334635");
    expect(f, ','); key(f, "cden");
    cden = number(f, "10000000000000000000000000000000000000000000000000000000000000000000000000000000");
    expect(f, '}');
    if (token(f) != EOF || ferror(f) || fclose(f) != 0) die("trailing data or read failure");
    if (stronger) {
        big ten = b_small(10);
        set(&cnum, b_mul(&cnum, &ten));
        set(&cnum, b_add(&cnum, &one));
        set(&cden, b_mul(&cden, &ten));
        b_free(&ten);
    }
    /* shape of the witness */
    {
        int ok = !T0.neg && cmp_abs(&S[0], &T0) == 0 && !S[0].neg && S[0].n > 0u;
        big top = b_shl(&one, QB);
        ok = ok && cmp_abs(&S[NLAT - 1u], &top) == 0 && !S[NLAT - 1u].neg;
        for (i = 0; i + 1u < NLAT; ++i) { tmp = b_sub(&S[i + 1u], &S[i]); ok = ok && !tmp.neg && tmp.n > 0u; b_free(&tmp); }
        ok = ok && !dl[0].neg && dl[0].n > 0u;
        for (i = 0; i + 1u < ND; ++i) { tmp = b_sub(&dl[i + 1u], &dl[i]); ok = ok && !tmp.neg && tmp.n > 0u; b_free(&tmp); }
        ok = ok && P[0].c[0].n == 0u && !A.neg && A.n > 0u && !cnum.neg && cnum.n > 0u && !cden.neg && cden.n > 0u;
        for (k = 1; k <= D; ++k) ok = ok && P[NP - 1u].c[k].n == 0u;
        /* No density knot may fall strictly inside a correlation cell.
           Beyond the last difference only the constant tail contributes. */
        for (i = 0; i < NP; ++i) {
            for (j = 0; j < ND; ++j) if (cmp_abs(&S[i], &dl[j]) == 0) break;
            if (j == ND) ok = 0;
        }
        if (cmp_abs(&dl[ND - 1u], &S[NP - 1u]) != 0) ok = 0;
        b_free(&top);
        if (!ok) { printf("ACORR_REFUSED shape\n"); return 4; }
    }
    fact[0] = b_small(1);
    for (i = 1; i <= N + 1u; ++i) { big q = b_small((int64_t)i); fact[i] = b_mul(&fact[i - 1u], &q); b_free(&q); }
    F = b_copy(&fact[D + 1u]);
    /* jumps J_i = P_i - P_(i-1)(. + S_i - S_(i-1)) and their weighted copies */
    for (i = 0; i < NLAT; ++i) {
        poly cur = i < NP ? p_copy(&P[i]) : p_new(0);
        if (i > 0u) {
            big h = b_sub(&S[i], &S[i - 1u]), m1 = b_small(-1); poly sh = p_shift(&h, &P[i - 1u]), ng = p_scale(&m1, &sh);
            J[i] = p_add(&cur, &ng); p_free(&sh); p_free(&ng); p_free(&cur); b_free(&h); b_free(&m1);
        } else J[i] = cur;
        al[i] = p_new(J[i].n); be[i] = p_new(J[i].n);
        for (k = 0; k < J[i].n; ++k) {
            set(&al[i].c[k], b_mul(&fact[k], &J[i].c[k]));
            set(&be[i].c[k], b_mul(&fact[k], &J[i].c[k])); if ((k & 1u) && be[i].c[k].n) be[i].c[k].neg = !be[i].c[k].neg;
        }
    }
    /* pair kernels, summed by difference */
    for (i = 0; i < ND; ++i) grp[i] = p_new(0);
    for (i = 0; i < NLAT; ++i)
        for (j = 0; j < i; ++j) {
            big d = b_sub(&S[i], &S[j]); poly c = p_mul(&al[i], &be[j]), kk = p_new(c.n + 1u), s; size_t hit = ND;
            for (k = 0; k < c.n; ++k) {         /* weight N! / (k + 1)! */
                big wt = b_copy(&fact[N]); size_t q;
                for (q = 2; q <= k + 1u; ++q) { big t = b_div_small(&wt, (uint32_t)q); b_free(&wt); wt = t; }
                set(&kk.c[k + 1u], b_mul(&wt, &c.c[k])); b_free(&wt);
            }
            for (r = 0; r < ND; ++r) { tmp = b_sub(&d, &dl[r]); if (tmp.n == 0u) hit = r; b_free(&tmp); }
            if (hit == ND) { printf("ACORR_REFUSED a pair difference is not listed\n"); return 4; }
            s = p_add(&grp[hit], &kk); p_free(&grp[hit]); grp[hit] = s; pairs++;
            p_free(&c); p_free(&kk); b_free(&d);
        }
    for (r = 0; r < ND; ++r) if (grp[r].n == 0u) { printf("ACORR_REFUSED a listed difference has no pair\n"); return 4; }
    /* mass and the scalars  K = cnum N! Mhat^2,  sc = cden F^2 2^QB,  aterm = N! A 2^(QB D + QB) */
    tmp = b_mul(&F, &A); mh = b_shl(&tmp, QB * D + QB); b_free(&tmp);
    for (i = 0; i < NP; ++i) {
        big lam = b_sub(&S[i + 1u], &S[i]), h = b_zero();
        for (k = D + 1u; k-- > 0u;) {
            big fk = b_div_small(&F, (uint32_t)(k + 1u)), t1 = b_mul(&h, &lam), t2 = b_mul(&fk, &P[i].c[k]);
            set(&h, b_add(&t1, &t2)); b_free(&fk); b_free(&t1); b_free(&t2);
        }
        tmp = b_mul(&h, &lam); set(&mh, b_add(&mh, &tmp)); b_free(&tmp); b_free(&h); b_free(&lam);
    }
    if (!mh.n || mh.neg) die("nonpositive mass");
    tmp = b_mul(&mh, &mh); tmp2 = b_mul(&cnum, &fact[N]); K = b_mul(&tmp2, &tmp); b_free(&tmp); b_free(&tmp2);
    tmp = b_mul(&F, &F); tmp2 = b_mul(&cden, &tmp); sc = b_shl(&tmp2, QB); b_free(&tmp); b_free(&tmp2);
    tmp = b_mul(&fact[N], &A); aterm = b_shl(&tmp, QB * D + QB); b_free(&tmp);
    /* intervals, from the largest difference down */
    run = p_new(0);
    for (r = ND; r-- > 0u;) {
        const big *hi = &dl[r], *lo = r > 0u ? &dl[r - 1u] : &zero; poly phi, R, t; big w = b_sub(hi, lo), mK = b_neg(&K);
        if (r + 1u < ND) { big h = b_sub(hi, &dl[r + 1u]); poly sh = p_shift(&h, &run); p_free(&run); run = sh; b_free(&h); }
        t = p_add(&run, &grp[r]); p_free(&run); run = t;
        phi = p_copy(&run);
        tmp = b_sub(lo, &S[0]);
        if (!tmp.neg) {                                  /* lo >= S_0: add a b(t) */
            size_t best = 0; big h; poly sh, scd;
            for (k = 0; k + 1u < NLAT; ++k) { big q = b_sub(lo, &S[k]); if (!q.neg) best = k; b_free(&q); }
            h = b_sub(hi, &S[best]); sh = p_shift(&h, &P[best]); scd = p_scale(&aterm, &sh);
            t = p_add(&phi, &scd); p_free(&phi); phi = t; p_free(&sh); p_free(&scd); b_free(&h);
        }
        b_free(&tmp);
        R = p_scale(&sc, &phi); set(&R.c[0], b_add(&R.c[0], &mK));
        tmp = b_sub(hi, &S[0]);
        if (tmp.n == 0u) {                               /* the interval that ends at t0: R = R(0) + (-Z)(-Q(Z)) */
            poly r0 = p_new(1), q = p_new(R.n - 1u), c; big m1 = b_small(-1);
            set(&r0.c[0], b_copy(&R.c[0]));
            for (k = 1; k < R.n; ++k) set(&q.c[k - 1u], b_mul(&m1, &R.c[k]));
            judge(&r0, &out); c = cheb_h(&w, -1, &q); judge(&c, &out);
            p_free(&r0); p_free(&q); p_free(&c); b_free(&m1);
        } else { poly c = cheb_h(&w, -1, &R); judge(&c, &out); p_free(&c); }
        b_free(&tmp); p_free(&phi); p_free(&R); b_free(&w); b_free(&mK);
    }
    /* plateau (1 - t0, 1]: Phi = a b */
    { poly c = p_new(1); tmp = b_mul(&sc, &aterm); tmp2 = b_mul(&tmp, &P[NP - 1u].c[0]); set(&c.c[0], b_sub(&tmp2, &K));
      b_free(&tmp); b_free(&tmp2); judge(&c, &out); p_free(&c); }
    /* b >= 0 on every piece, the first one divided by u */
    for (i = 0; i < NP; ++i) {
        big lam = b_sub(&S[i + 1u], &S[i]); poly src = p_copy(&P[i]), c;
        if (i == 0u) { poly q = p_new(src.n - 1u); for (k = 1; k < src.n; ++k) set(&q.c[k - 1u], b_copy(&src.c[k])); p_free(&src); src = q; }
        c = cheb_h(&lam, 1, &src); judge(&c, &out); p_free(&c); p_free(&src); b_free(&lam);
    }
    if (out.lists != 52u || out.words != 2706u || pairs != 171u) die("incomplete coverage");
    if (!out.print)
        printf("ACORR_ACCEPT target=%s lists=%zu words=%zu pairs=%zu max_bits=%zu\n",
               stronger ? "c+1e-80" : "c", out.lists, out.words, pairs, out.max_bits);
    for (i = 0; i < NP; ++i) p_free(&P[i]);
    for (i = 0; i < NLAT; ++i) {
        b_free(&S[i]); p_free(&J[i]); p_free(&al[i]); p_free(&be[i]);
    }
    for (i = 0; i < ND; ++i) { b_free(&dl[i]); p_free(&grp[i]); }
    for (i = 0; i <= N + 1u; ++i) b_free(&fact[i]);
    free(S); free(dl); free(P); free(J); free(al); free(be); free(grp); free(fact);
    b_free(&T0); b_free(&A); b_free(&cnum); b_free(&cden); b_free(&one); b_free(&zero);
    b_free(&F); b_free(&mh); b_free(&K); b_free(&sc); b_free(&aterm); p_free(&run);
    return fflush(stdout) == 0 && !ferror(stdout) ? 0 : 1;
}
