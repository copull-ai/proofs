/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/*
 * Exact Bernstein replay of the fixed autocorrelation witness.
 * Run from certificates/autocorrelation after compiling with cc -O2 -std=c99.
 * Optional: --self-test --compare-leads PATH --check-complete
 * Both Lean sources and the complete input are always checked as data.
 * No Lean process runs. This checks finite integer identities and inequalities.
 * The analytic passage from the measure to a continuous function is in README.md.
 *
 * The integer, polynomial and SHA-256 helpers below are shared with the public
 * acorr_complete_check.c and scripts/verify_edition.c. The interval calculation
 * here uses direct overlap integrals and Bernstein coefficients.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ==================== Portable SHA-256 (FIPS 180-4) ==================== */

typedef struct {
    uint32_t h[8];
    uint32_t lo, hi;
    uint8_t bytes[64];
} Sha256Ctx;

static const uint32_t SHA_INIT[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint32_t SHA_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t sha_rotr(uint32_t x, unsigned r) {
    r &= 31u;
    return (x >> r) | (x << ((0u - r) & 31u));
}

static uint32_t sha_load_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) |
           ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
}

static void sha_store_be(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24u);
    p[1] = (uint8_t)(x >> 16u);
    p[2] = (uint8_t)(x >> 8u);
    p[3] = (uint8_t)x;
}

static void sha_compress(Sha256Ctx *ctx) {
    uint32_t w[16];
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    unsigned j;
    for (j = 0u; j < 64u; ++j) {
        unsigned i = j & 15u;
        uint32_t t1, t2;
        if (j < 16u) {
            w[i] = sha_load_be(ctx->bytes + 4u * i);
        } else {
            uint32_t x = w[(i + 1u) & 15u];
            uint32_t y = w[(i + 14u) & 15u];
            uint32_t s0 = sha_rotr(x, 7u) ^ sha_rotr(x, 18u) ^ (x >> 3u);
            uint32_t s1 = sha_rotr(y, 17u) ^ sha_rotr(y, 19u) ^ (y >> 10u);
            w[i] += s0 + w[(i + 9u) & 15u] + s1;
        }
        t1 = h + (sha_rotr(e, 6u) ^ sha_rotr(e, 11u) ^ sha_rotr(e, 25u)) +
             ((e & f) ^ (~e & g)) + SHA_K[j] + w[i];
        t2 = (sha_rotr(a, 2u) ^ sha_rotr(a, 13u) ^ sha_rotr(a, 22u)) +
             ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    unsigned i;
    for (i = 0u; i < 8u; ++i) ctx->h[i] = SHA_INIT[i];
    ctx->lo = 0u;
    ctx->hi = 0u;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t n) {
    unsigned i = (unsigned)(ctx->lo & 63u);
    while (n > 0u) {
        size_t chunk = n > 0x10000000u ? 0x10000000u : n;
        uint32_t lo = ctx->lo + (uint32_t)chunk;
        ctx->hi += (uint32_t)(lo < ctx->lo);
        ctx->lo = lo;
        n -= chunk;
        while (chunk-- > 0u) {
            ctx->bytes[i++] = *data++;
            if (i == 64u) {
                sha_compress(ctx);
                i = 0u;
            }
        }
    }
}

static void sha256_final_hex(Sha256Ctx *ctx, char out_hex[65]) {
    static const char HEX[] = "0123456789abcdef";
    uint8_t digest[32];
    unsigned i = (unsigned)(ctx->lo & 63u);
    ctx->bytes[i++] = 0x80u;
    if (i > 56u) {
        while (i < 64u) ctx->bytes[i++] = 0u;
        sha_compress(ctx);
        i = 0u;
    }
    while (i < 56u) ctx->bytes[i++] = 0u;
    sha_store_be(ctx->bytes + 56u, (ctx->hi << 3u) | (ctx->lo >> 29u));
    sha_store_be(ctx->bytes + 60u, ctx->lo << 3u);
    sha_compress(ctx);
    for (i = 0u; i < 8u; ++i) sha_store_be(digest + 4u * i, ctx->h[i]);
    for (i = 0u; i < 32u; ++i) {
        out_hex[2u * i] = HEX[(digest[i] >> 4u) & 0xfu];
        out_hex[2u * i + 1u] = HEX[digest[i] & 0xfu];
    }
    out_hex[64] = '\0';
}

static void sha256_bytes_hex(const uint8_t *data, size_t n, char out_hex[65]) {
    Sha256Ctx ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, n);
    sha256_final_hex(&ctx, out_hex);
}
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
static big b_pow10(size_t e) { big r = b_small(1), ten = b_small(10); size_t i; for (i = 0; i < e; ++i) { big t = b_mul(&r, &ten); b_free(&r); r = t; } b_free(&ten); return r; }
/* a < b for signed values */
static int b_lt(const big *a, const big *b) { big d = b_sub(a, b); int r = d.neg && d.n > 0u; b_free(&d); return r; }

static int equal(const big *a, const big *b)
{
    return a->neg == b->neg && cmp_abs(a, b) == 0;
}

static void require(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "BERNSTEIN_REJECT %s\n", why);
        exit(1);
    }
}

static void add_product(big *acc, const big *a, const big *b)
{
    big t = b_mul(a, b);
    set(acc, b_add(acc, &t));
    b_free(&t);
}

static big times_small(const big *a, int64_t k)
{
    big v = b_small(k), t = b_mul(a, &v);
    b_free(&v);
    return t;
}

/* The dimensions are fixed. No array length or exponent comes from input. */
enum { D = 32, QB = 158, DEG = 65, PIECES = 18, KNOTS = 19,
       DIFFS = 32, CELLS = 33, LISTS = 52, WORDS = 2706, LIMIT = 9 };
static const char NUM[] =
    "4103781957225154566209597054434251857438050263112890056497048678810129421334635";
static const char WIT_HASH[] =
    "06a50a96968b21360595af5dbe0a90c8f92a09227d8b105a08d5dfea45f4469a";
static const char FIRST_HASH[] =
    "1745851331e99b66634b582efdc3ccb8e507a2df0575231b8c84f0b1136b63fe";
static const char SECOND_HASH[] =
    "82ed15ea5a8843df08ce66c5d049761f92ed947220e8daa76011fef02a404819";

typedef struct {
    big knot[KNOTS], delta[DIFFS], width[PIECES], atom, cnum, cden, qnum, qden;
    poly density[PIECES];
} Witness;

typedef struct {
    char *data;
    const char *pos;
    char hash[65];
} Text;

static Text read_text(const char *path, const char *digest)
{
    const size_t cap = 1048576u;
    FILE *f = fopen(path, "rb");
    Text t;
    size_t n;
    if (!f) die("cannot open input file");
    t.data = (char *)malloc(cap + 1u);
    if (!t.data) die("out of memory");
    n = fread(t.data, 1u, cap + 1u, f);
    if (ferror(f) || fclose(f) != 0) die("input read failure");
    require(n > 0u && n <= cap && !memchr(t.data, 0, n), "invalid text file");
    t.data[n] = '\0';
    t.pos = t.data;
    sha256_bytes_hex((const uint8_t *)t.data, n, t.hash);
    if (digest) require(strcmp(t.hash, digest) == 0, "source digest");
    return t;
}

static void prefix(Text *t, const char *s, const char *why)
{
    size_t n = strlen(s);
    require(!strncmp(t->pos, s, n), why);
    t->pos += n;
}

static void spaces(Text *t)
{
    while (*t->pos && strchr(" \t\r\n", *t->pos)) t->pos++;
}

static void eat(Text *t, const char *s)
{
    spaces(t);
    prefix(t, s, "literal structure");
}

static void unique_marker(Text *t, const char *s)
{
    const char *p = strstr(t->data, s);
    require(p && !strstr(p + 1, s), "missing or repeated marker");
    t->pos = p + strlen(s);
}

/* Both decimal JSON integers and hexadecimal natural literals are bounded
 * in length, independently of the size of the arithmetic during replay. */
static big integer(Text *t, unsigned base)
{
    big x = b_zero();
    int neg = 0;
    size_t digits = 0;
    spaces(t);
    if (base == 10u && *t->pos == '-') {
        neg = 1;
        t->pos++;
    }
    for (;;) {
        char c = *t->pos;
        int d;
        big a;
        if (c >= '0' && c <= '9') d = c - '0';
        else if (base == 16u && c >= 'a' && c <= 'f') d = c - 'a' + 10;
        else break;
        require(++digits <= 128u, "literal length");
        a = b_small(d);
        set(&x, times_small(&x, base));
        set(&x, b_add(&x, &a));
        b_free(&a);
        t->pos++;
    }
    require(digits > 0u && !(neg && !x.n), "integer literal");
    x.neg = neg;
    return x;
}

static void signed_literal(Text *t, const big *v)
{
    int neg;
    big x;
    spaces(t);
    neg = !strncmp(t->pos, "Int.negSucc", strlen("Int.negSucc"));
    eat(t, neg ? "Int.negSucc (nat_lit 0x" : "Int.ofNat (nat_lit 0x");
    x = integer(t, 16u);
    eat(t, ")");
    if (neg) {
        big one = b_small(1);
        set(&x, b_add(&x, &one));
        x.neg = 1;
        b_free(&one);
    }
    require(equal(v, &x), "different signed Lean literal");
    b_free(&x);
}

/* Match canonical signed hexadecimal output directly, including zero and
 * the high word without leading zeroes. */
static void hex_integer(Text *t, const big *x)
{
    size_t i;
    if (!x->n) prefix(t, "0", "complete zero");
    if (x->neg) prefix(t, "-", "complete sign");
    for (i = x->n; i-- > 0u;) {
        char tmp[16];
        int n = snprintf(tmp, sizeof tmp, i + 1u == x->n ? "%" PRIx32 : "%08" PRIx32, x->d[i]);
        require(n > 0 && (size_t)n < sizeof tmp, "hexadecimal formatting");
        prefix(t, tmp, "complete integer");
    }
}

static void canonical_word(Text *t, uint64_t x, int hex)
{
    char buf[32];
    int n = snprintf(buf, sizeof buf, hex ? "%" PRIx64 : "%" PRIu64, x);
    require(n > 0 && (size_t)n < sizeof buf, "word formatting");
    prefix(t, buf, "leading table value");
}

static uint64_t word(Text *t)
{
    uint64_t x = 0;
    size_t n = 0;
    spaces(t);
    while (*t->pos >= '0' && *t->pos <= '9') {
        uint64_t d = (uint64_t)(*t->pos - '0');
        require(x <= (UINT64_MAX - d) / 10u, "word overflow");
        x = x * 10u + d;
        n++;
        t->pos++;
    }
    require(n > 0u, "missing word");
    return x;
}

static void compare_table(Text *lean, Text *table, int complete)
{
    size_t i, total = 0;
    unique_marker(lean, "noncomputable def leads : List Lead := [");
    for (i = 0; i < LISTS; ++i) {
        uint64_t exponent, values[DEG + 1];
        size_t n = 0, j;
        if (i) eat(lean, ",");
        eat(lean, "\xe2\x9f\xa8");
        exponent = word(lean);
        eat(lean, ", nat_lit");
        values[n++] = word(lean);
        eat(lean, ",");
        eat(lean, "[");
        for (;;) {
            spaces(lean);
            if (*lean->pos == ']') break;
            if (n > 1u) eat(lean, ",");
            eat(lean, "nat_lit");
            require(n < DEG + 1u, "leading table width");
            values[n++] = word(lean);
        }
        eat(lean, "]\xe2\x9f\xa9");
        total += n;
        if (table) {
            canonical_word(table, exponent, 0);
            if (complete) {
                prefix(table, " ", "complete row spacing");
                canonical_word(table, n, 0);
            }
            for (j = 0; j < n; ++j) {
                prefix(table, " ", "table column spacing");
                canonical_word(table, values[j], complete);
            }
            prefix(table, "\n", "table row ending");
        }
    }
    eat(lean, "]");
    require(total == WORDS, "leading table shape");
    if (table) require(!*table->pos, "trailing table data");
}

typedef struct { Text *json, *a, *b, *complete; } Sources;

static void fields(Sources *s, const char *json, const char *lean)
{
    eat(s->json, json);
    eat(s->a, lean);
    eat(s->b, lean);
}

static big read_value(Sources *s)
{
    big v = integer(s->json, 10u);
    signed_literal(s->a, &v);
    signed_literal(s->b, &v);
    return v;
}

static void read_grid(Sources *s, big *out, size_t count, const big *t0)
{
    size_t i;
    for (i = 0; i < count; ++i) {
        big m, j, a, b;
        if (i) fields(s, ",", ",");
        fields(s, "[", "(");
        m = read_value(s);
        fields(s, ",", ",");
        j = read_value(s);
        fields(s, "]", ")");
        hex_integer(s->complete, &m);
        prefix(s->complete, " ", "complete grid spacing");
        hex_integer(s->complete, &j);
        prefix(s->complete, "\n", "complete grid ending");
        a = b_mul(&m, t0);
        b = b_shl(&j, QB);
        out[i] = b_add(&a, &b);
        b_free(&a); b_free(&b); b_free(&m); b_free(&j);
    }
    fields(s, "]", "]");
}

static void read_pieces(Sources *s, Witness *w)
{
    size_t i, j;
    fields(s, ", \"pieces\": [", "pieces := [");
    for (i = 0; i < PIECES; ++i) {
        if (i) fields(s, ",", ",");
        fields(s, "[", "[");
        w->density[i] = p_new(D + 1u);
        for (j = 0; j <= D; ++j) {
            big v;
            if (j) fields(s, ",", ",");
            v = read_value(s);
            if (j) prefix(s->complete, " ", "complete piece spacing");
            hex_integer(s->complete, &v);
            set(&w->density[i].c[j], b_shl(&v, QB * (D - j)));
            b_free(&v);
        }
        fields(s, "]", "]");
        prefix(s->complete, "\n", "complete piece ending");
    }
    fields(s, "]", "]");
}

static void witness_start(Text *lean)
{
    unique_marker(lean, "noncomputable def boundNum : Nat := nat_lit ");
    prefix(lean, NUM, "Lean numerator");
    prefix(lean, "\n", "Lean numerator ending");
    unique_marker(lean, "noncomputable def wit : Witness where");
    eat(lean, "wd := 12096");
    eat(lean, "qb := 158");
    eat(lean, "deg := 32");
    eat(lean, "t0 :=");
}

static void read_witness(Sources *s, Witness *w)
{
    Text *t = s->complete;
    big t0, spike, one = b_small(1), exact = b_pow10(79u);
    Text num;
    num.pos = NUM;
    w->cnum = integer(&num, 10u);
    w->cden = b_copy(&exact);
    w->qnum = times_small(&w->cnum, 10);
    set(&w->qnum, b_add(&w->qnum, &one));
    w->qden = times_small(&w->cden, 10);
    witness_start(s->a);
    witness_start(s->b);
    eat(s->json, "{\"QB\": 158, \"T0\":");
    t0 = read_value(s);
    fields(s, ", \"BC\": 320, \"A\":", "spike :=");
    spike = read_value(s);
    w->atom = b_shl(&spike, QB * D);
    prefix(t, "158 32 320 19 18 32 52 80 79\n", "complete header");
    hex_integer(t, &w->cnum);
    prefix(t, "\n", "complete numerator ending");
    hex_integer(t, &t0);
    prefix(t, " ", "complete scalar spacing");
    hex_integer(t, &spike);
    prefix(t, " ", "complete scalar spacing");
    hex_integer(t, &w->qnum);
    prefix(t, " ", "complete scalar spacing");
    hex_integer(t, &w->qden);
    prefix(t, "\n", "complete scalar ending");
    fields(s, ", \"D\": 32, \"lat\": [", "lat := [");
    read_grid(s, w->knot, KNOTS, &t0);
    read_pieces(s, w);
    fields(s, ", \"deltas\": [", "deltas := [");
    read_grid(s, w->delta, DIFFS, &t0);
    fields(s, ", \"cnum\":", "cnum := Int.ofNat");
    eat(s->json, NUM);
    eat(s->a, "boundNum");
    eat(s->b, "(10 * boundNum + 1)");
    fields(s, ", \"cden\":", "cden := Int.ofNat");
    eat(s->a, "(10 ^ 79)");
    eat(s->b, "(10 ^ 80)");
    eat(s->a, "/-- Leading words");
    eat(s->b, "/-- Leading words");
    set(&exact, integer(s->json, 10u));
    require(equal(&exact, &w->cden), "target denominator");
    eat(s->json, "}");
    spaces(s->json);
    require(!*s->json->pos, "trailing witness data");
    require(equal(&t0, &w->knot[0]), "first knot");
    b_free(&t0); b_free(&spike); b_free(&one); b_free(&exact);
}

/* Integer basis conversions. The largest Pascal coefficient used has row 65.
 * Store it in a signed word and guard the additions explicitly. */
typedef struct {
    int64_t choose[DEG + 1][DEG + 1];
    big fact[DEG + 1];
} Constants;

static void constants(Constants *a)
{
    size_t i, k;
    a->fact[0] = b_small(1);
    a->choose[0][0] = 1;
    for (i = 1; i <= DEG; ++i) {
        a->fact[i] = times_small(&a->fact[i - 1u], (int64_t)i);
        a->choose[i][0] = 1;
        a->choose[i][i] = 1;
        for (k = 1; k < i; ++k) {
            int64_t x = a->choose[i - 1u][k - 1u], y = a->choose[i - 1u][k];
            require(x <= INT64_MAX - y, "binomial overflow");
            a->choose[i][k] = x + y;
        }
    }
}

static big evaluate(const poly *p, const big *x)
{
    size_t i;
    big result = b_zero();
    for (i = p->n; i-- > 0u;) {
        set(&result, b_mul(x, &result));
        set(&result, b_add(&result, &p->c[i]));
    }
    return result;
}

static void accumulate(poly *p, const poly *q, int subtract)
{
    size_t i;
    require(p->n >= q->n, "polynomial size");
    for (i = 0; i < q->n; ++i) {
        big *a = &p->c[i];
        set(a, subtract ? b_sub(a, &q->c[i]) : b_add(a, &q->c[i]));
    }
}

/* Each midpoint step clears one common denominator 2^n, preserving signs.
 * Negative endpoints and an exhausted subdivision limit are separate results. */
typedef struct { size_t leaves, max_depth, zero; } Count;
enum { PROVED, NEGATIVE, UNRESOLVED };

static int visit(poly *b, size_t depth, size_t limit, Count *count)
{
    size_t n = b->n - 1u, k, row;
    int bad = 0, zero = 0, status;
    poly left, right;
    if (b->c[0].neg || b->c[n].neg) return NEGATIVE;
    for (k = 0; k <= n; ++k) {
        if (b->c[k].neg) bad = 1;
        if (!b->c[k].n) zero = 1;
    }
    if (!bad) {
        count->leaves++;
        if (count->max_depth < depth) count->max_depth = depth;
        if (zero) count->zero++;
        return PROVED;
    }
    if (depth >= limit) return UNRESOLVED;
    left = p_new(n + 1u);
    right = p_new(n + 1u);
    for (row = 0; row <= n; ++row) {
        size_t last = n - row;
        set(&left.c[row], b_shl(&b->c[0], last));
        set(&right.c[last], b_shl(&b->c[last], last));
        for (k = 0; k < last; ++k)
            set(&b->c[k], b_add(&b->c[k], &b->c[k + 1u]));
    }
    status = visit(&left, depth + 1u, limit, count);
    if (status == PROVED) status = visit(&right, depth + 1u, limit, count);
    p_free(&left); p_free(&right);
    return status;
}

/* On [0,h], multiply Bernstein coefficients by n!. The contribution of
 * x^k to coefficient j has weight h^k k! (n-k)! choose(j,k), for k <= j. */
static int certify(const Constants *a, const poly *p, const big *h, size_t limit, Count *count)
{
    size_t n = p->n - 1u, k, j;
    poly b = p_new(n + 1u);
    big power = b_small(1);
    int status;
    require(n <= DEG && h->n && !h->neg, "Bernstein interval");
    for (k = 0; k <= n; ++k) {
        big weight = b_mul(&a->fact[k], &a->fact[n - k]);
        big v = b_mul(&p->c[k], &power);
        set(&v, b_mul(&weight, &v));
        for (j = k; j <= n; ++j) {
            big term = times_small(&v, a->choose[j][k]);
            set(&b.c[j], b_add(&b.c[j], &term));
            b_free(&term);
        }
        b_free(&weight); b_free(&v);
        set(&power, b_mul(h, &power));
    }
    b_free(&power);
    status = visit(&b, 0, limit, count);
    p_free(&b);
    return status;
}

/* For pieces of degree d, F = (2d+1)!. Entry q is
 * F times the integral of u^q p(u) from 0 to h. */
static poly moments(const Constants *a, const poly *p, const big *h)
{
    size_t n = 2u * p->n - 1u, k, q;
    poly powers = p_new(n), m = p_new(p->n);
    big power = b_small(1);
    for (k = 1; k <= n; ++k) {
        big factor = b_div_small(&a->fact[n], (uint32_t)k);
        set(&power, b_mul(h, &power));
        set(&powers.c[k - 1u], b_mul(&factor, &power));
        b_free(&factor);
    }
    for (q = 0; q < p->n; ++q)
        for (k = 0; k < p->n; ++k)
            add_product(&m.c[q], &p->c[k], &powers.c[q + k]);
    b_free(&power);
    p_free(&powers);
    return m;
}

/* F times the integral with a fixed upper endpoint, using the binomial
 * expansion of the second factor p(u +/- z). */
static poly fixed_end(const Constants *a, const poly *m, const poly *p, int minus)
{
    size_t k, j;
    poly out = p_new(2u * p->n);
    for (k = 0; k < p->n; ++k) {
        for (j = k; j < p->n; ++j) {
            big factor = times_small(&p->c[j], a->choose[j][k]);
            add_product(&out.c[k], &factor, &m->c[j - k]);
            b_free(&factor);
        }
        if (minus && (k & 1u) && out.c[k].n) out.c[k].neg = !out.c[k].neg;
    }
    return out;
}

/* F times the integral of p(v-z) q(v) from 0 to z. The product of
 * (-1)^i i! p_i and j! q_j contributes at k=i+j+1 with multiplier F/k!. */
static poly wedge(const Constants *a, const poly *p, const poly *q)
{
    size_t n = 2u * p->n - 1u, i;
    poly u = p_new(p->n), v = p_new(q->n), prod, out = p_new(n + 1u);
    big factor = b_small(1);
    for (i = 0; i < p->n; ++i) {
        set(&u.c[i], b_mul(&a->fact[i], &p->c[i]));
        set(&v.c[i], b_mul(&a->fact[i], &q->c[i]));
        if ((i & 1u) && u.c[i].n) u.c[i].neg = !u.c[i].neg;
    }
    prod = p_mul(&u, &v);
    for (i = n; i > 0u; --i) {
        set(&out.c[i], b_mul(&factor, &prod.c[i - 1u]));
        set(&factor, times_small(&factor, (int64_t)i));
    }
    require(equal(&factor, &a->fact[n]), "factorial recurrence");
    b_free(&factor);
    p_free(&prod); p_free(&u); p_free(&v);
    return out;
}

typedef struct { poly end_x, end_y, change; } Forms;

static Forms forms(const Constants *a, const poly *p, const poly *q,
                   const poly *mx, const poly *my)
{
    Forms f;
    f.end_x = fixed_end(a, mx, q, 0);
    f.end_y = fixed_end(a, my, p, 1);
    f.change = wedge(a, p, q);
    return f;
}

static void free_forms(Forms *f)
{
    p_free(&f->end_x); p_free(&f->end_y); p_free(&f->change);
}

/* Integrate p(u)q(u+z) between max(0,-z) and min(h_i,h_j-z).
 * In the v=u+z coordinate, the correction is subtracted at the upper
 * endpoint and added back at the lower endpoint if z is negative. */
static poly overlap(const Forms *f, int first_end, int negative)
{
    poly result = p_copy(first_end ? &f->end_x : &f->end_y);
    if (first_end && negative) accumulate(&result, &f->change, 0);
    if (!first_end && !negative) accumulate(&result, &f->change, 1);
    return result;
}

/* Verify that the listed differences are exactly all positive differences.
 * Merge them with the knots and zero to obtain every endpoint. */
static void partition(Witness *w, big *breaks)
{
    size_t i, j, k, n;
    int used[DIFFS] = {0};
    big one = b_small(1), top = b_shl(&one, QB);
    require(!w->atom.neg && w->atom.n, "atom");
    require(!w->knot[0].neg && w->knot[0].n && equal(&w->knot[PIECES], &top), "support");
    for (i = 0; i < PIECES; ++i) {
        require(b_lt(&w->knot[i], &w->knot[i + 1u]), "knot order");
        w->width[i] = b_sub(&w->knot[i + 1u], &w->knot[i]);
    }
    for (i = 1; i < DIFFS; ++i)
        require(b_lt(&w->delta[i - 1u], &w->delta[i]), "difference order");
    for (i = 0; i < KNOTS; ++i) {
        for (j = i + 1u; j < KNOTS; ++j) {
            big d = b_sub(&w->knot[j], &w->knot[i]);
            for (k = 0; k < DIFFS && !equal(&w->delta[k], &d); ++k) {}
            require(k < DIFFS, "missing difference");
            used[k] = 1;
            b_free(&d);
        }
    }
    for (i = 0; i < DIFFS; ++i) require(used[i], "extra difference");
    breaks[0] = b_zero();
    i = 0; j = 0; n = 0;
    while (i < KNOTS || j < DIFFS) {
        const big *x;
        if (i < KNOTS && (j == DIFFS || b_lt(&w->knot[i], &w->delta[j])))
            x = &w->knot[i++];
        else x = &w->delta[j++];
        if (!equal(&breaks[n], x)) {
            require(n < CELLS && b_lt(&breaks[n], x), "partition order");
            breaks[++n] = b_copy(x);
        }
    }
    require(n == CELLS && equal(&breaks[n], &top), "cell count");
    b_free(&one); b_free(&top);
}

static int inside(const big *lo, const big *x, const big *hi)
{
    return b_lt(lo, x) && b_lt(x, hi);
}

/* H = B t, B = 2^158, z = H - (knot[j]-knot[i]).
 * Add every nonempty pair integral to its local cell polynomial. */
static size_t add_pair(const Constants *a, const Witness *w, const poly *mm,
                       const big *breaks, poly *total, size_t i, size_t j)
{
    size_t k, count = 0;
    const big *hi = &w->width[i], *hj = &w->width[j];
    big zero = b_zero(), start = b_neg(hi), turn = b_sub(hj, hi);
    big d = b_sub(&w->knot[j], &w->knot[i]);
    Forms f = forms(a, &w->density[i], &w->density[j], &mm[i], &mm[j]);
    for (k = 0; k < CELLS; ++k) {
        big lo = b_sub(&breaks[k], &d), up = b_sub(&breaks[k + 1u], &d);
        if (b_lt(&lo, hj) && b_lt(&start, &up)) {
            poly piece, local;
            require(!inside(&lo, &start, &up) && !inside(&lo, &zero, &up) &&
                    !inside(&lo, &turn, &up) && !inside(&lo, hj, &up), "missing cut");
            piece = overlap(&f, !b_lt(&turn, &up), lo.neg);
            local = p_shift(&lo, &piece);
            accumulate(&total[k], &local, 0);
            p_free(&local); p_free(&piece);
            count++;
        }
        b_free(&lo); b_free(&up);
    }
    free_forms(&f);
    b_free(&zero); b_free(&start); b_free(&turn); b_free(&d);
    return count;
}

static void add_atom(const Witness *w, const big *lo, const big *up,
                     const big *factor, poly *p)
{
    size_t i = 0;
    big x;
    poly shifted, term;
    if (b_lt(lo, &w->knot[0])) {
        require(!b_lt(&w->knot[0], up), "missed support boundary");
        return;
    }
    while (i + 1u < PIECES && !b_lt(lo, &w->knot[i + 1u])) i++;
    require(!b_lt(&w->knot[i + 1u], up), "crossing a density knot");
    x = b_sub(lo, &w->knot[i]);
    shifted = p_shift(&x, &w->density[i]);
    term = p_scale(factor, &shifted);
    accumulate(p, &term, 0);
    p_free(&shifted); p_free(&term); b_free(&x);
}

/* F = 65!, T = 2^320 B^32. With unnormalized mass m, the scaled mass is
 * M = F B T m. The cell polynomial P includes the spike. The normalized
 * correlation is F B P / M^2, so the residual has integer coefficients. */
static void correlations(const Constants *a, const Witness *w, const big *breaks,
                         const big *fb, const big *atom_weight, const big *mass,
                         poly *total, Count *count)
{
    size_t k;
    big scale = b_mul(fb, &w->qden), mass2 = b_mul(mass, mass);
    big target = b_mul(&w->qnum, &mass2), last = b_zero();
    for (k = 0; k < CELLS; ++k) {
        const big *lo = &breaks[k], *up = &breaks[k + 1u];
        big h = b_sub(up, lo);
        poly *p = &total[k], residual;
        if (k) require(equal(&last, &p->c[0]), "bulk discontinuity");
        set(&last, evaluate(p, &h));
        add_atom(w, lo, up, atom_weight, p);
        residual = p_scale(&scale, p);
        set(&residual.c[0], b_sub(&residual.c[0], &target));
        require(certify(a, &residual, &h, LIMIT, count) == PROVED,
                "correlation Bernstein bounds");
        b_free(&h); p_free(&residual);
    }
    require(!last.n, "bulk tail");
    for (k = 1; k <= DEG; ++k) require(!total[CELLS - 1].c[k].n, "nonconstant tail");
    {
        /* This witness falls short of c + 10^(-40) on the last plateau. */
        big increment = b_pow10(39u), too_high = b_add(&w->cnum, &increment);
        big bound = b_mul(&too_high, &mass2);
        big scaled = b_mul(fb, &w->cden);
        big plateau = b_mul(&scaled, &total[CELLS - 1].c[0]);
        require(b_lt(&plateau, &bound), "larger threshold on plateau");
        b_free(&increment); b_free(&too_high); b_free(&bound); b_free(&scaled); b_free(&plateau);
    }
    b_free(&scale); b_free(&mass2); b_free(&target); b_free(&last);
}

static void decimal(const big *x, char *out, size_t cap)
{
    big w = b_copy(x);
    size_t n = 0, i;
    require(!w.neg, "negative decimal");
    do {
        uint64_t rem = 0;
        for (i = w.n; i-- > 0u;) {
            uint64_t value = (rem << 32) | w.d[i];
            rem = value % 10u;
            w.d[i] = (uint32_t)(value / 10u);
        }
        b_trim(&w);
        require(n + 1u < cap, "decimal length");
        out[n++] = (char)('0' + (int)rem);
    } while (w.n);
    out[n] = '\0';
    for (i = 0; i < n / 2u; ++i) {
        char c = out[i];
        out[i] = out[n - i - 1u];
        out[n - i - 1u] = c;
    }
    b_free(&w);
}

/* Two boxes of width 1/(2d), d=10^80, have total width 1/d.
 * Check (1 - 1/d) (qnum/d) - c with the denominator d^2 cleared. */
static void smoothing(const Witness *w, char *margin, size_t cap)
{
    big one = b_small(1), two = b_small(2), d = b_pow10(80u);
    big half_den = times_small(&d, 2), widths = b_mul(&two, &d);
    big stretch_num = b_sub(&d, &one), left = b_mul(&stretch_num, &w->qnum);
    big right = times_small(&w->cnum, 10), gap, check;
    require(equal(&d, &w->qden) && equal(&widths, &half_den) && b_lt(&one, &half_den),
            "smoothing support");
    require(!stretch_num.neg && stretch_num.n && b_lt(&stretch_num, &d), "stretch");
    set(&right, b_mul(&right, &d));
    gap = b_sub(&left, &right);
    check = b_sub(&d, &w->qnum);
    require(!gap.neg && gap.n && equal(&gap, &check), "smoothing margin");
    decimal(&gap, margin, cap);
    b_free(&one); b_free(&two); b_free(&d); b_free(&half_den); b_free(&widths);
    b_free(&stretch_num); b_free(&left); b_free(&right); b_free(&gap); b_free(&check);
}

typedef struct {
    Count density, correlation;
    size_t integrals;
    char margin[96];
} Report;

static void verify(const Constants *a, Witness *w, Report *r)
{
    size_t i, j;
    big breaks[CELLS + 1], fb = b_shl(&a->fact[DEG], QB);
    big atom_weight = b_mul(&fb, &w->atom), mass = b_copy(&atom_weight);
    poly mm[PIECES], total[CELLS];
    partition(w, breaks);
    for (i = 0; i < PIECES; ++i) {
        require(certify(a, &w->density[i], &w->width[i], LIMIT, &r->density) == PROVED,
                "density Bernstein bounds");
        mm[i] = moments(a, &w->density[i], &w->width[i]);
        set(&mass, b_add(&mass, &mm[i].c[0]));
    }
    require(!mass.neg && mass.n, "mass");
    for (i = 0; i < CELLS; ++i) total[i] = p_new(DEG + 1u);
    for (i = 0; i < PIECES; ++i)
        for (j = i; j < PIECES; ++j)
            r->integrals += add_pair(a, w, mm, breaks, total, i, j);
    require(r->integrals == 636u, "overlap count");
    correlations(a, w, breaks, &fb, &atom_weight, &mass, total, &r->correlation);
    require(r->density.leaves + r->correlation.leaves == 71u, "Bernstein leaves");
    require(r->density.max_depth <= 2u && r->correlation.max_depth <= 2u &&
            (r->density.max_depth == 2u || r->correlation.max_depth == 2u), "subdivision depth");
    smoothing(w, r->margin, sizeof r->margin);
    for (i = 0; i < PIECES; ++i) p_free(&mm[i]);
    for (i = 0; i < CELLS; ++i) p_free(&total[i]);
    for (i = 0; i <= CELLS; ++i) b_free(&breaks[i]);
    b_free(&fb); b_free(&atom_weight); b_free(&mass);
}

static void release_witness(Witness *w)
{
    size_t i;
    for (i = 0; i < PIECES; ++i) {
        p_free(&w->density[i]);
        b_free(&w->width[i]);
    }
    for (i = 0; i < KNOTS; ++i) b_free(&w->knot[i]);
    for (i = 0; i < DIFFS; ++i) b_free(&w->delta[i]);
    b_free(&w->atom); b_free(&w->cnum); b_free(&w->cden);
    b_free(&w->qnum); b_free(&w->qden);
}

/* Independent small examples. Rescale u by 3 and each cubic to
 * 27 p(u/3), retaining exact integer arithmetic for shifts k/3. */
static int64_t small_power(int x, size_t n)
{
    size_t i;
    int64_t p = 1;
    for (i = 0; i < n; ++i) p *= x;
    return p;
}

static poly example(const int *coeff, size_t n, int scale)
{
    size_t i;
    poly p = p_new(n);
    for (i = 0; i < n; ++i)
        set(&p.c[i], b_small(coeff[i] * small_power(scale, n - 1u - i)));
    return p;
}

/* Direct antiderivative of the expanded cubic product. Each of the 40
 * terms is bounded by 49 * 10^7 * 3 * 5040 in absolute value. */
static int64_t direct(const int *p, const int *q, int h, int g, int z)
{
    static const int binom[4][4] = {{1}, {1,1}, {1,2,1}, {1,3,3,1}};
    size_t i, j, k;
    int64_t sum = 0;
    int lo = z < 0 ? -z : 0, hi = h < g - z ? h : g - z;
    if (lo >= hi) return 0;
    for (i = 0; i <= 3u; ++i) for (j = 0; j <= 3u; ++j) {
        int64_t pair = p[i] * q[j] * small_power(3, 6u - i - j);
        for (k = 0; k <= j; ++k) {
            size_t n = i + k + 1u;
            int64_t diff = small_power(hi, n) - small_power(lo, n);
            sum += pair * binom[j][k] * small_power(z, j - k) * diff * (5040 / (int64_t)n);
        }
    }
    return sum;
}

static void test_pair(const Constants *a, const int *p, const int *q, int h, int g)
{
    int k;
    big x = b_small(h), y = b_small(g);
    poly first = example(p, 4, 3), second = example(q, 4, 3);
    poly mx = moments(a, &first, &x), my = moments(a, &second, &y);
    Forms f = forms(a, &first, &second, &mx, &my);
    for (k = -10; k <= 10; ++k) {
        big expected = b_small(direct(p, q, h, g, k)), actual = b_zero();
        if (k > -h && k < g) {
            big shift = b_small(k);
            poly r = overlap(&f, h <= g - k, k < 0);
            set(&actual, evaluate(&r, &shift));
            b_free(&shift); p_free(&r);
        }
        require(equal(&expected, &actual), "direct integral");
        b_free(&expected); b_free(&actual);
    }
    free_forms(&f);
    p_free(&mx); p_free(&my); p_free(&first); p_free(&second);
    b_free(&x); b_free(&y);
}

static void test_translation(const int *coeff)
{
    int i, j;
    poly p = example(coeff, 4, 1);
    for (i = -4; i <= 4; ++i) {
        big x = b_small(i);
        poly q = p_shift(&x, &p);
        for (j = -3; j <= 3; ++j) {
            big y = b_small(j), t = b_small(i + j);
            big left = evaluate(&q, &y), right = evaluate(&p, &t);
            require(equal(&left, &right), "translation");
            b_free(&left); b_free(&right); b_free(&y); b_free(&t);
        }
        p_free(&q); b_free(&x);
    }
    p_free(&p);
}

static void self_test(const Constants *a)
{
    static const int sample[5][4] = {
        {1,0,0,0}, {0,2,0,0}, {1,-1,1,2}, {-7,1,4,0}, {5,4,3,-2}
    };
    static const int cases[4][3] = {{1,-4,4}, {2,-12,12}, {-1,4,1}, {1,-2,0}};
    size_t i, j;
    int h, g;
    big unit = b_small(1);
    for (i = 0; i < 5u; ++i) {
        test_translation(sample[i]);
        for (j = 0; j < 5u; ++j)
            for (h = 3; h <= 9; h += 6)
                for (g = 6; g <= 9; g += 3)
                    test_pair(a, sample[i], sample[j], h, g);
    }
    for (i = 0; i < 4u; ++i) {
        Count count = {0};
        poly p = example(cases[i], i == 3u ? 2u : 3u, 1);
        int status = certify(a, &p, &unit, LIMIT, &count);
        if (!i) {
            require(status == PROVED && count.zero && count.leaves == 2u &&
                    count.max_depth == 1u, "interior zero");
            require(certify(a, &p, &unit, 0, &count) == UNRESOLVED, "depth limit");
        } else require(status == NEGATIVE, "negative endpoint control");
        p_free(&p);
    }
    b_free(&unit);
}

static void report(const Report *r, const char *input_hash, int compare, int tests)
{
    size_t d = r->density.max_depth, c = r->correlation.max_depth;
    printf("{\n"
           "  \"witness_sha256\": \"%s\",\n"
           "  \"lean_sha256\": \"%s\",\n"
           "  \"complete_lean_sha256\": \"%s\",\n"
           "  \"complete_input_sha256\": \"%s\",\n"
           "  \"lean_witness_literals_match\": true,\n"
           "  \"complete_leading_words_matched\": %d,\n",
           WIT_HASH, FIRST_HASH, SECOND_HASH, input_hash, WORDS);
    if (compare) printf("  \"c_leading_words_matched\": %d,\n", WORDS);
    if (tests) {
        printf("  \"small_tests\": \"2100 overlaps, 315 translations, interior zero and 4 rejections\",\n");
    }
    printf("  \"degree\": %d,\n"
           "  \"density_intervals\": %d,\n"
           "  \"correlation_intervals\": %d,\n"
           "  \"overlap_integrals\": %zu,\n"
           "  \"density_leaves\": %zu,\n"
           "  \"correlation_leaves\": %zu,\n"
           "  \"bernstein_leaves\": %zu,\n"
           "  \"maximum_depth\": %zu,\n",
           D, PIECES, CELLS, r->integrals, r->density.leaves, r->correlation.leaves,
           r->density.leaves + r->correlation.leaves, d > c ? d : c);
    printf("  \"c\": \"0.%s\",\n"
           "  \"q\": \"0.%s1\",\n"
           "  \"smoothing_width\": \"1e-80\",\n"
           "  \"continuous_box_widths\": [\"5e-81\", \"5e-81\"],\n"
           "  \"after_smoothing_minus_c\": \"%se-160\",\n"
           "  \"plateau_below_c_plus_1e_minus_40\": true\n"
           "}\n", NUM, NUM, r->margin);
    if (fflush(stdout) != 0 || ferror(stdout)) die("output failure");
}

int main(int argc, char **argv)
{
    const char *path = NULL;
    int tests = 0, full = 0, i;
    Text json, first, second, input, leads;
    Sources s = {&json, &first, &second, &input};
    Constants a;
    Witness w;
    Report r = {0};
    for (i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--self-test") && !tests) tests = 1;
        else if (!strcmp(argv[i], "--compare-leads") && !path && i + 1 < argc) path = argv[++i];
        else if (!strcmp(argv[i], "--check-complete") && !full) full = 1;
        else {
            fprintf(stderr, "usage: %s [--self-test] [--compare-leads PATH] [--check-complete]\n",
                    argv[0]);
            return 2;
        }
    }
    json = read_text("witness.json", WIT_HASH);
    first = read_text("proof/BarnardSteinerbergerLBChecked.lean", FIRST_HASH);
    second = read_text("proof/BarnardSteinerbergerComplete.lean", SECOND_HASH);
    input = read_text("complete-input.txt", NULL);
    read_witness(&s, &w);
    if (path) leads = read_text(path, NULL);
    compare_table(&first, path ? &leads : NULL, 0);
    compare_table(&second, &input, 1);
    if (path) free(leads.data);
    free(input.data); free(first.data); free(second.data); free(json.data);
    constants(&a);
    if (tests) self_test(&a);
    verify(&a, &w, &r);
    report(&r, input.hash, path != NULL, tests);
    release_witness(&w);
    for (i = 0; i <= DEG; ++i) b_free(&a.fact[i]);
    return 0;
}
