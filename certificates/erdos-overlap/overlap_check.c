/* SPDX-License-Identifier: MIT */
/* SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai> */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Handwritten adapter for these fixed-width expressions only. */
#include <stdint.h>
#define COPULL_SCALAR_EXPORT_INLINE static inline
#define COPULL_SCALAR_EXPORT_LARGE static
#define lean_uint64_add(a, b) ((uint64_t)(a) + (uint64_t)(b))
#define lean_uint64_dec_le(a, b) ((uint8_t)((uint64_t)(a) <= (uint64_t)(b)))
#define lean_uint64_mul(a, b) ((uint64_t)(a) * (uint64_t)(b))
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef COPULL_SCALAR_INLINE_THRESHOLD
#define COPULL_LOCAL_THRESHOLD COPULL_SCALAR_INLINE_THRESHOLD
#else
#define COPULL_LOCAL_THRESHOLD 64
#endif
#if 9 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_Core_StepConv_knotStepWord COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_Core_StepConv_knotStepWord COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_Core_StepConv_knotStepWord uint64_t l_Core_StepConv_knotStepWord(uint64_t v_acc_211_, uint64_t v_a_212_, uint64_t v_b_213_, uint64_t v_c_214_, uint64_t v_d_215_);
#if 17 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_Core_StepConv_knotInsideWord COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_Core_StepConv_knotInsideWord COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_Core_StepConv_knotInsideWord uint64_t l_Core_StepConv_knotInsideWord(uint64_t v_same_232_, uint64_t v_cross_233_, uint64_t v_peak_234_);
COPULL_Q_l_Core_StepConv_knotStepWord uint64_t l_Core_StepConv_knotStepWord(uint64_t v_acc_211_, uint64_t v_a_212_, uint64_t v_b_213_, uint64_t v_c_214_, uint64_t v_d_215_){
_start:
{
uint64_t v___x_216_; uint64_t v___x_217_; uint64_t v___x_218_; uint64_t v___x_219_; 
v___x_216_ = lean_uint64_mul(v_a_212_, v_b_213_);
v___x_217_ = lean_uint64_add(v_acc_211_, v___x_216_);
v___x_218_ = lean_uint64_mul(v_c_214_, v_d_215_);
v___x_219_ = lean_uint64_add(v___x_217_, v___x_218_);
return v___x_219_;
}
}
COPULL_Q_l_Core_StepConv_knotInsideWord uint64_t l_Core_StepConv_knotInsideWord(uint64_t v_same_232_, uint64_t v_cross_233_, uint64_t v_peak_234_){
_start:
{
uint64_t v___x_235_; uint8_t v___x_236_; 
v___x_235_ = lean_uint64_add(v_peak_234_, v_cross_233_);
v___x_236_ = lean_uint64_dec_le(v_same_232_, v___x_235_);
if (v___x_236_ == 0)
{
uint64_t v___x_237_; 
v___x_237_ = 0ULL;
return v___x_237_;
}
else
{
uint64_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = lean_uint64_add(v_same_232_, v_peak_234_);
v___x_239_ = lean_uint64_dec_le(v_cross_233_, v___x_238_);
if (v___x_239_ == 0)
{
uint64_t v___x_240_; 
v___x_240_ = 0ULL;
return v___x_240_;
}
else
{
uint64_t v___x_241_; 
v___x_241_ = 1ULL;
return v___x_241_;
}
}
}
}
#undef COPULL_Q_l_Core_StepConv_knotStepWord
#undef COPULL_Q_l_Core_StepConv_knotInsideWord
#undef COPULL_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Read only the literal declarations used below. The repository checks
   the digest of the complete Lean source separately. */
static char *source(const char *path, const char *suffix) {
    const size_t limit = 1048576u;
    size_t n, tail = strlen(suffix);
    char *s = malloc(limit + 1u);
    FILE *f = s ? fopen(path, "rb") : NULL;
    if (!f) { free(s); return NULL; }
    n = fread(s, 1, limit, f);
    if (ferror(f) || !feof(f)) n = 0;
    if (fclose(f) != 0 || n < tail || memchr(s, 0, n) ||
        memcmp(s + n - tail, suffix, tail)) {
        free(s);
        return NULL;
    }
    s[n] = 0;
    return s;
}

static const char *unique(const char *s, const char *key) {
    const char *p = strstr(s, key);
    if (!p) return NULL;
    p += strlen(key);
    return strstr(p, key) ? NULL : p;
}

static int take(const char **p, const char *token) {
    size_t n = strlen(token);
    if (strncmp(*p, token, n)) return 0;
    *p += n;
    return 1;
}

/* Direct convolution of the literal heights. Each multiply-add uses the
   first word function above. Comparison starts at the top differing word
   and uses the second function with its cross argument set to zero.
   The digit logic, parser and loops are ordinary handwritten C. */
enum { N = 768, AT = 698, GROUP = 32, DIGITS = 9, WORDS = 10 };
typedef struct { uint32_t limb[WORDS]; } Number;

/* Add x * t * 2^(32*offset) to a. With B = 2^32 each update is at most
   (B-1)^2 + (B-1) + (B-1) = B^2-1. Reject any lost high words. */
static int accumulate(Number *a, const Number *x, uint32_t t, unsigned offset) {
    unsigned i;
    uint64_t carry = 0;
    if (!t) return 1;
    for (i = 0; i + offset < WORDS; ++i) {
        uint64_t v = l_Core_StepConv_knotStepWord(a->limb[i + offset],
                                                  x->limb[i], t, carry, 1u);
        a->limb[i + offset] = (uint32_t)v;
        carry = v >> 32;
    }
    if (carry) return 0;
    for (; i < WORDS; ++i) if (x->limb[i]) return 0;
    return 1;
}

static int compare(const Number *a, const Number *b) {
    unsigned i = WORDS;
    while (i) {
        uint32_t x, y;
        --i;
        x = a->limb[i];
        y = b->limb[i];
        if (x != y) return l_Core_StepConv_knotInsideWord(x, 0u, y) ? -1 : 1;
    }
    return 0;
}

static int scalar(const char *s, const char *key, Number *x) {
    const char *p = unique(s, key);
    if (!p || *p < '1' || *p > '9') return 0;
    *x = (Number){{0}};
    while (*p >= '0' && *p <= '9') {
        Number v = {{(uint32_t)(*p - '0')}};
        if (!accumulate(&v, x, 10u, 0u)) return 0;
        *x = v;
        ++p;
    }
    return *p == '\n';
}

/* Each leaf has a 64-bit tag below 32 base-2^288 digits, low digit first.
   Check the source's sequence of tags modulo 2^64, then discard them. */
static int leaf(const char **p, Number *a, unsigned id) {
    const char *hex = "0123456789abcdef";
    size_t i, n;
    uint64_t tag = 0;
    if (!take(p, "leaf (nat_lit 0x")) return 0;
    n = strspn(*p, hex);
    if (n < 16u || n > 16u + 8u * DIGITS * GROUP) return 0;
    for (i = 0; i < n; ++i) {
        uint32_t v = (uint32_t)(strchr(hex, (*p)[n - i - 1u]) - hex);
        if (i < 16u) tag |= (uint64_t)v << (4u * i);
        else {
            size_t j = (i - 16u) / 8u;
            a[j / DIGITS].limb[j % DIGITS] |= v << (4u * (i % 8u));
        }
    }
    *p += n;
    return tag == UINT64_C(0x9e3779b97f4a7c15) * id && take(p, ")");
}

/* The split sizes come from the fixed shape of these three trees.
   The depth is bounded by the expected number of leaves. */
static int tree(const char **p, Number *a, unsigned id, unsigned count) {
    unsigned left = (count + 1u) / 2u;
    if (count == 1u) return leaf(p, a, id);
    return take(p, "node (") && tree(p, a, id, left) && take(p, ") (") &&
           tree(p, a + left * GROUP, id + left, count - left) && take(p, ")");
}

static int records(const char *s, Number *h, Number *m, Number *k) {
    const char *x = unique(s, "\nnoncomputable def hc0 : LeafTree := ");
    const char *y = unique(s, "\nnoncomputable def mc0 : LeafTree := ");
    const char *z = unique(s, "\nnoncomputable def kc0 : LeafTree := ");
    return x && y && z &&
           tree(&x, h, 1u, 24u) && *x == '\n' &&
           tree(&y, m, 25u, 24u) && *y == '\n' &&
           tree(&z, k, 49u, 48u) && *z == '\n';
}

/* The mirror tree reverses the order within each leaf. Its leaves must
   also be read from last to first to give the complementary sequence. */
static int heights(const Number *a, const Number *m) {
    const Number d = {{[4] = 4u}}, mass = {{[4] = 1536u}};
    Number sum = {{0}};
    unsigned i;
    for (i = 0; i < N; ++i) {
        Number x = a[i];
        if (!accumulate(&x, &m[i ^ (GROUP - 1u)], 1u, 0u) ||
            compare(&x, &d) || !accumulate(&sum, &a[i], 1u, 0u)) return 0;
    }
    return !compare(&sum, &mass);
}

static int knots(const Number *a, const Number *m, const Number *k, const Number *peak) {
    unsigned r, i, j;
    /* Include the final padding digit. The actual indices are 0 to 1534. */
    for (r = 0; r < 2u * N; ++r) {
        Number sum = {{0}};
        for (i = (r < N ? 0u : r - N + 1u); i < N && i <= r; ++i) {
            unsigned q = N - 1u - (r - i);
            const Number *b = &m[q ^ (GROUP - 1u)];
            /* Heights and complements fit in five limbs by the box check. */
            for (j = 0; j < 5u; ++j)
                if (!accumulate(&sum, &a[i], b->limb[j], j)) return 0;
        }
        if (compare(&sum, &k[r]) || compare(&sum, peak) != (r == AT ? 0 : -1))
            return 0;
    }
    return 1;
}

/* 768 * (2^130)^2 = 12 * 2^266. The ratio reduces to
   (peak / 6) / 2^266. Also check the rounded-up decimal by integers. */
static int ratio(const char *s, const Number *peak) {
    const Number expected = {{[8] = 1024u}};
    Number num, den, six = {{0}}, mid = {{0}}, lhs = {{0}}, rhs = {{0}};
    return scalar(s, "\nnoncomputable def boundNum : Nat := ", &num) &&
           scalar(s, "\nnoncomputable def boundDen : Nat := ", &den) &&
           !compare(&den, &expected) &&
           accumulate(&six, &num, 6u, 0u) && !compare(&six, peak) &&
           accumulate(&mid, &num, 100000u, 0u) &&
           accumulate(&lhs, &mid, 100000u, 0u) &&
           accumulate(&rhs, &den, UINT32_C(3808713669), 0u) &&
           compare(&lhs, &rhs) < 0;
}

static int replay(const char *s, Number *a) {
    Number *m = a + N, *k = m + N, peak;
    return unique(s, "\nnoncomputable def cells : Nat := 768\n") &&
           unique(s, "\nnoncomputable def ceiling : Nat := 1361129467683753853853498429727072845824\n") &&
           unique(s, "\nnoncomputable def peakAt : Nat := 698\n") &&
           scalar(s, "\nnoncomputable def peak : Nat := ", &peak) &&
           records(s, a, m, k) && heights(a, m) && knots(a, m, k, &peak) && ratio(s, &peak);
}

int main(int argc, char **argv) {
    char *s;
    Number *a;
    int ok;
    if (argc != 2) {
        fputs("usage: overlap_check ErdosOverlapPure.lean\n", stderr);
        return 2;
    }
    s = source(argv[1], "\nend ErdosOverlapPure\n");
    a = calloc(4u * N, sizeof *a);
    ok = a && s && replay(s, a);
    free(a);
    free(s);
    if (!ok) {
        fputs("Overlap check failed\n", stderr);
        return 1;
    }
    puts("Overlap: 768 cells, unit mass, 1535 knots, unique maximum at 698, ratio < 0.3808713669");
    return 0;
}
