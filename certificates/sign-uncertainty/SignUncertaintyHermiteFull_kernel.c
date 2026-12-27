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
#if 7 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_Core_ChebBound_envStepWord COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_Core_ChebBound_envStepWord COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_Core_ChebBound_envStepWord uint64_t l_Core_ChebBound_envStepWord(uint64_t v_acc_953_, uint64_t v_h_954_);
#if 8 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_Core_ChebBound_envOkWord COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_Core_ChebBound_envOkWord COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_Core_ChebBound_envOkWord uint64_t l_Core_ChebBound_envOkWord(uint64_t v_acc_964_, uint64_t v_h0_965_);
COPULL_Q_l_Core_ChebBound_envStepWord uint64_t l_Core_ChebBound_envStepWord(uint64_t v_acc_953_, uint64_t v_h_954_){
_start:
{
uint64_t v___x_955_; uint64_t v___x_956_; uint64_t v___x_957_; 
v___x_955_ = lean_uint64_add(v_acc_953_, v_h_954_);
v___x_956_ = 1ULL;
v___x_957_ = lean_uint64_add(v___x_955_, v___x_956_);
return v___x_957_;
}
}
COPULL_Q_l_Core_ChebBound_envOkWord uint64_t l_Core_ChebBound_envOkWord(uint64_t v_acc_964_, uint64_t v_h0_965_){
_start:
{
uint8_t v___x_966_; 
v___x_966_ = lean_uint64_dec_le(v_acc_964_, v_h0_965_);
if (v___x_966_ == 0)
{
uint64_t v___x_967_; 
v___x_967_ = 0ULL;
return v___x_967_;
}
else
{
uint64_t v___x_968_; 
v___x_968_ = 1ULL;
return v___x_968_;
}
}
}
#undef COPULL_Q_l_Core_ChebBound_envStepWord
#undef COPULL_Q_l_Core_ChebBound_envOkWord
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

/* Check the cut chain and the 183 leading-word inequalities. The proof
   connects these words to the polynomial and handles the infinite tail. */
enum { DEGREE = 48, BLOCKS = 4 };

static int decimal(const char **p, uint64_t *a) {
    const char *start = *p;
    uint64_t x = 0;
    while (**p >= '0' && **p <= '9') {
        unsigned digit = (unsigned)(**p - '0');
        if (x > (UINT64_MAX - digit) / 10u) return 0;
        x = 10u * x + digit;
        ++*p;
    }
    *a = x;
    return *p != start && (*start != '0' || *p == start + 1);
}

static int separator(const char **p) {
    if (!take(p, ",")) return 0;
    *p += strspn(*p, " \n");
    return 1;
}

static int cuts(const char *p, unsigned intervals, uint64_t *last) {
    unsigned i;
    for (i = 0; i <= intervals; ++i) {
        uint64_t x;
        if ((i && !separator(&p)) || !take(&p, "Int.ofNat (nat_lit ") ||
            !decimal(&p, &x) || !take(&p, ")")) return 0;
        if (i ? x <= *last : x != *last) return 0;
        *last = x;
    }
    return take(&p, "]\n");
}

/* h + 1 bounds the discarded part of a coefficient at this scale.
   Powers of two cancel from the inequality. The scale itself is
   justified by matchAll in the Lean proof. */
static int one_lead(const char **p, uint64_t *slack) {
    uint64_t e, head, h, total = 0;
    unsigned i;
    if (!take(p, "\xe2\x9f\xa8") || !decimal(p, &e) || e >= 1984u ||
        !separator(p) || !take(p, "nat_lit ") || !decimal(p, &head) ||
        !separator(p) || !take(p, "[")) return 0;
    for (i = 0; i < DEGREE; ++i) {
        if ((i && !separator(p)) || !take(p, "nat_lit ") ||
            !decimal(p, &h) || h >= UINT64_MAX - total) return 0;
        total = l_Core_ChebBound_envStepWord(total, h);
    }
    if (!take(p, "]\xe2\x9f\xa9") ||
        l_Core_ChebBound_envOkWord(total, head) != 1u) return 0;
    if (*slack > head - total) *slack = head - total;
    return 1;
}

static int leads(const char *p, unsigned intervals, uint64_t *slack) {
    unsigned i;
    for (i = 0; i < intervals; ++i) {
        if (i && !separator(&p)) return 0;
        if (!one_lead(&p, slack)) return 0;
    }
    return take(&p, "]\n");
}

static int replay(const char *s, uint64_t *slack) {
    char cut[] = "\nnoncomputable def cuts0 : List Int := [";
    char lead[] = "\nnoncomputable def leads0 : List Lead := [\n    ";
    char *cut_index = strchr(cut, '0'), *lead_index = strchr(lead, '0');
    uint64_t last = 538795616u;
    unsigned i;
    if (!unique(s, "\nnoncomputable def degree : Nat := 48\n") ||
        !unique(s, "\nnoncomputable def width : Nat := 1984\n") ||
        !unique(s, "\nnoncomputable def firstCut : Nat := 538795616\n") ||
        !unique(s, "\nnoncomputable def tailCut : Int := Int.ofNat (nat_lit 38694891011)\n"))
        return 0;
    for (i = 0; i < BLOCKS; ++i) {
        unsigned n = (i == 3u) ? 45u : 46u;
        const char *a, *b;
        *cut_index = *lead_index = (char)('0' + i);
        a = unique(s, cut);
        b = unique(s, lead);
        if (!a || !b || !cuts(a, n, &last) || !leads(b, n, slack)) return 0;
    }
    return last == UINT64_C(38694891011);
}

int main(int argc, char **argv) {
    uint64_t slack = UINT64_MAX;
    char *s;
    int ok;
    if (argc != 2) {
        fputs("usage: hermite_check SignUncertaintyHermiteFull.lean\n", stderr);
        return 2;
    }
    s = source(argv[1], "\nend SignUncertaintyHermiteFull\n");
    ok = s && replay(s, &slack);
    free(s);
    if (!ok) {
        fputs("Hermite word check failed\n", stderr);
        return 1;
    }
    printf("Hermite: 183 intervals, 8967 leading words, minimum slack %" PRIu64 "\n", slack);
    return 0;
}
