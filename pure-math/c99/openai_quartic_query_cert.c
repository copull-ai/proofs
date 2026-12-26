/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * Pure ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slice for OpenAiQuarticQueryCore.lean
 * Motivated by public problem statement in openai/math (Apache-2.0), Family 284:
 *   "The optimal quartic separation between randomized and quantum queries"
 *   (unformalized in openai/math as of commit 25d68c07).
 * The Lean file is a discrete lemma core: it does not define the separating function or the
 * measures R(f), Q(f) and does not state the separation theorem; this certifier replays its
 * lemmas on finite instances.
 *
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Independently certifies (strict pure-integer ISO C99, zero floats, zero external deps):
 *   1. Outward-pointer unique-winner invariant & fan-in-2 topological circuit transcript check
 *   2. Exact integer k-fold Forrelation Walsh-Hadamard transform (m = 4, 16, 64, 256; k = 2, 3, 4)
 *      and promise disjointness (2^{5k} N >= M vs 2^{5k+1} |N| <= M)
 *   3. Exact complementary tournament drift identity 2*Q + D*W2 = D*W^2 on adversarial
 *      non-transitive / zero-gap tournaments + exact finite-tree rational Markov verification
 *      of 2^T * E[W_T] <= m and 2^T * Pr[i* missed] <= 2m (Proposition 3.2)
 *   4. Drucker-Shaltiel capped adaptive direct-product Bellman supermartingale exhaustive
 *      verification on interleaved multi-coordinate decision trees (Lemma 4.1) + cleared-
 *      denominator classical distinguishing margin inequality (Proposition 4.2)
 *   5. Universal j-dimensional Huang signed-cube square identity (H'_j)^2 = j*I and
 *      hypercube-edge support for all j = 1..8 (up to 256x256, Lemma 6.3)
 *   6. Direct execution of all four unmodified Lean 4.36.0 (`lean -c`) unboxed uint64_t M5 scalar kernels
 *      (`driftIdentity4Check64`, `forrelationBothCheck64`, `classicalMarginCheck64`, `verifyMarkovDecayHorizon64`).
 *   7. Exact decision-tree cost of unique search (Pillar 6, `search_bellmanVal_eq`,
 *      `search_two_thirds_iff`): for n = 1..10 the Bellman optimum with L queries under the hard
 *      distribution equals n + min(L, n), and reaches 2/3 of the total weight 2n exactly when n <= 3L.
 *
 * Build:
 *   cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O3 \
 *      openai_quartic_query_cert.c -o openai_quartic_query_cert
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ==================== Portable Exact Rational (uint64_t / GCD-reduced) ==================== */

typedef struct {
    uint64_t num;
    uint64_t den;
} Q64;

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b != 0u) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static Q64 q64_norm(uint64_t num, uint64_t den) {
    Q64 r;
    if (den == 0u) {
        fprintf(stderr, "FATAL: zero denominator\n");
        exit(2);
    }
    if (num == 0u) {
        r.num = 0u;
        r.den = 1u;
        return r;
    }
    {
        uint64_t g = gcd64(num, den);
        r.num = num / g;
        r.den = den / g;
    }
    return r;
}

static int mul_u64_checked(uint64_t a, uint64_t b, uint64_t *out) {
    if (a != 0u && b > UINT64_MAX / a) return 0;
    *out = a * b;
    return 1;
}

static int add_u64_checked(uint64_t a, uint64_t b, uint64_t *out) {
    if (b > UINT64_MAX - a) return 0;
    *out = a + b;
    return 1;
}

static Q64 q64_add(Q64 x, Q64 y) {
    uint64_t g = gcd64(x.den, y.den);
    uint64_t dx = x.den / g;
    uint64_t dy = y.den / g;
    uint64_t t1, t2, n, d;
    if (!mul_u64_checked(x.num, dy, &t1) ||
        !mul_u64_checked(y.num, dx, &t2) ||
        !add_u64_checked(t1, t2, &n) ||
        !mul_u64_checked(dx, y.den, &d)) {
        fprintf(stderr, "FATAL: Q64 add overflow\n");
        exit(2);
    }
    return q64_norm(n, d);
}

static Q64 q64_mul_frac(Q64 x, uint64_t a, uint64_t b) {
    uint64_t g1 = gcd64(x.num, b);
    uint64_t g2 = gcd64(a, x.den);
    uint64_t n, d;
    if (!mul_u64_checked(x.num / g1, a / g2, &n) ||
        !mul_u64_checked(x.den / g2, b / g1, &d)) {
        fprintf(stderr, "FATAL: Q64 mul overflow\n");
        exit(2);
    }
    return q64_norm(n, d);
}

static int q64_le(Q64 x, Q64 y) {
    uint64_t g = gcd64(x.den, y.den);
    uint64_t lhs, rhs;
    if (!mul_u64_checked(x.num, y.den / g, &lhs) ||
        !mul_u64_checked(y.num, x.den / g, &rhs)) {
        fprintf(stderr, "FATAL: Q64 compare overflow\n");
        exit(2);
    }
    return lhs <= rhs;
}

/* ==================== Unmodified Lean 4.36.0 (`lean -c`) Unboxed uint64_t M5 Kernels ==================== */

/* The slice below is byte-verbatim tool output. Its shim defines `static inline` primitives
   that a given slice need not use; clang reports those under -Wunused-function. */
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#endif
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
#ifndef TRISM_SCALAR_SHIM_V2_H
#define TRISM_SCALAR_SHIM_V2_H
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#define TRISM_HD
#if defined(__GNUC__) || defined(__clang__)
#define TRISM_NOINLINE __attribute__((noinline))
#else
#define TRISM_NOINLINE
#endif
#if defined(__GNUC__) || defined(__clang__)
#define TRISM_OPTIONAL __attribute__((unused))
#else
#define TRISM_OPTIONAL
#endif
#define TRISM_SCALAR_DEV_INLINE static TRISM_HD inline
#define TRISM_SCALAR_DEV_LARGE static TRISM_OPTIONAL TRISM_HD
#ifdef TRISM_SCALAR_OBJECT_MODE
#define TRISM_SCALAR_EXPORT_INLINE TRISM_HD
#define TRISM_SCALAR_EXPORT_LARGE TRISM_HD
#else
#define TRISM_SCALAR_EXPORT_INLINE TRISM_SCALAR_DEV_INLINE
#define TRISM_SCALAR_EXPORT_LARGE TRISM_SCALAR_DEV_LARGE
#endif
#define TRISM_PRIM static TRISM_HD inline
#define LEAN_LIKELY(x) (x)
#define LEAN_UNLIKELY(x) (x)
typedef void lean_object;
typedef lean_object *lean_obj_res;
typedef lean_object *lean_obj_arg;
typedef lean_object *b_lean_obj_arg;
#define lean_obj_once(loc, tok, init) ((init)())
#define lean_uint8_once(loc, tok, init) ((init)())
#define lean_uint16_once(loc, tok, init) ((init)())
#define lean_uint32_once(loc, tok, init) ((init)())
#define lean_uint64_once(loc, tok, init) ((init)())
#define lean_usize_once(loc, tok, init) ((init)())
TRISM_PRIM uint64_t trism_scalar_cstr_to_u64(const char *s) {
    uint64_t n = 0u; unsigned base = 10u;
    if (!s) return 0u;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) { base = 16u; s += 2; }
    else if (s[0] == '0' && (s[1] == 'b' || s[1] == 'B')) { base = 2u; s += 2; }
    for (; *s; ++s) {
        unsigned d;
        if (*s == '_') continue;
        if (*s >= '0' && *s <= '9') d = (unsigned)(*s - '0');
        else if (*s >= 'a' && *s <= 'f') d = (unsigned)(*s - 'a') + 10u;
        else if (*s >= 'A' && *s <= 'F') d = (unsigned)(*s - 'A') + 10u;
        else return 0u;
        n = n * base + d;
    }
    return n;
}
TRISM_PRIM lean_obj_res lean_box(size_t a) { return (lean_obj_res)(uintptr_t)a; }
TRISM_PRIM lean_obj_res lean_unsigned_to_nat(unsigned a) { return lean_box((size_t)a); }
TRISM_PRIM lean_obj_res lean_cstr_to_nat(const char *s) { return lean_box((size_t)trism_scalar_cstr_to_u64(s)); }
TRISM_PRIM lean_obj_res lean_nat_to_int(lean_obj_arg a) { return a; }
TRISM_PRIM lean_obj_res lean_int_neg(b_lean_obj_arg a) { return lean_box((size_t)(0ULL - (uint64_t)(uintptr_t)a)); }
TRISM_PRIM lean_obj_res lean_nat_shiftr(b_lean_obj_arg a, b_lean_obj_arg k) {
    uint64_t n = (uint64_t)(uintptr_t)k;
    return lean_box((size_t)(n < 64u ? ((uint64_t)(uintptr_t)a >> n) : 0u));
}
#define TRISM_COMMON(N,T,W) \
TRISM_PRIM T lean_##N##_of_nat(b_lean_obj_arg a) { return (T)(uint64_t)(uintptr_t)a; } \
TRISM_PRIM T lean_##N##_add(T a, T b) { return (T)(1U*a + b); } \
TRISM_PRIM T lean_##N##_sub(T a, T b) { return (T)(1U*a - b); } \
TRISM_PRIM T lean_##N##_mul(T a, T b) { return (T)(1U*a * b); } \
TRISM_PRIM T lean_##N##_neg(T a) { return (T)(0U - a); } \
TRISM_PRIM T lean_##N##_land(T a, T b) { return (T)(a & b); } \
TRISM_PRIM T lean_##N##_lor(T a, T b) { return (T)(a | b); } \
TRISM_PRIM T lean_##N##_xor(T a, T b) { return (T)(a ^ b); } \
TRISM_PRIM T lean_##N##_complement(T a) { return (T)~(1U*a); } \
TRISM_PRIM T lean_##N##_shift_left(T a, T b) { return (T)((1U*a) << (b & (W-1U))); } \
TRISM_PRIM uint8_t lean_##N##_dec_eq(T a, T b) { return (uint8_t)(a == b); }
#define TRISM_UNSIGNED(N,T,W) \
TRISM_COMMON(N,T,W) \
TRISM_PRIM lean_obj_res lean_##N##_to_nat(T a) { return lean_box((size_t)a); } \
TRISM_PRIM T lean_##N##_of_nat_mk(lean_obj_arg a) { return lean_##N##_of_nat(a); } \
TRISM_PRIM T lean_##N##_div(T a, T b) { return b ? (T)(a / b) : 0; } \
TRISM_PRIM T lean_##N##_mod(T a, T b) { return b ? (T)(a % b) : a; } \
TRISM_PRIM T lean_##N##_shift_right(T a, T b) { return (T)(a >> (b & (W-1U))); } \
TRISM_PRIM uint8_t lean_##N##_dec_lt(T a, T b) { return (uint8_t)(a < b); } \
TRISM_PRIM uint8_t lean_##N##_dec_le(T a, T b) { return (uint8_t)(a <= b); } \
TRISM_PRIM uint8_t lean_##N##_to_uint8(T a) { return (uint8_t)a; } \
TRISM_PRIM uint16_t lean_##N##_to_uint16(T a) { return (uint16_t)a; } \
TRISM_PRIM uint32_t lean_##N##_to_uint32(T a) { return (uint32_t)a; } \
TRISM_PRIM uint64_t lean_##N##_to_uint64(T a) { return (uint64_t)a; } \
TRISM_PRIM size_t lean_##N##_to_usize(T a) { return (size_t)a; }
#define TRISM_SIGNED(N,T,W) \
TRISM_COMMON(N,T,W) \
TRISM_PRIM T lean_##N##_of_int(b_lean_obj_arg a) { return (T)(int64_t)(intptr_t)(uintptr_t)a; } \
TRISM_PRIM T trism_##N##_mask(T a) { return (T)(0U - (a >> (W-1U))); } \
TRISM_PRIM T lean_##N##_abs(T a) { return trism_##N##_mask(a) ? lean_##N##_neg(a) : a; } \
TRISM_PRIM T lean_##N##_div(T a, T b) { if (!b) return 0; T q = (T)(lean_##N##_abs(a) / lean_##N##_abs(b)); return trism_##N##_mask((T)(a ^ b)) ? lean_##N##_neg(q) : q; } \
TRISM_PRIM T lean_##N##_mod(T a, T b) { return lean_##N##_sub(a, lean_##N##_mul(b, lean_##N##_div(a,b))); } \
TRISM_PRIM T lean_##N##_shift_right(T a, T b) { T m = trism_##N##_mask(a); return (T)(((a ^ m) >> (b & (W-1U))) ^ m); } \
TRISM_PRIM uint8_t lean_##N##_dec_lt(T a, T b) { return trism_##N##_mask((T)(a ^ b)) ? (uint8_t)(a > b) : (uint8_t)(a < b); } \
TRISM_PRIM uint8_t lean_##N##_dec_le(T a, T b) { return (uint8_t)(!lean_##N##_dec_lt(b,a)); }
TRISM_UNSIGNED(uint8, uint8_t, 8)
TRISM_UNSIGNED(uint16, uint16_t, 16)
TRISM_UNSIGNED(uint32, uint32_t, 32)
TRISM_UNSIGNED(uint64, uint64_t, 64)
TRISM_UNSIGNED(usize, size_t, ((unsigned)(sizeof(size_t)*CHAR_BIT)))
TRISM_SIGNED(int8, uint8_t, 8)
TRISM_SIGNED(int16, uint16_t, 16)
TRISM_SIGNED(int32, uint32_t, 32)
TRISM_SIGNED(int64, uint64_t, 64)
TRISM_SIGNED(isize, size_t, ((unsigned)(sizeof(size_t)*CHAR_BIT)))
TRISM_PRIM uint32_t lean_bool_to_uint32(uint8_t a) { return (uint32_t)(a & 1U); }
TRISM_PRIM uint64_t lean_bool_to_uint64(uint8_t a) { return (uint64_t)(a & 1U); }
#undef TRISM_UNSIGNED
#undef TRISM_SIGNED
#undef TRISM_COMMON
#undef TRISM_PRIM
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef TRISM_SCALAR_INLINE_THRESHOLD
#define TRISM_LOCAL_THRESHOLD TRISM_SCALAR_INLINE_THRESHOLD
#else
#define TRISM_LOCAL_THRESHOLD 64
#endif
#if 11 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_OpenAiQuarticQuery_u64Eq TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_OpenAiQuarticQuery_u64Eq TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_OpenAiQuarticQuery_u64Eq uint8_t l_OpenAiQuarticQuery_u64Eq(uint64_t v_x_874_, uint64_t v_y_875_);
#if 79 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_OpenAiQuarticQuery_driftIdentity4Check64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_OpenAiQuarticQuery_driftIdentity4Check64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_OpenAiQuarticQuery_driftIdentity4Check64 uint8_t l_OpenAiQuarticQuery_driftIdentity4Check64(uint64_t v_w0_906_, uint64_t v_w1_907_, uint64_t v_w2_908_, uint64_t v_w3_909_, uint64_t v_a01_910_, uint64_t v_a10_911_, uint64_t v_a02_912_, uint64_t v_a20_913_, uint64_t v_a03_914_, uint64_t v_a30_915_, uint64_t v_a12_916_, uint64_t v_a21_917_, uint64_t v_a13_918_, uint64_t v_a31_919_, uint64_t v_a23_920_, uint64_t v_a32_921_, uint64_t v_d_922_);
#if 8 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_OpenAiQuarticQuery_u64Le TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_OpenAiQuarticQuery_u64Le TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_OpenAiQuarticQuery_u64Le uint8_t l_OpenAiQuarticQuery_u64Le(uint64_t v_x_886_, uint64_t v_y_887_);
#if 23 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_OpenAiQuarticQuery_forrelationBothCheck64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_OpenAiQuarticQuery_forrelationBothCheck64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_OpenAiQuarticQuery_forrelationBothCheck64 uint8_t l_OpenAiQuarticQuery_forrelationBothCheck64(uint64_t v_nPos_998_, uint64_t v_nNeg_999_, uint64_t v_mDen_1000_, uint64_t v_pow5k_1001_);
#if 35 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_OpenAiQuarticQuery_classicalMarginCheck64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_OpenAiQuarticQuery_classicalMarginCheck64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_OpenAiQuarticQuery_classicalMarginCheck64 uint8_t l_OpenAiQuarticQuery_classicalMarginCheck64(uint64_t v_m_1022_, uint64_t v_L_1023_, uint64_t v_G_1024_, uint64_t v_pow2r_1025_, uint64_t v_pow3r_1026_);
#if 12 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64 uint64_t l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64(uint64_t v_pow2T64_1065_, uint64_t v_num64_1066_, uint64_t v_den64_1067_, uint64_t v_w064_1068_);
TRISM_Q_l_OpenAiQuarticQuery_u64Eq uint8_t l_OpenAiQuarticQuery_u64Eq(uint64_t v_x_874_, uint64_t v_y_875_){
_start:
{
uint8_t v___x_876_; 
v___x_876_ = lean_uint64_dec_lt(v_x_874_, v_y_875_);
if (v___x_876_ == 0)
{
uint8_t v___x_877_; 
v___x_877_ = lean_uint64_dec_lt(v_y_875_, v_x_874_);
if (v___x_877_ == 0)
{
uint8_t v___x_878_; 
v___x_878_ = 1;
return v___x_878_;
}
else
{
return v___x_876_;
}
}
else
{
uint8_t v___x_879_; 
v___x_879_ = 0;
return v___x_879_;
}
}
}
TRISM_Q_l_OpenAiQuarticQuery_driftIdentity4Check64 uint8_t l_OpenAiQuarticQuery_driftIdentity4Check64(uint64_t v_w0_906_, uint64_t v_w1_907_, uint64_t v_w2_908_, uint64_t v_w3_909_, uint64_t v_a01_910_, uint64_t v_a10_911_, uint64_t v_a02_912_, uint64_t v_a20_913_, uint64_t v_a03_914_, uint64_t v_a30_915_, uint64_t v_a12_916_, uint64_t v_a21_917_, uint64_t v_a13_918_, uint64_t v_a31_919_, uint64_t v_a23_920_, uint64_t v_a32_921_, uint64_t v_d_922_){
_start:
{
uint64_t v___x_923_; uint64_t v___x_924_; uint64_t v___x_925_; uint64_t v___x_926_; uint64_t v___x_927_; uint64_t v___x_928_; uint64_t v___x_929_; uint64_t v___x_930_; uint64_t v___x_931_; uint64_t v___x_932_; uint64_t v___x_933_; uint64_t v___x_934_; uint64_t v___x_935_; uint64_t v___x_936_; uint64_t v___x_937_; uint64_t v___x_938_; uint64_t v___x_939_; uint64_t v___x_940_; uint64_t v___x_941_; uint64_t v___x_942_; uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v_sumQ_945_; uint64_t v_twoQ_946_; uint64_t v___x_947_; uint64_t v___x_948_; uint64_t v___x_949_; uint64_t v___x_950_; uint64_t v___x_951_; uint64_t v___x_952_; uint64_t v_sumSq_953_; uint64_t v___x_954_; uint64_t v_lhs_955_; uint64_t v___x_956_; uint64_t v___x_957_; uint64_t v_wSum_958_; uint64_t v___x_959_; uint64_t v_rhs_960_; uint8_t v___x_961_; 
v___x_923_ = lean_uint64_mul(v_w0_906_, v_w1_907_);
v___x_924_ = lean_uint64_add(v_a01_910_, v_a10_911_);
v___x_925_ = lean_uint64_mul(v___x_923_, v___x_924_);
v___x_926_ = lean_uint64_mul(v_w0_906_, v_w2_908_);
v___x_927_ = lean_uint64_add(v_a02_912_, v_a20_913_);
v___x_928_ = lean_uint64_mul(v___x_926_, v___x_927_);
v___x_929_ = lean_uint64_add(v___x_925_, v___x_928_);
v___x_930_ = lean_uint64_mul(v_w0_906_, v_w3_909_);
v___x_931_ = lean_uint64_add(v_a03_914_, v_a30_915_);
v___x_932_ = lean_uint64_mul(v___x_930_, v___x_931_);
v___x_933_ = lean_uint64_add(v___x_929_, v___x_932_);
v___x_934_ = lean_uint64_mul(v_w1_907_, v_w2_908_);
v___x_935_ = lean_uint64_add(v_a12_916_, v_a21_917_);
v___x_936_ = lean_uint64_mul(v___x_934_, v___x_935_);
v___x_937_ = lean_uint64_add(v___x_933_, v___x_936_);
v___x_938_ = lean_uint64_mul(v_w1_907_, v_w3_909_);
v___x_939_ = lean_uint64_add(v_a13_918_, v_a31_919_);
v___x_940_ = lean_uint64_mul(v___x_938_, v___x_939_);
v___x_941_ = lean_uint64_add(v___x_937_, v___x_940_);
v___x_942_ = lean_uint64_mul(v_w2_908_, v_w3_909_);
v___x_943_ = lean_uint64_add(v_a23_920_, v_a32_921_);
v___x_944_ = lean_uint64_mul(v___x_942_, v___x_943_);
v_sumQ_945_ = lean_uint64_add(v___x_941_, v___x_944_);
v_twoQ_946_ = lean_uint64_add(v_sumQ_945_, v_sumQ_945_);
v___x_947_ = lean_uint64_mul(v_w0_906_, v_w0_906_);
v___x_948_ = lean_uint64_mul(v_w1_907_, v_w1_907_);
v___x_949_ = lean_uint64_add(v___x_947_, v___x_948_);
v___x_950_ = lean_uint64_mul(v_w2_908_, v_w2_908_);
v___x_951_ = lean_uint64_add(v___x_949_, v___x_950_);
v___x_952_ = lean_uint64_mul(v_w3_909_, v_w3_909_);
v_sumSq_953_ = lean_uint64_add(v___x_951_, v___x_952_);
v___x_954_ = lean_uint64_mul(v_d_922_, v_sumSq_953_);
v_lhs_955_ = lean_uint64_add(v_twoQ_946_, v___x_954_);
v___x_956_ = lean_uint64_add(v_w0_906_, v_w1_907_);
v___x_957_ = lean_uint64_add(v___x_956_, v_w2_908_);
v_wSum_958_ = lean_uint64_add(v___x_957_, v_w3_909_);
v___x_959_ = lean_uint64_mul(v_wSum_958_, v_wSum_958_);
v_rhs_960_ = lean_uint64_mul(v_d_922_, v___x_959_);
v___x_961_ = l_OpenAiQuarticQuery_u64Eq(v_lhs_955_, v_rhs_960_);
return v___x_961_;
}
}
TRISM_Q_l_OpenAiQuarticQuery_u64Le uint8_t l_OpenAiQuarticQuery_u64Le(uint64_t v_x_886_, uint64_t v_y_887_){
_start:
{
uint8_t v___x_888_; 
v___x_888_ = lean_uint64_dec_lt(v_y_887_, v_x_886_);
if (v___x_888_ == 0)
{
uint8_t v___x_889_; 
v___x_889_ = 1;
return v___x_889_;
}
else
{
uint8_t v___x_890_; 
v___x_890_ = 0;
return v___x_890_;
}
}
}
TRISM_Q_l_OpenAiQuarticQuery_forrelationBothCheck64 uint8_t l_OpenAiQuarticQuery_forrelationBothCheck64(uint64_t v_nPos_998_, uint64_t v_nNeg_999_, uint64_t v_mDen_1000_, uint64_t v_pow5k_1001_){
_start:
{
uint64_t v_pPos_1002_; uint64_t v_pNeg_1003_; uint64_t v___x_1004_; uint8_t v_yesCond_1005_; uint64_t v_p2Pos_1006_; uint64_t v_p2Neg_1007_; 
v_pPos_1002_ = lean_uint64_mul(v_pow5k_1001_, v_nPos_998_);
v_pNeg_1003_ = lean_uint64_mul(v_pow5k_1001_, v_nNeg_999_);
v___x_1004_ = lean_uint64_add(v_pNeg_1003_, v_mDen_1000_);
v_yesCond_1005_ = l_OpenAiQuarticQuery_u64Le(v___x_1004_, v_pPos_1002_);
v_p2Pos_1006_ = lean_uint64_add(v_pPos_1002_, v_pPos_1002_);
v_p2Neg_1007_ = lean_uint64_add(v_pNeg_1003_, v_pNeg_1003_);
if (v_yesCond_1005_ == 0)
{
return v_yesCond_1005_;
}
else
{
uint64_t v___x_1008_; uint8_t v_noCond1_1009_; 
v___x_1008_ = lean_uint64_add(v_p2Neg_1007_, v_mDen_1000_);
v_noCond1_1009_ = l_OpenAiQuarticQuery_u64Le(v_p2Pos_1006_, v___x_1008_);
if (v_noCond1_1009_ == 0)
{
return v_noCond1_1009_;
}
else
{
uint64_t v___x_1010_; uint8_t v_noCond2_1011_; 
v___x_1010_ = lean_uint64_add(v_p2Pos_1006_, v_mDen_1000_);
v_noCond2_1011_ = l_OpenAiQuarticQuery_u64Le(v_p2Neg_1007_, v___x_1010_);
return v_noCond2_1011_;
}
}
}
}
TRISM_Q_l_OpenAiQuarticQuery_classicalMarginCheck64 uint8_t l_OpenAiQuarticQuery_classicalMarginCheck64(uint64_t v_m_1022_, uint64_t v_L_1023_, uint64_t v_G_1024_, uint64_t v_pow2r_1025_, uint64_t v_pow3r_1026_){
_start:
{
uint64_t v_m2_1027_; uint64_t v___x_1028_; uint64_t v___x_1029_; uint64_t v___x_1030_; uint64_t v_t1_1031_; uint64_t v___x_1032_; uint64_t v___x_1033_; uint64_t v___x_1034_; uint64_t v_t2_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v_t3_1038_; uint64_t v___x_1039_; uint64_t v_lhs_1040_; uint64_t v___x_1041_; uint64_t v_rhs_1042_; uint8_t v___x_1043_; 
v_m2_1027_ = lean_uint64_mul(v_m_1022_, v_m_1022_);
v___x_1028_ = 12ULL;
v___x_1029_ = lean_uint64_mul(v___x_1028_, v_G_1024_);
v___x_1030_ = lean_uint64_mul(v___x_1029_, v_L_1023_);
v_t1_1031_ = lean_uint64_mul(v___x_1030_, v_pow3r_1026_);
v___x_1032_ = 3ULL;
v___x_1033_ = lean_uint64_mul(v___x_1032_, v_G_1024_);
v___x_1034_ = lean_uint64_mul(v___x_1033_, v_m_1022_);
v_t2_1035_ = lean_uint64_mul(v___x_1034_, v_pow3r_1026_);
v___x_1036_ = lean_uint64_mul(v___x_1033_, v_m2_1027_);
v___x_1037_ = lean_uint64_mul(v___x_1036_, v_L_1023_);
v_t3_1038_ = lean_uint64_mul(v___x_1037_, v_pow2r_1025_);
v___x_1039_ = lean_uint64_add(v_t1_1031_, v_t2_1035_);
v_lhs_1040_ = lean_uint64_add(v___x_1039_, v_t3_1038_);
v___x_1041_ = lean_uint64_mul(v_m2_1027_, v_L_1023_);
v_rhs_1042_ = lean_uint64_mul(v___x_1041_, v_pow3r_1026_);
v___x_1043_ = lean_uint64_dec_lt(v_lhs_1040_, v_rhs_1042_);
return v___x_1043_;
}
}
TRISM_Q_l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64 uint64_t l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64(uint64_t v_pow2T64_1065_, uint64_t v_num64_1066_, uint64_t v_den64_1067_, uint64_t v_w064_1068_){
_start:
{
uint64_t v___x_1069_; uint64_t v___x_1070_; uint8_t v___x_1071_; 
v___x_1069_ = lean_uint64_mul(v_w064_1068_, v_den64_1067_);
v___x_1070_ = lean_uint64_mul(v_pow2T64_1065_, v_num64_1066_);
v___x_1071_ = lean_uint64_dec_lt(v___x_1069_, v___x_1070_);
if (v___x_1071_ == 0)
{
uint64_t v___x_1072_; 
v___x_1072_ = 1ULL;
return v___x_1072_;
}
else
{
uint64_t v___x_1073_; 
v___x_1073_ = 0ULL;
return v___x_1073_;
}
}
}
#undef TRISM_Q_l_OpenAiQuarticQuery_u64Eq
#undef TRISM_Q_l_OpenAiQuarticQuery_driftIdentity4Check64
#undef TRISM_Q_l_OpenAiQuarticQuery_u64Le
#undef TRISM_Q_l_OpenAiQuarticQuery_forrelationBothCheck64
#undef TRISM_Q_l_OpenAiQuarticQuery_classicalMarginCheck64
#undef TRISM_Q_l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

/* ==================== Pillar 1: Outward Pointers, Circuit Transcripts, Integer Forrelation ==================== */

static int circuit6_valid(const uint8_t x[4], const uint8_t g[6]) {
    return (g[0] == (x[0] ^ x[1])) && (g[1] == (x[2] ^ x[3])) &&
           (g[2] == (g[0] ^ g[1])) && (g[3] == (x[0] & x[1])) &&
           (g[4] == (x[2] & x[3])) && (g[5] == (g[3] | g[4]));
}

static int certify_pillar1_pointers_and_circuits(void) {
    /* 1a. Verify outward-pointer uniqueness on m = 16 with planted winner iStar = 11 */
    unsigned m = 16u, iStar = 11u;
    uint8_t X[16][16];
    unsigned ptr[16][16];
    unsigned i, j, winners = 0u;

    for (i = 0u; i < m; ++i) {
        for (j = 0u; j < m; ++j) {
            X[i][j] = 1u;
            ptr[i][j] = (i + j) % m;
        }
    }
    for (i = 0u; i < m; ++i) {
        if (i != iStar) {
            unsigned zero_pos = (3u * i + 5u) % m;
            X[i][zero_pos] = 0u;
            ptr[iStar][i] = zero_pos;
        }
    }
    for (i = 0u; i < m; ++i) {
        int all_ones = 1, all_zero_ptr = 1;
        for (j = 0u; j < m; ++j) {
            if (!X[i][j]) all_ones = 0;
            if (j != i && X[j][ptr[i][j]] != 0u) all_zero_ptr = 0;
        }
        if (all_ones && all_zero_ptr) winners++;
    }
    if (winners != 1u) return 0;

    /* 1b. Verify topological DAG fan-in-2 circuit transcript soundness (6-gate parity + majority) */
    for (unsigned inp_mask = 0u; inp_mask < 16u; ++inp_mask) {
        uint8_t x[4], tr[6];
        for (i = 0u; i < 4u; ++i) x[i] = (uint8_t)((inp_mask >> i) & 1u);
        tr[0] = (uint8_t)(x[0] ^ x[1]);
        tr[1] = (uint8_t)(x[2] ^ x[3]);
        tr[2] = (uint8_t)(tr[0] ^ tr[1]);
        tr[3] = (uint8_t)(x[0] & x[1]);
        tr[4] = (uint8_t)(x[2] & x[3]);
        tr[5] = (uint8_t)(tr[3] | tr[4]);

        if (!circuit6_valid(x, tr)) return 0;
        for (unsigned flip = 1u; flip < 64u; ++flip) {
            uint8_t bad[6];
            for (unsigned g = 0u; g < 6u; ++g) {
                bad[g] = (uint8_t)(tr[g] ^ ((flip >> g) & 1u));
            }
            if (circuit6_valid(x, bad)) return 0;
        }
    }
    return 1;
}

static void wht_inplace_int64(int64_t *v, unsigned n) {
    unsigned len, i, j;
    for (len = 1u; len < n; len <<= 1u) {
        for (i = 0u; i < n; i += (len << 1u)) {
            for (j = 0u; j < len; ++j) {
                int64_t a = v[i + j];
                int64_t b = v[i + j + len];
                v[i + j]       = a + b;
                v[i + j + len] = a - b;
            }
        }
    }
}

static int64_t kfold_forrelation_num(unsigned k, unsigned m, const int8_t *z_flat) {
    int64_t buf[256];
    unsigned i, layer;
    int64_t total = 0;

    for (i = 0u; i < m; ++i) buf[i] = (int64_t)z_flat[(k - 1u) * m + i];
    for (layer = k - 1u; layer > 0u; --layer) {
        wht_inplace_int64(buf, m);
        for (i = 0u; i < m; ++i) {
            buf[i] *= (int64_t)z_flat[(layer - 1u) * m + i];
        }
    }
    for (i = 0u; i < m; ++i) total += buf[i];
    return total;
}

static int8_t bent_sign(unsigned a, unsigned b) {
    unsigned p = a & b, par = 0u;
    while (p) {
        par ^= (p & 1u);
        p >>= 1u;
    }
    return par ? (int8_t)-1 : (int8_t)1;
}

static int certify_forrelation_exhaustive_m4(unsigned *checked) {
    uint64_t M = 8u, pow5k = 1024u;
    for (unsigned mask0 = 0u; mask0 < 16u; ++mask0) {
        for (unsigned mask1 = 0u; mask1 < 16u; ++mask1) {
            int8_t z[8];
            for (unsigned i = 0u; i < 4u; ++i) {
                z[i]      = ((mask0 >> i) & 1u) ? (int8_t)-1 : (int8_t)1;
                z[4u + i] = ((mask1 >> i) & 1u) ? (int8_t)-1 : (int8_t)1;
            }
            int64_t N = kfold_forrelation_num(2u, 4u, z);
            uint64_t nPos = (N >= 0) ? (uint64_t)N : 0u;
            uint64_t nNeg = (N < 0)  ? (uint64_t)(-N) : 0u;
            if (l_OpenAiQuarticQuery_forrelationBothCheck64(nPos, nNeg, M, pow5k)) return 0;
            (*checked)++;
        }
    }
    return 1;
}

static int certify_pillar1_forrelation(unsigned *cases_checked) {
    unsigned qs[4] = { 1u, 2u, 3u, 4u }; /* m = 4, 16, 64, 256 */
    unsigned checked = 0u;

    for (unsigned qi = 0u; qi < 4u; ++qi) {
        unsigned sqrt_m = 1u << qs[qi];
        unsigned m = sqrt_m * sqrt_m;
        for (unsigned k = 2u; k <= 4u; ++k) {
            uint64_t M = (uint64_t)m;
            uint64_t pow5k = (uint64_t)1u << (5u * k);
            int8_t z[4 * 256];

            for (unsigned l = 1u; l < k; ++l) M *= (uint64_t)sqrt_m;

            /* Bent eigenfunction WHT(bent) = sqrt(m) * bent gives exact Phi = +1 and Phi = 0
             * witnesses at k = 2, and alternating bent layers test promise disjointness for k = 3, 4. */
            if (k == 2u) {
                for (unsigned a = 0u; a < sqrt_m; ++a) {
                    for (unsigned b = 0u; b < sqrt_m; ++b) {
                        int8_t sgn = bent_sign(a, b);
                        z[0u * m + a * sqrt_m + b] = sgn;
                        z[1u * m + a * sqrt_m + b] = sgn;
                    }
                }
                int64_t N_yes = kfold_forrelation_num(2u, m, z);
                if ((uint64_t)N_yes != M) return 0;
                if (l_OpenAiQuarticQuery_forrelationBothCheck64((uint64_t)N_yes, 0u, M, pow5k)) return 0;
                checked++;

                for (unsigned a = 0u; a < sqrt_m; ++a) {
                    if (a & 1u) {
                        for (unsigned b = 0u; b < sqrt_m; ++b) {
                            z[a * sqrt_m + b] = (int8_t)(-z[a * sqrt_m + b]);
                        }
                    }
                }
                if (kfold_forrelation_num(2u, m, z) != 0) return 0;
                if (l_OpenAiQuarticQuery_forrelationBothCheck64(0u, 0u, M, pow5k)) return 0;
                checked++;
            } else {
                for (unsigned l = 0u; l < k; ++l) {
                    for (unsigned a = 0u; a < sqrt_m; ++a) {
                        for (unsigned b = 0u; b < sqrt_m; ++b) {
                            z[l * m + a * sqrt_m + b] = (l % 2u == 0u) ? bent_sign(a, b) : (int8_t)1;
                        }
                    }
                }
                int64_t N_k = kfold_forrelation_num(k, m, z);
                uint64_t nPos = (N_k >= 0) ? (uint64_t)N_k : 0u;
                uint64_t nNeg = (N_k < 0)  ? (uint64_t)(-N_k) : 0u;
                if (l_OpenAiQuarticQuery_forrelationBothCheck64(nPos, nNeg, M, pow5k)) return 0;
                checked++;
            }
        }
    }

    if (!certify_forrelation_exhaustive_m4(&checked)) return 0;
    *cases_checked = checked;
    return 1;
}

/* ==================== Pillar 2: Probabilistic-Comparison Tournament Exact Tree (Prop. 3.2) ==================== */

static Q64 exact_exp_weight(unsigned m, uint64_t D, const uint64_t a[6][6],
                            unsigned T, const uint64_t w[6]) {
    uint64_t W = 0u;
    unsigned i, p;
    Q64 acc = { 0u, 1u };

    for (i = 0u; i < m; ++i) W += w[i];
    if (T == 0u) return q64_norm(W, 1u);
    if (W == 0u) return q64_norm(0u, 1u);

    for (p = 0u; p < m; ++p) {
        if (w[p] == 0u) continue;
        uint64_t wn[6];
        Q64 sub, term;
        for (i = 0u; i < m; ++i) wn[i] = w[i] * a[i][p];
        sub = exact_exp_weight(m, D, a, T - 1u, wn);
        term = q64_mul_frac(sub, w[p], W * D);
        acc = q64_add(acc, term);
    }
    return acc;
}

static Q64 exact_miss_prob(unsigned m, const uint64_t a[6][6], unsigned iStar,
                           unsigned T, const uint64_t w[6]) {
    uint64_t W = 0u;
    unsigned i, p;
    Q64 acc = { 0u, 1u };

    if (T == 0u) return q64_norm(1u, 1u);
    for (i = 0u; i < m; ++i) W += w[i];
    if (W == 0u) return q64_norm(1u, 1u);

    for (p = 0u; p < m; ++p) {
        if (p == iStar || w[p] == 0u) continue;
        uint64_t wn[6];
        Q64 sub, term;
        for (i = 0u; i < m; ++i) wn[i] = w[i] * a[i][p];
        sub = exact_miss_prob(m, a, iStar, T - 1u, wn);
        term = q64_mul_frac(sub, w[p], W);
        acc = q64_add(acc, term);
    }
    return acc;
}

static int certify_pillar2_tournament(unsigned *drift_checks, unsigned *tree_checks) {
    /* Adversarial non-transitive 4-candidate tournament:
     * Candidate 0 is dominant (beats 1,2,3 with prob 9/10 = D-e, D=10, e=1).
     * Candidates {1,2,3} form a rock-paper-scissors Condorcet cycle with zero-gap 5/10 ties! */
    static const uint64_t A4[6][6] = {
        { 0u, 9u, 9u, 10u, 0u, 0u },
        { 1u, 0u, 8u,  2u, 0u, 0u },
        { 1u, 2u, 0u,  5u, 0u, 0u },
        { 0u, 8u, 5u,  0u, 0u, 0u },
        { 0u, 0u, 0u,  0u, 0u, 0u },
        { 0u, 0u, 0u,  0u, 0u, 0u }
    };
    uint64_t D = 10u, e = 1u;
    uint64_t w1[6] = { 1u, 1u, 1u, 1u, 0u, 0u };
    unsigned T, trial;
    unsigned d_cnt = 0u, t_cnt = 0u;

    /* Check complementarity */
    for (unsigned i = 0u; i < 4u; ++i) {
        if (A4[i][i] != 0u) return 0;
        for (unsigned j = 0u; j < 4u; ++j) {
            if (i != j && A4[i][j] + A4[j][i] != D) return 0;
        }
    }

    /* Check M5 unboxed uint64_t drift kernel across 1000 deterministic weight/matrix tuples */
    {
        uint64_t rng = 0x9e3779b97f4a7c15ULL;
        for (trial = 0u; trial < 1000u; ++trial) {
            uint64_t w0, ww1, w2, w3, dval;
            uint64_t a01, a02, a03, a12, a13, a23;
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            w0 = (rng & 0xffu) + 1u;
            ww1 = ((rng >> 8u) & 0xffu) + 1u;
            w2 = ((rng >> 16u) & 0xffu) + 1u;
            w3 = ((rng >> 24u) & 0xffu) + 1u;
            dval = ((rng >> 32u) & 0x3ffu) + 10u;
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            a01 = rng % (dval + 1u);
            a02 = (rng >> 10u) % (dval + 1u);
            a03 = (rng >> 20u) % (dval + 1u);
            a12 = (rng >> 30u) % (dval + 1u);
            a13 = (rng >> 40u) % (dval + 1u);
            a23 = (rng >> 50u) % (dval + 1u);
            if (!l_OpenAiQuarticQuery_driftIdentity4Check64(
                    w0, ww1, w2, w3,
                    a01, dval - a01, a02, dval - a02, a03, dval - a03,
                    a12, dval - a12, a13, dval - a13, a23, dval - a23, dval)) {
                return 0;
            }
            d_cnt++;
        }
    }

    /* Exact Markov tree checks for T = 1..5 (2*T*e <= D holds for all T <= 5!) */
    for (T = 1u; T <= 5u; ++T) {
        Q64 ew = exact_exp_weight(4u, D, A4, T, w1);
        Q64 mp = exact_miss_prob(4u, A4, 0u, T, w1);
        uint64_t pow2T = (uint64_t)1u << T;
        Q64 lhs_ew = q64_mul_frac(ew, pow2T, 1u);
        Q64 rhs_ew = q64_norm(4u, 1u);
        Q64 lhs_mp = q64_mul_frac(mp, pow2T, 1u);
        Q64 rhs_mp = q64_norm(8u, 1u);
        if (2u * T * e > D) return 0;
        if (!q64_le(lhs_ew, rhs_ew)) return 0;
        if (!q64_le(lhs_mp, rhs_mp)) return 0;
        if (l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64(pow2T, ew.num, ew.den, 4ULL) != 1ULL) return 0;
        t_cnt++;
    }

    *drift_checks = d_cnt;
    *tree_checks = t_cnt;
    return 1;
}

/* ==================== Pillar 3: Adaptive Direct-Product Bellman & Classical Margin ==================== */

/* Hard single-coordinate Boolean function: 3-bit PARITY on uniform 8-point domain.
 * Depth L=0 -> opt=4, L=1 -> opt=4, L=2 -> opt=4, L=3 -> opt=8!
 * Also test biased 3-bit majority (weights 1..8) where L=1 strictly improves over L=0. */
static void split_mask_by_bit(unsigned dom, unsigned mask, unsigned q,
                              unsigned *m0_out, unsigned *m1_out) {
    unsigned m0 = 0u, m1 = 0u;
    for (unsigned u = 0u; u < dom; ++u) {
        if ((mask >> u) & 1u) {
            if ((u >> q) & 1u) m1 |= (1u << u);
            else m0 |= (1u << u);
        }
    }
    *m0_out = m0;
    *m1_out = m1;
}

static unsigned bellman_single(unsigned dom, unsigned numQ, const unsigned *w,
                               const uint8_t *tgt, unsigned mask, unsigned bud) {
    unsigned w0 = 0u, w1 = 0u, best;
    for (unsigned u = 0u; u < dom; ++u) {
        if ((mask >> u) & 1u) {
            if (tgt[u]) w1 += w[u];
            else w0 += w[u];
        }
    }
    best = (w0 > w1) ? w0 : w1;
    if (bud == 0u) return best;
    for (unsigned q = 0u; q < numQ; ++q) {
        unsigned m0, m1, s;
        split_mask_by_bit(dom, mask, q, &m0, &m1);
        s = bellman_single(dom, numQ, w, tgt, m0, bud - 1u) +
            bellman_single(dom, numQ, w, tgt, m1, bud - 1u);
        if (s > best) best = s;
    }
    return best;
}

/* Maximum correct weight over ALL adaptively interleaved r=2 decision trees respecting (b0, b1). */
static unsigned max_adaptive_r2(unsigned dom, unsigned numQ, const unsigned *w,
                                const uint8_t *tgt, unsigned mA, unsigned mB,
                                unsigned bA, unsigned bB) {
    unsigned best = bellman_single(dom, numQ, w, tgt, mA, 0u) *
                    bellman_single(dom, numQ, w, tgt, mB, 0u);
    if (bA > 0u) {
        for (unsigned q = 0u; q < numQ; ++q) {
            unsigned m0, m1, s;
            split_mask_by_bit(dom, mA, q, &m0, &m1);
            s = max_adaptive_r2(dom, numQ, w, tgt, m0, mB, bA - 1u, bB) +
                max_adaptive_r2(dom, numQ, w, tgt, m1, mB, bA - 1u, bB);
            if (s > best) best = s;
        }
    }
    if (bB > 0u) {
        for (unsigned q = 0u; q < numQ; ++q) {
            unsigned m0, m1, s;
            split_mask_by_bit(dom, mB, q, &m0, &m1);
            s = max_adaptive_r2(dom, numQ, w, tgt, mA, m0, bA, bB - 1u) +
                max_adaptive_r2(dom, numQ, w, tgt, mA, m1, bA, bB - 1u);
            if (s > best) best = s;
        }
    }
    return best;
}

static int certify_pillar3_direct_product_and_margin(unsigned *dp_checks) {
    static const unsigned w_unif[8] = { 1u, 1u, 1u, 1u, 1u, 1u, 1u, 1u };
    static const unsigned w_skew[8] = { 3u, 1u, 5u, 2u, 4u, 7u, 1u, 6u };
    static const uint8_t tgt_par[8] = { 0u, 1u, 1u, 0u, 1u, 0u, 0u, 1u };
    static const uint8_t tgt_maj[8] = { 0u, 0u, 0u, 1u, 0u, 1u, 1u, 1u };
    unsigned bA, bB, cnt = 0u;

    /* Exhaustively check that optimal adaptive interleaved r=2 tree ALWAYS satisfies
     * max_adaptive_r2(bA, bB) == bellman_single(bA) * bellman_single(bB)! */
    for (bA = 0u; bA <= 3u; ++bA) {
        for (bB = 0u; bB <= 3u; ++bB) {
            unsigned opt_par = max_adaptive_r2(8u, 3u, w_unif, tgt_par, 0xffu, 0xffu, bA, bB);
            unsigned prod_par = bellman_single(8u, 3u, w_unif, tgt_par, 0xffu, bA) *
                                bellman_single(8u, 3u, w_unif, tgt_par, 0xffu, bB);
            unsigned opt_maj = max_adaptive_r2(8u, 3u, w_skew, tgt_maj, 0xffu, 0xffu, bA, bB);
            unsigned prod_maj = bellman_single(8u, 3u, w_skew, tgt_maj, 0xffu, bA) *
                                bellman_single(8u, 3u, w_skew, tgt_maj, 0xffu, bB);
            if (opt_par != prod_par) return 0;
            if (opt_maj != prod_maj) return 0;
            cnt += 2u;
        }
    }

    /* Check base exponential address suppression: 16 * 2^20 <= 3^20 */
    {
        uint64_t p2 = (uint64_t)1u << 20u;
        uint64_t p3 = 1u;
        unsigned i;
        for (i = 0u; i < 20u; ++i) p3 *= 3u;
        if (!(16u * p2 <= p3)) return 0;
        /* Verify M5 classicalMarginCheck64 on valid Proposition 4.2 parameters
         * (100*G <= m*L and 100*G*2^r <= 3^r, with m^2*L*3^r < 2^64). */
        if (!l_OpenAiQuarticQuery_classicalMarginCheck64(64u, 16u, 10u, p2, p3)) return 0;
        if (!l_OpenAiQuarticQuery_classicalMarginCheck64(1024u, 256u, 33u, p2, p3)) return 0;
        if (!l_OpenAiQuarticQuery_classicalMarginCheck64(256u, 64u, 160u, p2 * 16u, p3 * 81u)) return 0;
        cnt += 4u;
    }

    *dp_checks = cnt;
    return 1;
}

/* ==================== Pillar 4: Universal Huang Signed-Cube Matrix (Lemma 6.3) ==================== */

static int8_t huang_entry(unsigned j, unsigned x, unsigned y) {
    unsigned half;
    if (j == 0u) return 0;
    half = 1u << (j - 1u);
    if (x < half) {
        if (y < half) return huang_entry(j - 1u, x, y);
        return (x == y - half) ? (int8_t)1 : (int8_t)0;
    } else {
        if (y < half) return (x - half == y) ? (int8_t)1 : (int8_t)0;
        return (int8_t)(-huang_entry(j - 1u, x - half, y - half));
    }
}

static unsigned popcount_u(unsigned v) {
    unsigned c = 0u;
    while (v) { c += (v & 1u); v >>= 1u; }
    return c;
}

static int certify_pillar4_huang_cubes(unsigned *max_dim_verified) {
    unsigned j;
    for (j = 1u; j <= 8u; ++j) {
        unsigned n = 1u << j;
        int8_t H[256][256];
        unsigned x, y, z;
        for (x = 0u; x < n; ++x) {
            for (y = 0u; y < n; ++y) {
                int8_t v = huang_entry(j, x, y);
                unsigned diff = popcount_u(x ^ y);
                H[x][y] = v;
                if (diff == 1u) {
                    if (v != 1 && v != -1) return 0;
                } else {
                    if (v != 0) return 0;
                }
            }
        }
        /* Symmetry & zero diagonal & exact square (H'_j)^2 = j * I */
        for (x = 0u; x < n; ++x) {
            if (H[x][x] != 0) return 0;
            for (z = 0u; z < n; ++z) {
                int64_t dot = 0;
                if (H[x][z] != H[z][x]) return 0;
                for (y = 0u; y < n; ++y) {
                    dot += (int64_t)H[x][y] * (int64_t)H[y][z];
                }
                if (dot != ((x == z) ? (int64_t)j : (int64_t)0)) return 0;
            }
        }
    }
    *max_dim_verified = 8u;
    return 1;
}

/* ==================== Pillar 6: Exact Decision-Tree Cost of Unique Search ==================== */

/* Inputs u < n are the one-hot strings e_u and input u = n is the all-zero string; query q reads
 * bit q (answer 1 iff u == q); the target is OR (1 iff u != n); the hard distribution puts weight n
 * on the all-zero string and weight 1 on each one-hot string.  The table below is the Bellman
 * recursion of `bellmanVal` in the Lean file, computed over all 2^(n+1) sub-populations. */
static int certify_pillar6_unique_search(unsigned *search_checks) {
    static unsigned val[2][2048];
    unsigned cnt = 0u;
    for (unsigned n = 1u; n <= 10u; ++n) {
        unsigned n_masks = 1u << (n + 1u);
        unsigned full = n_masks - 1u;
        unsigned *prev = val[0];
        unsigned *cur = val[1];
        for (unsigned mask = 0u; mask < n_masks; ++mask) {
            unsigned hot = 0u, zero;
            for (unsigned u = 0u; u < n; ++u) hot += (mask >> u) & 1u;
            zero = ((mask >> n) & 1u) ? n : 0u;
            prev[mask] = (hot > zero) ? hot : zero;
        }
        for (unsigned L = 0u; L <= n + 2u; ++L) {
            unsigned expect = n + ((L < n) ? L : n);
            if (L > 0u) {
                unsigned *tmp;
                for (unsigned mask = 0u; mask < n_masks; ++mask) {
                    unsigned best = prev[mask];
                    for (unsigned q = 0u; q < n; ++q) {
                        unsigned bit = 1u << q;
                        unsigned s = prev[mask & ~bit] + prev[mask & bit];
                        if (s > best) best = s;
                    }
                    cur[mask] = best;
                }
                tmp = prev; prev = cur; cur = tmp;
            }
            if (prev[full] != expect) return 0;
            if (L <= n && ((3u * prev[full] >= 4u * n) != (n <= 3u * L))) return 0;
            cnt++;
        }
    }
    *search_checks = cnt;
    return 1;
}

int main(void) {
    unsigned forr_cases = 0u, drift_checks = 0u, tree_checks = 0u, dp_checks = 0u, max_dim = 0u;
    unsigned search_checks = 0u;

    if (!certify_pillar1_pointers_and_circuits()) {
        fprintf(stderr, "FAIL: Pillar 1 (outward pointers / topological circuits)\n");
        return 1;
    }
    if (!certify_pillar1_forrelation(&forr_cases)) {
        fprintf(stderr, "FAIL: Pillar 1 (exact integer k-fold Forrelation)\n");
        return 1;
    }
    if (!certify_pillar2_tournament(&drift_checks, &tree_checks)) {
        fprintf(stderr, "FAIL: Pillar 2 (probabilistic-comparison tournament Prop. 3.2)\n");
        return 1;
    }
    if (!certify_pillar3_direct_product_and_margin(&dp_checks)) {
        fprintf(stderr, "FAIL: Pillar 3 (adaptive direct-product Bellman Lemma 4.1 / margin Prop. 4.2)\n");
        return 1;
    }
    if (!certify_pillar4_huang_cubes(&max_dim)) {
        fprintf(stderr, "FAIL: Pillar 4 (Huang signed-cube identity Lemma 6.3)\n");
        return 1;
    }
    if (!certify_pillar6_unique_search(&search_checks)) {
        fprintf(stderr, "FAIL: Pillar 6 (exact decision-tree cost of unique search)\n");
        return 1;
    }

    printf("{\n");
    printf("  \"certifier\": \"openai_quartic_query_cert\",\n");
    printf("  \"status\": \"PASS\",\n");
    printf("  \"pillar1_pointers_circuits\": \"PASS\",\n");
    printf("  \"pillar1_forrelation_cases\": %u,\n", forr_cases);
    printf("  \"pillar2_drift_kernel_checks\": %u,\n", drift_checks);
    printf("  \"pillar2_exact_markov_tree_depths\": %u,\n", tree_checks);
    printf("  \"pillar3_adaptive_dp_and_margin_checks\": %u,\n", dp_checks);
    printf("  \"pillar4_huang_max_dim\": %u,\n", max_dim);
    printf("  \"pillar6_unique_search_checks\": %u\n", search_checks);
    printf("}\n");
    return 0;
}
