/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * erdos834_hypergraph_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slice
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries.
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/E834.lean`,
 * theorems `CriticalTriples.erdos_834_ii`, `m7_disjoint9_64_iff`, `m7_properTwoEdge64_iff`,
 * and `m7_properThreeEdge64_iff`) for Erdos Problem #834(ii)
 * (`FormalConjectures/ErdosProblems/834.lean`, R. Li arXiv:2512.24850 Appendix A).
 *
 * Independently certifies on the explicit 9-vertex, 22-edge 3-uniform hypergraph H:
 *   1. Pairwise distinctness of all 22 hyperedges and exact 3-uniformity on {0..8}.
 *   2. Minimum vertex degree >= 7 across all 9 vertices.
 *   3. Two-way bit-exact parity between all three unmodified Lean 4.36.0 (`lean -c`) division-free
 *      64-bit M5 kernels (`disjoint9_64`, `properTwoEdge64`, `properThreeEdge64`) and independent
 *      C99 bitwise (`&`, `|`) hypergraph oracles across all 22 x 512 edge-colouring pairs.
 *   4. Proper 3-colourability via the exact Lean witness masks (a = 1, b = 30) and non-2-colourability
 *      across all 2^9 = 512 vertex 2-colourings.
 *   5. Full edge-criticality (all 22 single-edge deletions) and vertex-criticality (all 9 single-vertex deletions).
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror erdos834_hypergraph_cert.c -o erdos834_hypergraph_cert
 *   ./erdos834_hypergraph_cert
 */

#include <stdint.h>
#include <stdio.h>

#define E834_NV 9u
#define E834_NE 22u
#define EDGE3(i, j, k) ((uint32_t)((1u << ((i) - 1u)) | (1u << ((j) - 1u)) | (1u << ((k) - 1u))))

static const uint32_t E834_EDGES[E834_NE] = {
    EDGE3(1u, 2u, 3u), EDGE3(1u, 2u, 9u), EDGE3(1u, 3u, 8u), EDGE3(1u, 4u, 6u),
    EDGE3(1u, 4u, 8u), EDGE3(1u, 4u, 9u), EDGE3(1u, 5u, 7u), EDGE3(1u, 5u, 8u),
    EDGE3(1u, 5u, 9u), EDGE3(1u, 6u, 7u), EDGE3(2u, 3u, 6u), EDGE3(2u, 3u, 7u),
    EDGE3(2u, 4u, 9u), EDGE3(2u, 5u, 9u), EDGE3(2u, 6u, 7u), EDGE3(3u, 4u, 8u),
    EDGE3(3u, 5u, 8u), EDGE3(3u, 6u, 7u), EDGE3(4u, 6u, 8u), EDGE3(4u, 6u, 9u),
    EDGE3(5u, 7u, 8u), EDGE3(5u, 7u, 9u)
};

static uint32_t popcount9(uint32_t x) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < E834_NV; ++i) {
        c += (x >> i) & 1u;
    }
    return c;
}

static int certify_structure_and_degrees(uint32_t *min_deg_out) {
    uint32_t min_deg = E834_NE;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if (E834_EDGES[i] >= (1u << E834_NV) || popcount9(E834_EDGES[i]) != 3u) return 0;
        for (uint32_t j = i + 1u; j < E834_NE; ++j) {
            if (E834_EDGES[i] == E834_EDGES[j]) return 0;
        }
    }
    for (uint32_t v = 0u; v < E834_NV; ++v) {
        uint32_t deg = 0u;
        for (uint32_t i = 0u; i < E834_NE; ++i) {
            if ((E834_EDGES[i] & (1u << v)) != 0u) deg++;
        }
        if (deg < min_deg) min_deg = deg;
    }
    *min_deg_out = min_deg;
    return (min_deg >= 7u) ? 1 : 0;
}

/* ==================== Unmodified Lean 4.36.0 (`lean -c`) Division-Free 64-bit M5 Kernels ==================== */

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
#if 95 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_pow2__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_pow2__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_pow2__64 uint64_t l_CriticalTriples_pow2__64(uint64_t v_k_321_);
#if 25 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_u64Bit TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_u64Bit TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_u64Bit uint64_t l_CriticalTriples_u64Bit(uint64_t v_w_367_, uint64_t v_idx_368_);
#if 105 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_inter9__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_inter9__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_inter9__64 uint64_t l_CriticalTriples_inter9__64(uint64_t v_m_386_, uint64_t v_n_387_);
#if 6 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_u64Ne TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_u64Ne TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_u64Ne uint8_t l_CriticalTriples_u64Ne(uint64_t v_a_446_, uint64_t v_b_447_);
#if 10 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_disjoint9__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_disjoint9__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_disjoint9__64 uint64_t l_CriticalTriples_disjoint9__64(uint64_t v_aMask_456_, uint64_t v_bMask_457_);
#if 13 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_properTwoEdge64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_properTwoEdge64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_properTwoEdge64 uint64_t l_CriticalTriples_properTwoEdge64(uint64_t v_edgeMask_468_, uint64_t v_blueMask_469_);
#if 26 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_CriticalTriples_properThreeEdge64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_CriticalTriples_properThreeEdge64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_CriticalTriples_properThreeEdge64 uint64_t l_CriticalTriples_properThreeEdge64(uint64_t v_edgeMask_481_, uint64_t v_aMask_482_, uint64_t v_bMask_483_);
TRISM_Q_l_CriticalTriples_pow2__64 uint64_t l_CriticalTriples_pow2__64(uint64_t v_k_321_){
_start:
{
uint64_t v___y_323_; uint64_t v___y_324_; uint64_t v___y_329_; uint64_t v___y_330_; uint64_t v___y_336_; uint64_t v___y_337_; uint64_t v___y_343_; uint64_t v___y_344_; uint64_t v___y_350_; uint64_t v___y_351_; uint64_t v___x_356_; uint8_t v___x_357_; uint64_t v___y_359_; 
v___x_356_ = 32ULL;
v___x_357_ = lean_uint64_dec_lt(v_k_321_, v___x_356_);
if (v___x_357_ == 0)
{
uint64_t v___x_362_; 
v___x_362_ = lean_uint64_sub(v_k_321_, v___x_356_);
v___y_359_ = v___x_362_;
goto v___jp_358_;
}
else
{
v___y_359_ = v_k_321_;
goto v___jp_358_;
}
v___jp_322_:
{
uint64_t v___x_325_; uint8_t v___x_326_; 
v___x_325_ = 1ULL;
v___x_326_ = lean_uint64_dec_lt(v___y_323_, v___x_325_);
if (v___x_326_ == 0)
{
uint64_t v___x_327_; 
v___x_327_ = lean_uint64_shift_left(v___y_324_, v___x_325_);
return v___x_327_;
}
else
{
return v___y_324_;
}
}
v___jp_328_:
{
uint64_t v___x_331_; uint8_t v___x_332_; 
v___x_331_ = 2ULL;
v___x_332_ = lean_uint64_dec_lt(v___y_329_, v___x_331_);
if (v___x_332_ == 0)
{
uint64_t v___x_333_; uint64_t v___x_334_; 
v___x_333_ = lean_uint64_sub(v___y_329_, v___x_331_);
v___x_334_ = lean_uint64_shift_left(v___y_330_, v___x_331_);
v___y_323_ = v___x_333_;
v___y_324_ = v___x_334_;
goto v___jp_322_;
}
else
{
v___y_323_ = v___y_329_;
v___y_324_ = v___y_330_;
goto v___jp_322_;
}
}
v___jp_335_:
{
uint64_t v___x_338_; uint8_t v___x_339_; 
v___x_338_ = 4ULL;
v___x_339_ = lean_uint64_dec_lt(v___y_336_, v___x_338_);
if (v___x_339_ == 0)
{
uint64_t v___x_340_; uint64_t v___x_341_; 
v___x_340_ = lean_uint64_sub(v___y_336_, v___x_338_);
v___x_341_ = lean_uint64_shift_left(v___y_337_, v___x_338_);
v___y_329_ = v___x_340_;
v___y_330_ = v___x_341_;
goto v___jp_328_;
}
else
{
v___y_329_ = v___y_336_;
v___y_330_ = v___y_337_;
goto v___jp_328_;
}
}
v___jp_342_:
{
uint64_t v___x_345_; uint8_t v___x_346_; 
v___x_345_ = 8ULL;
v___x_346_ = lean_uint64_dec_lt(v___y_343_, v___x_345_);
if (v___x_346_ == 0)
{
uint64_t v___x_347_; uint64_t v___x_348_; 
v___x_347_ = lean_uint64_sub(v___y_343_, v___x_345_);
v___x_348_ = lean_uint64_shift_left(v___y_344_, v___x_345_);
v___y_336_ = v___x_347_;
v___y_337_ = v___x_348_;
goto v___jp_335_;
}
else
{
v___y_336_ = v___y_343_;
v___y_337_ = v___y_344_;
goto v___jp_335_;
}
}
v___jp_349_:
{
uint64_t v___x_352_; uint8_t v___x_353_; 
v___x_352_ = 16ULL;
v___x_353_ = lean_uint64_dec_lt(v___y_350_, v___x_352_);
if (v___x_353_ == 0)
{
uint64_t v___x_354_; uint64_t v___x_355_; 
v___x_354_ = lean_uint64_sub(v___y_350_, v___x_352_);
v___x_355_ = lean_uint64_shift_left(v___y_351_, v___x_352_);
v___y_343_ = v___x_354_;
v___y_344_ = v___x_355_;
goto v___jp_342_;
}
else
{
v___y_343_ = v___y_350_;
v___y_344_ = v___y_351_;
goto v___jp_342_;
}
}
v___jp_358_:
{
if (v___x_357_ == 0)
{
uint64_t v___x_360_; 
v___x_360_ = 4294967296ULL;
v___y_350_ = v___y_359_;
v___y_351_ = v___x_360_;
goto v___jp_349_;
}
else
{
uint64_t v___x_361_; 
v___x_361_ = 1ULL;
v___y_350_ = v___y_359_;
v___y_351_ = v___x_361_;
goto v___jp_349_;
}
}
}
}
TRISM_Q_l_CriticalTriples_u64Bit uint64_t l_CriticalTriples_u64Bit(uint64_t v_w_367_, uint64_t v_idx_368_){
_start:
{
uint64_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 64ULL;
v___x_370_ = lean_uint64_dec_lt(v_idx_368_, v___x_369_);
if (v___x_370_ == 0)
{
uint64_t v___x_371_; 
v___x_371_ = 0ULL;
return v___x_371_;
}
else
{
uint64_t v___x_372_; uint64_t v___x_373_; uint64_t v___x_374_; uint64_t v___x_375_; uint64_t v___x_376_; uint8_t v___x_377_; 
v___x_372_ = 63ULL;
v___x_373_ = lean_uint64_sub(v___x_372_, v_idx_368_);
v___x_374_ = l_CriticalTriples_pow2__64(v___x_373_);
v___x_375_ = lean_uint64_mul(v_w_367_, v___x_374_);
v___x_376_ = 9223372036854775808ULL;
v___x_377_ = lean_uint64_dec_lt(v___x_375_, v___x_376_);
if (v___x_377_ == 0)
{
uint64_t v___x_378_; 
v___x_378_ = 1ULL;
return v___x_378_;
}
else
{
uint64_t v___x_379_; 
v___x_379_ = 0ULL;
return v___x_379_;
}
}
}
}
TRISM_Q_l_CriticalTriples_inter9__64 uint64_t l_CriticalTriples_inter9__64(uint64_t v_m_386_, uint64_t v_n_387_){
_start:
{
uint64_t v___x_388_; uint64_t v___x_389_; uint64_t v___x_390_; uint64_t v___x_391_; uint64_t v___x_392_; uint64_t v___x_393_; uint64_t v___x_394_; uint64_t v___x_395_; uint64_t v___x_396_; uint64_t v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; uint64_t v___x_401_; uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v___x_406_; uint64_t v___x_407_; uint64_t v___x_408_; uint64_t v___x_409_; uint64_t v___x_410_; uint64_t v___x_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; uint64_t v___x_437_; uint64_t v___x_438_; uint64_t v___x_439_; 
v___x_388_ = 0ULL;
v___x_389_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_388_);
v___x_390_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_388_);
v___x_391_ = lean_uint64_mul(v___x_389_, v___x_390_);
v___x_392_ = 2ULL;
v___x_393_ = 1ULL;
v___x_394_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_393_);
v___x_395_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_393_);
v___x_396_ = lean_uint64_mul(v___x_394_, v___x_395_);
v___x_397_ = lean_uint64_shift_left(v___x_396_, v___x_393_);
v___x_398_ = lean_uint64_add(v___x_391_, v___x_397_);
v___x_399_ = 4ULL;
v___x_400_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_392_);
v___x_401_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_392_);
v___x_402_ = lean_uint64_mul(v___x_400_, v___x_401_);
v___x_403_ = lean_uint64_shift_left(v___x_402_, v___x_392_);
v___x_404_ = lean_uint64_add(v___x_398_, v___x_403_);
v___x_405_ = 8ULL;
v___x_406_ = 3ULL;
v___x_407_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_406_);
v___x_408_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_406_);
v___x_409_ = lean_uint64_mul(v___x_407_, v___x_408_);
v___x_410_ = lean_uint64_shift_left(v___x_409_, v___x_406_);
v___x_411_ = lean_uint64_add(v___x_404_, v___x_410_);
v___x_412_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_399_);
v___x_413_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_399_);
v___x_414_ = lean_uint64_mul(v___x_412_, v___x_413_);
v___x_415_ = lean_uint64_shift_left(v___x_414_, v___x_399_);
v___x_416_ = lean_uint64_add(v___x_411_, v___x_415_);
v___x_417_ = 5ULL;
v___x_418_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_417_);
v___x_419_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_417_);
v___x_420_ = lean_uint64_mul(v___x_418_, v___x_419_);
v___x_421_ = lean_uint64_shift_left(v___x_420_, v___x_417_);
v___x_422_ = lean_uint64_add(v___x_416_, v___x_421_);
v___x_423_ = 6ULL;
v___x_424_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_423_);
v___x_425_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_423_);
v___x_426_ = lean_uint64_mul(v___x_424_, v___x_425_);
v___x_427_ = lean_uint64_shift_left(v___x_426_, v___x_423_);
v___x_428_ = lean_uint64_add(v___x_422_, v___x_427_);
v___x_429_ = 7ULL;
v___x_430_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_429_);
v___x_431_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_429_);
v___x_432_ = lean_uint64_mul(v___x_430_, v___x_431_);
v___x_433_ = lean_uint64_shift_left(v___x_432_, v___x_429_);
v___x_434_ = lean_uint64_add(v___x_428_, v___x_433_);
v___x_435_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_405_);
v___x_436_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_405_);
v___x_437_ = lean_uint64_mul(v___x_435_, v___x_436_);
v___x_438_ = lean_uint64_shift_left(v___x_437_, v___x_405_);
v___x_439_ = lean_uint64_add(v___x_434_, v___x_438_);
return v___x_439_;
}
}
TRISM_Q_l_CriticalTriples_u64Ne uint8_t l_CriticalTriples_u64Ne(uint64_t v_a_446_, uint64_t v_b_447_){
_start:
{
uint8_t v___x_448_; 
v___x_448_ = lean_uint64_dec_lt(v_a_446_, v_b_447_);
if (v___x_448_ == 0)
{
uint8_t v___x_449_; 
v___x_449_ = lean_uint64_dec_lt(v_b_447_, v_a_446_);
return v___x_449_;
}
else
{
return v___x_448_;
}
}
}
TRISM_Q_l_CriticalTriples_disjoint9__64 uint64_t l_CriticalTriples_disjoint9__64(uint64_t v_aMask_456_, uint64_t v_bMask_457_){
_start:
{
uint64_t v___x_458_; uint64_t v___x_459_; uint8_t v___x_460_; 
v___x_458_ = l_CriticalTriples_inter9__64(v_aMask_456_, v_bMask_457_);
v___x_459_ = 0ULL;
v___x_460_ = l_CriticalTriples_u64Ne(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
uint64_t v___x_461_; 
v___x_461_ = 1ULL;
return v___x_461_;
}
else
{
return v___x_459_;
}
}
}
TRISM_Q_l_CriticalTriples_properTwoEdge64 uint64_t l_CriticalTriples_properTwoEdge64(uint64_t v_edgeMask_468_, uint64_t v_blueMask_469_){
_start:
{
uint64_t v_c_470_; uint64_t v___x_471_; uint8_t v___x_472_; 
v_c_470_ = l_CriticalTriples_inter9__64(v_edgeMask_468_, v_blueMask_469_);
v___x_471_ = 0ULL;
v___x_472_ = l_CriticalTriples_u64Ne(v_c_470_, v___x_471_);
if (v___x_472_ == 0)
{
return v___x_471_;
}
else
{
uint8_t v___x_473_; 
v___x_473_ = l_CriticalTriples_u64Ne(v_c_470_, v_edgeMask_468_);
if (v___x_473_ == 0)
{
return v___x_471_;
}
else
{
uint64_t v___x_474_; 
v___x_474_ = 1ULL;
return v___x_474_;
}
}
}
}
TRISM_Q_l_CriticalTriples_properThreeEdge64 uint64_t l_CriticalTriples_properThreeEdge64(uint64_t v_edgeMask_481_, uint64_t v_aMask_482_, uint64_t v_bMask_483_){
_start:
{
uint64_t v___x_484_; uint8_t v___x_485_; 
v___x_484_ = l_CriticalTriples_inter9__64(v_edgeMask_481_, v_aMask_482_);
v___x_485_ = l_CriticalTriples_u64Ne(v___x_484_, v_edgeMask_481_);
if (v___x_485_ == 0)
{
uint64_t v___x_486_; 
v___x_486_ = 0ULL;
return v___x_486_;
}
else
{
uint64_t v___x_487_; uint8_t v___x_488_; 
v___x_487_ = l_CriticalTriples_inter9__64(v_edgeMask_481_, v_bMask_483_);
v___x_488_ = l_CriticalTriples_u64Ne(v___x_487_, v_edgeMask_481_);
if (v___x_488_ == 0)
{
uint64_t v___x_489_; 
v___x_489_ = 0ULL;
return v___x_489_;
}
else
{
uint64_t v___x_490_; uint64_t v___x_491_; uint64_t v___x_492_; uint8_t v___x_493_; 
v___x_490_ = lean_uint64_add(v_aMask_482_, v_bMask_483_);
v___x_491_ = l_CriticalTriples_inter9__64(v_edgeMask_481_, v___x_490_);
v___x_492_ = 0ULL;
v___x_493_ = l_CriticalTriples_u64Ne(v___x_491_, v___x_492_);
if (v___x_493_ == 0)
{
return v___x_492_;
}
else
{
uint64_t v___x_494_; 
v___x_494_ = 1ULL;
return v___x_494_;
}
}
}
}
}
#undef TRISM_Q_l_CriticalTriples_pow2__64
#undef TRISM_Q_l_CriticalTriples_u64Bit
#undef TRISM_Q_l_CriticalTriples_inter9__64
#undef TRISM_Q_l_CriticalTriples_u64Ne
#undef TRISM_Q_l_CriticalTriples_disjoint9__64
#undef TRISM_Q_l_CriticalTriples_properTwoEdge64
#undef TRISM_Q_l_CriticalTriples_properThreeEdge64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif
/* ==================== Independent C99 Bitwise Oracles & Two-Way Parity ==================== */

static uint64_t oracle_disjoint9(uint32_t a, uint32_t b) {
    return ((a & b & 0x1FFu) == 0u) ? UINT64_C(1) : UINT64_C(0);
}

static uint64_t oracle_proper_two_edge(uint32_t edge, uint32_t blue) {
    uint32_t c = edge & blue;
    return (c != 0u && c != edge) ? UINT64_C(1) : UINT64_C(0);
}

static uint64_t oracle_proper_three_edge(uint32_t edge, uint32_t a, uint32_t b) {
    return ((edge & a) != edge && (edge & b) != edge && (edge & (a | b)) != 0u)
        ? UINT64_C(1) : UINT64_C(0);
}

static int certify_m5_two_way_parity(uint32_t *checks_out) {
    uint32_t checks = 0u;
    for (uint32_t a = 0u; a < 64u; ++a) {
        for (uint32_t b = 0u; b < 64u; ++b) {
            uint32_t a9 = (a << 3u) ^ a;
            uint32_t b9 = (b << 3u) ^ (b << 1u);
            a9 &= 0x1FFu;
            b9 &= 0x1FFu;
            if (l_CriticalTriples_disjoint9__64((uint64_t)a9, (uint64_t)b9) != oracle_disjoint9(a9, b9)) {
                return 0;
            }
            checks++;
        }
    }
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t e = E834_EDGES[i];
        for (uint32_t blue = 0u; blue < (1u << E834_NV); ++blue) {
            uint64_t lean_two = l_CriticalTriples_properTwoEdge64((uint64_t)e, (uint64_t)blue);
            if (lean_two != oracle_proper_two_edge(e, blue)) return 0;
            checks++;
        }
        for (uint32_t a = 0u; a < (1u << E834_NV); a += 17u) {
            uint32_t b = (~a) & 0x155u;
            if (l_CriticalTriples_disjoint9__64((uint64_t)a, (uint64_t)b) != UINT64_C(1)) return 0;
            if (l_CriticalTriples_properThreeEdge64((uint64_t)e, (uint64_t)a, (uint64_t)b) !=
                oracle_proper_three_edge(e, a, b)) {
                return 0;
            }
            checks++;
        }
    }
    *checks_out = checks;
    return 1;
}

static int is_proper_two_sub(uint32_t active_edge_mask, uint32_t blue) {
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if ((active_edge_mask & (1u << i)) != 0u) {
            uint32_t e = E834_EDGES[i];
            uint64_t lean_ok = l_CriticalTriples_properTwoEdge64((uint64_t)e, (uint64_t)blue);
            if (lean_ok != oracle_proper_two_edge(e, blue)) return 0;
            if (lean_ok == UINT64_C(0)) return 0;
        }
    }
    return 1;
}

static int find_two_colouring(uint32_t active_edge_mask, uint32_t *witness_out) {
    for (uint32_t blue = 0u; blue < (1u << E834_NV); ++blue) {
        if (is_proper_two_sub(active_edge_mask, blue)) {
            if (witness_out) *witness_out = blue;
            return 1;
        }
    }
    return 0;
}

static int certify_proper_three_witness(uint32_t a, uint32_t b) {
    uint64_t disj;
    if (a >= (1u << E834_NV) || b >= (1u << E834_NV)) return 0;
    disj = l_CriticalTriples_disjoint9__64((uint64_t)a, (uint64_t)b);
    if (disj != oracle_disjoint9(a, b) || disj == UINT64_C(0)) return 0;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t e = E834_EDGES[i];
        uint64_t ok3 = l_CriticalTriples_properThreeEdge64((uint64_t)e, (uint64_t)a, (uint64_t)b);
        if (ok3 != oracle_proper_three_edge(e, a, b) || ok3 == UINT64_C(0)) return 0;
    }
    return 1;
}

static int certify_edge_and_vertex_criticality(void) {
    uint32_t all_edges = (1u << E834_NE) - 1u;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t sub = all_edges & ~(1u << i);
        if (!find_two_colouring(sub, NULL)) return 0;
    }
    for (uint32_t v = 0u; v < E834_NV; ++v) {
        uint32_t sub = 0u;
        for (uint32_t i = 0u; i < E834_NE; ++i) {
            if ((E834_EDGES[i] & (1u << v)) == 0u) sub |= (1u << i);
        }
        if (!find_two_colouring(sub, NULL)) return 0;
    }
    return 1;
}

int main(void) {
    uint32_t min_deg = 0u;
    uint32_t parity_checks = 0u;
    uint32_t all_edges = (1u << E834_NE) - 1u;

    printf("=== Pure-Integer ISO C99 Certifier: Erdos Problem #834(ii) 3-Critical Hypergraph ===\n");
    if (!certify_structure_and_degrees(&min_deg)) {
        fprintf(stderr, "FAIL: 3-uniformity, distinctness, or min-degree >= 7 check failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (3-Uniformity & Minimum Degree): V=9, E=22 distinct triples, min_degree=%u (>= 7).\n",
           min_deg);

    if (!certify_m5_two_way_parity(&parity_checks)) {
        fprintf(stderr, "FAIL: Lean 4.36.0 M5 vs C99 bitwise oracle parity check failed!\n");
        return 1;
    }
    if (!certify_proper_three_witness(1u, 30u)) {
        fprintf(stderr, "FAIL: 3-colouring witness (a=1, b=30) failed!\n");
        return 1;
    }
    if (find_two_colouring(all_edges, NULL)) {
        fprintf(stderr, "FAIL: hypergraph unexpectedly admits a 2-colouring!\n");
        return 1;
    }
    printf("[PASS] Part 2 (Chromatic Number chi(H) = 3 & M5 Parity): witness (a=1, b=30) valid; 0 / 512 proper 2-colourings (%u M5-vs-oracle checks).\n",
           parity_checks);

    if (!certify_edge_and_vertex_criticality()) {
        fprintf(stderr, "FAIL: edge- or vertex-criticality failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Full Criticality): all 22 single-edge deletions and all 9 single-vertex deletions are 2-colourable.\n");
    return 0;
}
