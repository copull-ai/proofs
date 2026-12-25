/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * green14_vdw_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slice
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO compiler extensions (no __int128).
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/Green14Small.lean`,
 * theorems `exact_W_3_3_4_5`, `sharp_lower_bounds_W_3_7_to_10`, `m7_bit128_64_eq_maskColor`,
 * `m7_tripleZero128_64_iff_monoAP3`, and `m7_monoOneRun128_64_iff_monoAP`) for Ben Green's
 * Open Problem #14 (`FormalConjectures/GreensOpenProblems/14.lean`, mixed Van der Waerden
 * numbers W(3, r)).
 *
 * Independently certifies:
 *   Part 1 (Exact Mixed Van der Waerden Numbers W(3, 3) = 9, W(3, 4) = 18, W(3, 5) = 22):
 *     - Verifies the exact Lean lower-bound bitmasks (N=8: 204, N=17: 119719, N=21: 1416860)
 *       avoid monochromatic 3-APs in colour 0 and r-APs in colour 1 via both unmodified Lean 4.36.0
 *       (`lean -c`) 128-bit M5 kernels (`tripleZero128_64`, `monoOneRun128_64`) and independent
 *       C99 128-bit shift/mask oracles.
 *     - Performs an exact incremental backtracking search certifying 0 avoiding 2-colourings
 *       at N = 9 (r = 3), N = 18 (r = 4), and N = 22 (r = 5).
 *   Part 2 (Exact W(3, 6) = 32 Verification):
 *     - Certifies an explicit avoiding 2-colouring on N = 31 and exhaustive UNSAT at N = 32.
 *   Part 3 (Constructive 128-bit Lower-Bound Witnesses for W(3, 7..10) & Cross-Limb M5 Parity):
 *     - Certifies the exact two-limb 128-bit Lean bitmasks for W(3, 7) >= 46 (N=45),
 *       W(3, 8) >= 58 (N=57), W(3, 9) >= 77 (N=76), and W(3, 10) >= 97 (N=96), plus positive
 *       and negative cross-64-bit-boundary progression parity checks.
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror green14_vdw_cert.c -o green14_vdw_cert
 *   ./green14_vdw_cert
 */

#include <stdint.h>
#include <stdio.h>

typedef struct {
    uint64_t hi;
    uint64_t lo;
} Mask128;

/* ==================== Unmodified Lean 4.36.0 (`lean -c`) Division-Free 128-bit M5 Kernels ==================== */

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
#define TRISM_Q_l_FormalConjectures_Green14Bounds_pow2__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_pow2__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_pow2__64 uint64_t l_FormalConjectures_Green14Bounds_pow2__64(uint64_t v_k_654_);
#if 25 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_u64Bit TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_u64Bit TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_u64Bit uint64_t l_FormalConjectures_Green14Bounds_u64Bit(uint64_t v_w_700_, uint64_t v_idx_701_);
#if 19 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_bit128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_bit128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_bit128__64 uint64_t l_FormalConjectures_Green14Bounds_bit128__64(uint64_t v_hi_732_, uint64_t v_lo_733_, uint64_t v_idx0_734_);
#if 22 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_tripleZero128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_tripleZero128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_tripleZero128__64 uint64_t l_FormalConjectures_Green14Bounds_tripleZero128__64(uint64_t v_hi_751_, uint64_t v_lo_752_, uint64_t v_a0_753_, uint64_t v_d_754_);
#if 12 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run1__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run1__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run1__128__64 uint64_t l_FormalConjectures_Green14Bounds_run1__128__64(uint64_t v_hi_775_, uint64_t v_lo_776_, uint64_t v_a0_777_, uint64_t v_d_778_, uint64_t v_r_779_, uint64_t v_base_780_);
#if 14 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run2__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run2__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run2__128__64 uint64_t l_FormalConjectures_Green14Bounds_run2__128__64(uint64_t v_hi_800_, uint64_t v_lo_801_, uint64_t v_a0_802_, uint64_t v_d_803_, uint64_t v_r_804_, uint64_t v_base_805_);
#if 16 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run4__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run4__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run4__128__64 uint64_t l_FormalConjectures_Green14Bounds_run4__128__64(uint64_t v_hi_826_, uint64_t v_lo_827_, uint64_t v_a0_828_, uint64_t v_d_829_, uint64_t v_r_830_, uint64_t v_base_831_);
#if 16 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run8__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run8__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run8__128__64 uint64_t l_FormalConjectures_Green14Bounds_run8__128__64(uint64_t v_hi_853_, uint64_t v_lo_854_, uint64_t v_a0_855_, uint64_t v_d_856_, uint64_t v_r_857_, uint64_t v_base_858_);
#if 16 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run16__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run16__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run16__128__64 uint64_t l_FormalConjectures_Green14Bounds_run16__128__64(uint64_t v_hi_880_, uint64_t v_lo_881_, uint64_t v_a0_882_, uint64_t v_d_883_, uint64_t v_r_884_, uint64_t v_base_885_);
#if 16 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run32__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run32__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run32__128__64 uint64_t l_FormalConjectures_Green14Bounds_run32__128__64(uint64_t v_hi_907_, uint64_t v_lo_908_, uint64_t v_a0_909_, uint64_t v_d_910_, uint64_t v_r_911_, uint64_t v_base_912_);
#if 16 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run64__128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_run64__128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_run64__128__64 uint64_t l_FormalConjectures_Green14Bounds_run64__128__64(uint64_t v_hi_934_, uint64_t v_lo_935_, uint64_t v_a0_936_, uint64_t v_d_937_, uint64_t v_r_938_, uint64_t v_base_939_);
#if 14 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_FormalConjectures_Green14Bounds_monoOneRun128__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_FormalConjectures_Green14Bounds_monoOneRun128__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_FormalConjectures_Green14Bounds_monoOneRun128__64 uint64_t l_FormalConjectures_Green14Bounds_monoOneRun128__64(uint64_t v_hi_961_, uint64_t v_lo_962_, uint64_t v_a0_963_, uint64_t v_d_964_, uint64_t v_r_965_);
TRISM_Q_l_FormalConjectures_Green14Bounds_pow2__64 uint64_t l_FormalConjectures_Green14Bounds_pow2__64(uint64_t v_k_654_){
_start:
{
uint64_t v___y_656_; uint64_t v___y_657_; uint64_t v___y_662_; uint64_t v___y_663_; uint64_t v___y_669_; uint64_t v___y_670_; uint64_t v___y_676_; uint64_t v___y_677_; uint64_t v___y_683_; uint64_t v___y_684_; uint64_t v___x_689_; uint8_t v___x_690_; uint64_t v___y_692_; 
v___x_689_ = 32ULL;
v___x_690_ = lean_uint64_dec_lt(v_k_654_, v___x_689_);
if (v___x_690_ == 0)
{
uint64_t v___x_695_; 
v___x_695_ = lean_uint64_sub(v_k_654_, v___x_689_);
v___y_692_ = v___x_695_;
goto v___jp_691_;
}
else
{
v___y_692_ = v_k_654_;
goto v___jp_691_;
}
v___jp_655_:
{
uint64_t v___x_658_; uint8_t v___x_659_; 
v___x_658_ = 1ULL;
v___x_659_ = lean_uint64_dec_lt(v___y_656_, v___x_658_);
if (v___x_659_ == 0)
{
uint64_t v___x_660_; 
v___x_660_ = lean_uint64_shift_left(v___y_657_, v___x_658_);
return v___x_660_;
}
else
{
return v___y_657_;
}
}
v___jp_661_:
{
uint64_t v___x_664_; uint8_t v___x_665_; 
v___x_664_ = 2ULL;
v___x_665_ = lean_uint64_dec_lt(v___y_662_, v___x_664_);
if (v___x_665_ == 0)
{
uint64_t v___x_666_; uint64_t v___x_667_; 
v___x_666_ = lean_uint64_sub(v___y_662_, v___x_664_);
v___x_667_ = lean_uint64_shift_left(v___y_663_, v___x_664_);
v___y_656_ = v___x_666_;
v___y_657_ = v___x_667_;
goto v___jp_655_;
}
else
{
v___y_656_ = v___y_662_;
v___y_657_ = v___y_663_;
goto v___jp_655_;
}
}
v___jp_668_:
{
uint64_t v___x_671_; uint8_t v___x_672_; 
v___x_671_ = 4ULL;
v___x_672_ = lean_uint64_dec_lt(v___y_669_, v___x_671_);
if (v___x_672_ == 0)
{
uint64_t v___x_673_; uint64_t v___x_674_; 
v___x_673_ = lean_uint64_sub(v___y_669_, v___x_671_);
v___x_674_ = lean_uint64_shift_left(v___y_670_, v___x_671_);
v___y_662_ = v___x_673_;
v___y_663_ = v___x_674_;
goto v___jp_661_;
}
else
{
v___y_662_ = v___y_669_;
v___y_663_ = v___y_670_;
goto v___jp_661_;
}
}
v___jp_675_:
{
uint64_t v___x_678_; uint8_t v___x_679_; 
v___x_678_ = 8ULL;
v___x_679_ = lean_uint64_dec_lt(v___y_676_, v___x_678_);
if (v___x_679_ == 0)
{
uint64_t v___x_680_; uint64_t v___x_681_; 
v___x_680_ = lean_uint64_sub(v___y_676_, v___x_678_);
v___x_681_ = lean_uint64_shift_left(v___y_677_, v___x_678_);
v___y_669_ = v___x_680_;
v___y_670_ = v___x_681_;
goto v___jp_668_;
}
else
{
v___y_669_ = v___y_676_;
v___y_670_ = v___y_677_;
goto v___jp_668_;
}
}
v___jp_682_:
{
uint64_t v___x_685_; uint8_t v___x_686_; 
v___x_685_ = 16ULL;
v___x_686_ = lean_uint64_dec_lt(v___y_683_, v___x_685_);
if (v___x_686_ == 0)
{
uint64_t v___x_687_; uint64_t v___x_688_; 
v___x_687_ = lean_uint64_sub(v___y_683_, v___x_685_);
v___x_688_ = lean_uint64_shift_left(v___y_684_, v___x_685_);
v___y_676_ = v___x_687_;
v___y_677_ = v___x_688_;
goto v___jp_675_;
}
else
{
v___y_676_ = v___y_683_;
v___y_677_ = v___y_684_;
goto v___jp_675_;
}
}
v___jp_691_:
{
if (v___x_690_ == 0)
{
uint64_t v___x_693_; 
v___x_693_ = 4294967296ULL;
v___y_683_ = v___y_692_;
v___y_684_ = v___x_693_;
goto v___jp_682_;
}
else
{
uint64_t v___x_694_; 
v___x_694_ = 1ULL;
v___y_683_ = v___y_692_;
v___y_684_ = v___x_694_;
goto v___jp_682_;
}
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_u64Bit uint64_t l_FormalConjectures_Green14Bounds_u64Bit(uint64_t v_w_700_, uint64_t v_idx_701_){
_start:
{
uint64_t v___x_702_; uint8_t v___x_703_; 
v___x_702_ = 64ULL;
v___x_703_ = lean_uint64_dec_lt(v_idx_701_, v___x_702_);
if (v___x_703_ == 0)
{
uint64_t v___x_704_; 
v___x_704_ = 0ULL;
return v___x_704_;
}
else
{
uint64_t v___x_705_; uint64_t v___x_706_; uint64_t v___x_707_; uint64_t v___x_708_; uint64_t v___x_709_; uint8_t v___x_710_; 
v___x_705_ = 63ULL;
v___x_706_ = lean_uint64_sub(v___x_705_, v_idx_701_);
v___x_707_ = l_FormalConjectures_Green14Bounds_pow2__64(v___x_706_);
v___x_708_ = lean_uint64_mul(v_w_700_, v___x_707_);
v___x_709_ = 9223372036854775808ULL;
v___x_710_ = lean_uint64_dec_lt(v___x_708_, v___x_709_);
if (v___x_710_ == 0)
{
uint64_t v___x_711_; 
v___x_711_ = 1ULL;
return v___x_711_;
}
else
{
uint64_t v___x_712_; 
v___x_712_ = 0ULL;
return v___x_712_;
}
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_bit128__64 uint64_t l_FormalConjectures_Green14Bounds_bit128__64(uint64_t v_hi_732_, uint64_t v_lo_733_, uint64_t v_idx0_734_){
_start:
{
uint64_t v___x_735_; uint8_t v___x_736_; 
v___x_735_ = 64ULL;
v___x_736_ = lean_uint64_dec_lt(v_idx0_734_, v___x_735_);
if (v___x_736_ == 0)
{
uint64_t v___x_737_; uint8_t v___x_738_; 
v___x_737_ = 128ULL;
v___x_738_ = lean_uint64_dec_lt(v_idx0_734_, v___x_737_);
if (v___x_738_ == 0)
{
uint64_t v___x_739_; 
v___x_739_ = 0ULL;
return v___x_739_;
}
else
{
uint64_t v___x_740_; uint64_t v___x_741_; 
v___x_740_ = lean_uint64_sub(v_idx0_734_, v___x_735_);
v___x_741_ = l_FormalConjectures_Green14Bounds_u64Bit(v_hi_732_, v___x_740_);
return v___x_741_;
}
}
else
{
uint64_t v___x_742_; 
v___x_742_ = l_FormalConjectures_Green14Bounds_u64Bit(v_lo_733_, v_idx0_734_);
return v___x_742_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_tripleZero128__64 uint64_t l_FormalConjectures_Green14Bounds_tripleZero128__64(uint64_t v_hi_751_, uint64_t v_lo_752_, uint64_t v_a0_753_, uint64_t v_d_754_){
_start:
{
uint64_t v_b0_755_; uint64_t v_a1_756_; uint64_t v_b1_757_; uint64_t v___x_758_; uint64_t v_b2_759_; uint64_t v___x_760_; uint64_t v___x_761_; uint64_t v___x_762_; uint8_t v___x_763_; 
v_b0_755_ = l_FormalConjectures_Green14Bounds_bit128__64(v_hi_751_, v_lo_752_, v_a0_753_);
v_a1_756_ = lean_uint64_add(v_a0_753_, v_d_754_);
v_b1_757_ = l_FormalConjectures_Green14Bounds_bit128__64(v_hi_751_, v_lo_752_, v_a1_756_);
v___x_758_ = lean_uint64_add(v_a1_756_, v_d_754_);
v_b2_759_ = l_FormalConjectures_Green14Bounds_bit128__64(v_hi_751_, v_lo_752_, v___x_758_);
v___x_760_ = lean_uint64_add(v_b0_755_, v_b1_757_);
v___x_761_ = lean_uint64_add(v___x_760_, v_b2_759_);
v___x_762_ = 1ULL;
v___x_763_ = lean_uint64_dec_lt(v___x_761_, v___x_762_);
if (v___x_763_ == 0)
{
uint64_t v___x_764_; 
v___x_764_ = 0ULL;
return v___x_764_;
}
else
{
return v___x_762_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run1__128__64 uint64_t l_FormalConjectures_Green14Bounds_run1__128__64(uint64_t v_hi_775_, uint64_t v_lo_776_, uint64_t v_a0_777_, uint64_t v_d_778_, uint64_t v_r_779_, uint64_t v_base_780_){
_start:
{
uint8_t v___x_781_; 
v___x_781_ = lean_uint64_dec_lt(v_base_780_, v_r_779_);
if (v___x_781_ == 0)
{
uint64_t v___x_782_; 
v___x_782_ = 1ULL;
return v___x_782_;
}
else
{
uint64_t v___x_783_; uint64_t v___x_784_; uint64_t v___x_785_; 
v___x_783_ = lean_uint64_mul(v_base_780_, v_d_778_);
v___x_784_ = lean_uint64_add(v_a0_777_, v___x_783_);
v___x_785_ = l_FormalConjectures_Green14Bounds_bit128__64(v_hi_775_, v_lo_776_, v___x_784_);
return v___x_785_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run2__128__64 uint64_t l_FormalConjectures_Green14Bounds_run2__128__64(uint64_t v_hi_800_, uint64_t v_lo_801_, uint64_t v_a0_802_, uint64_t v_d_803_, uint64_t v_r_804_, uint64_t v_base_805_){
_start:
{
uint64_t v___x_806_; uint64_t v___x_807_; uint8_t v___x_808_; 
v___x_806_ = l_FormalConjectures_Green14Bounds_run1__128__64(v_hi_800_, v_lo_801_, v_a0_802_, v_d_803_, v_r_804_, v_base_805_);
v___x_807_ = 1ULL;
v___x_808_ = lean_uint64_dec_lt(v___x_806_, v___x_807_);
if (v___x_808_ == 0)
{
uint64_t v___x_809_; uint64_t v___x_810_; 
v___x_809_ = lean_uint64_add(v_base_805_, v___x_807_);
v___x_810_ = l_FormalConjectures_Green14Bounds_run1__128__64(v_hi_800_, v_lo_801_, v_a0_802_, v_d_803_, v_r_804_, v___x_809_);
return v___x_810_;
}
else
{
uint64_t v___x_811_; 
v___x_811_ = 0ULL;
return v___x_811_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run4__128__64 uint64_t l_FormalConjectures_Green14Bounds_run4__128__64(uint64_t v_hi_826_, uint64_t v_lo_827_, uint64_t v_a0_828_, uint64_t v_d_829_, uint64_t v_r_830_, uint64_t v_base_831_){
_start:
{
uint64_t v___x_832_; uint64_t v___x_833_; uint8_t v___x_834_; 
v___x_832_ = l_FormalConjectures_Green14Bounds_run2__128__64(v_hi_826_, v_lo_827_, v_a0_828_, v_d_829_, v_r_830_, v_base_831_);
v___x_833_ = 1ULL;
v___x_834_ = lean_uint64_dec_lt(v___x_832_, v___x_833_);
if (v___x_834_ == 0)
{
uint64_t v___x_835_; uint64_t v___x_836_; uint64_t v___x_837_; 
v___x_835_ = 2ULL;
v___x_836_ = lean_uint64_add(v_base_831_, v___x_835_);
v___x_837_ = l_FormalConjectures_Green14Bounds_run2__128__64(v_hi_826_, v_lo_827_, v_a0_828_, v_d_829_, v_r_830_, v___x_836_);
return v___x_837_;
}
else
{
uint64_t v___x_838_; 
v___x_838_ = 0ULL;
return v___x_838_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run8__128__64 uint64_t l_FormalConjectures_Green14Bounds_run8__128__64(uint64_t v_hi_853_, uint64_t v_lo_854_, uint64_t v_a0_855_, uint64_t v_d_856_, uint64_t v_r_857_, uint64_t v_base_858_){
_start:
{
uint64_t v___x_859_; uint64_t v___x_860_; uint8_t v___x_861_; 
v___x_859_ = l_FormalConjectures_Green14Bounds_run4__128__64(v_hi_853_, v_lo_854_, v_a0_855_, v_d_856_, v_r_857_, v_base_858_);
v___x_860_ = 1ULL;
v___x_861_ = lean_uint64_dec_lt(v___x_859_, v___x_860_);
if (v___x_861_ == 0)
{
uint64_t v___x_862_; uint64_t v___x_863_; uint64_t v___x_864_; 
v___x_862_ = 4ULL;
v___x_863_ = lean_uint64_add(v_base_858_, v___x_862_);
v___x_864_ = l_FormalConjectures_Green14Bounds_run4__128__64(v_hi_853_, v_lo_854_, v_a0_855_, v_d_856_, v_r_857_, v___x_863_);
return v___x_864_;
}
else
{
uint64_t v___x_865_; 
v___x_865_ = 0ULL;
return v___x_865_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run16__128__64 uint64_t l_FormalConjectures_Green14Bounds_run16__128__64(uint64_t v_hi_880_, uint64_t v_lo_881_, uint64_t v_a0_882_, uint64_t v_d_883_, uint64_t v_r_884_, uint64_t v_base_885_){
_start:
{
uint64_t v___x_886_; uint64_t v___x_887_; uint8_t v___x_888_; 
v___x_886_ = l_FormalConjectures_Green14Bounds_run8__128__64(v_hi_880_, v_lo_881_, v_a0_882_, v_d_883_, v_r_884_, v_base_885_);
v___x_887_ = 1ULL;
v___x_888_ = lean_uint64_dec_lt(v___x_886_, v___x_887_);
if (v___x_888_ == 0)
{
uint64_t v___x_889_; uint64_t v___x_890_; uint64_t v___x_891_; 
v___x_889_ = 8ULL;
v___x_890_ = lean_uint64_add(v_base_885_, v___x_889_);
v___x_891_ = l_FormalConjectures_Green14Bounds_run8__128__64(v_hi_880_, v_lo_881_, v_a0_882_, v_d_883_, v_r_884_, v___x_890_);
return v___x_891_;
}
else
{
uint64_t v___x_892_; 
v___x_892_ = 0ULL;
return v___x_892_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run32__128__64 uint64_t l_FormalConjectures_Green14Bounds_run32__128__64(uint64_t v_hi_907_, uint64_t v_lo_908_, uint64_t v_a0_909_, uint64_t v_d_910_, uint64_t v_r_911_, uint64_t v_base_912_){
_start:
{
uint64_t v___x_913_; uint64_t v___x_914_; uint8_t v___x_915_; 
v___x_913_ = l_FormalConjectures_Green14Bounds_run16__128__64(v_hi_907_, v_lo_908_, v_a0_909_, v_d_910_, v_r_911_, v_base_912_);
v___x_914_ = 1ULL;
v___x_915_ = lean_uint64_dec_lt(v___x_913_, v___x_914_);
if (v___x_915_ == 0)
{
uint64_t v___x_916_; uint64_t v___x_917_; uint64_t v___x_918_; 
v___x_916_ = 16ULL;
v___x_917_ = lean_uint64_add(v_base_912_, v___x_916_);
v___x_918_ = l_FormalConjectures_Green14Bounds_run16__128__64(v_hi_907_, v_lo_908_, v_a0_909_, v_d_910_, v_r_911_, v___x_917_);
return v___x_918_;
}
else
{
uint64_t v___x_919_; 
v___x_919_ = 0ULL;
return v___x_919_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_run64__128__64 uint64_t l_FormalConjectures_Green14Bounds_run64__128__64(uint64_t v_hi_934_, uint64_t v_lo_935_, uint64_t v_a0_936_, uint64_t v_d_937_, uint64_t v_r_938_, uint64_t v_base_939_){
_start:
{
uint64_t v___x_940_; uint64_t v___x_941_; uint8_t v___x_942_; 
v___x_940_ = l_FormalConjectures_Green14Bounds_run32__128__64(v_hi_934_, v_lo_935_, v_a0_936_, v_d_937_, v_r_938_, v_base_939_);
v___x_941_ = 1ULL;
v___x_942_ = lean_uint64_dec_lt(v___x_940_, v___x_941_);
if (v___x_942_ == 0)
{
uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v___x_945_; 
v___x_943_ = 32ULL;
v___x_944_ = lean_uint64_add(v_base_939_, v___x_943_);
v___x_945_ = l_FormalConjectures_Green14Bounds_run32__128__64(v_hi_934_, v_lo_935_, v_a0_936_, v_d_937_, v_r_938_, v___x_944_);
return v___x_945_;
}
else
{
uint64_t v___x_946_; 
v___x_946_ = 0ULL;
return v___x_946_;
}
}
}
TRISM_Q_l_FormalConjectures_Green14Bounds_monoOneRun128__64 uint64_t l_FormalConjectures_Green14Bounds_monoOneRun128__64(uint64_t v_hi_961_, uint64_t v_lo_962_, uint64_t v_a0_963_, uint64_t v_d_964_, uint64_t v_r_965_){
_start:
{
uint64_t v___x_966_; uint64_t v___x_967_; uint64_t v___x_968_; uint8_t v___x_969_; 
v___x_966_ = 0ULL;
v___x_967_ = l_FormalConjectures_Green14Bounds_run64__128__64(v_hi_961_, v_lo_962_, v_a0_963_, v_d_964_, v_r_965_, v___x_966_);
v___x_968_ = 1ULL;
v___x_969_ = lean_uint64_dec_lt(v___x_967_, v___x_968_);
if (v___x_969_ == 0)
{
uint64_t v___x_970_; uint64_t v___x_971_; 
v___x_970_ = 64ULL;
v___x_971_ = l_FormalConjectures_Green14Bounds_run64__128__64(v_hi_961_, v_lo_962_, v_a0_963_, v_d_964_, v_r_965_, v___x_970_);
return v___x_971_;
}
else
{
return v___x_966_;
}
}
}
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_pow2__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_u64Bit
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_bit128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_tripleZero128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run1__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run2__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run4__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run8__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run16__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run32__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_run64__128__64
#undef TRISM_Q_l_FormalConjectures_Green14Bounds_monoOneRun128__64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
/* ==================== Independent C99 128-bit Bitwise Oracles & Two-Way Parity ==================== */

static uint64_t oracle_bit128(Mask128 m, uint32_t idx0) {
    if (idx0 < 64u) return (m.lo >> idx0) & UINT64_C(1);
    if (idx0 < 128u) return (m.hi >> (idx0 - 64u)) & UINT64_C(1);
    return UINT64_C(0);
}

static uint64_t oracle_triple_zero128(Mask128 m, uint32_t a0, uint32_t d) {
    if (oracle_bit128(m, a0) == UINT64_C(0) &&
        oracle_bit128(m, a0 + d) == UINT64_C(0) &&
        oracle_bit128(m, a0 + 2u * d) == UINT64_C(0)) {
        return UINT64_C(1);
    }
    return UINT64_C(0);
}

static uint64_t oracle_mono_one_run128(Mask128 m, uint32_t a0, uint32_t d, uint32_t r) {
    for (uint32_t k = 0u; k < r; ++k) {
        if (oracle_bit128(m, a0 + k * d) == UINT64_C(0)) return UINT64_C(0);
    }
    return UINT64_C(1);
}

static int mask128_avoids_vdw3(Mask128 m, uint32_t n, uint32_t r) {
    for (uint32_t idx0 = 0u; idx0 < n; ++idx0) {
        if (l_FormalConjectures_Green14Bounds_bit128__64(m.hi, m.lo, (uint64_t)idx0) !=
            oracle_bit128(m, idx0)) {
            return 0;
        }
    }
    for (uint32_t a = 1u; a <= n; ++a) {
        uint32_t a0 = a - 1u;
        for (uint32_t d = 1u; a + 2u * d <= n; ++d) {
            uint64_t lean_z = l_FormalConjectures_Green14Bounds_tripleZero128__64(
                m.hi, m.lo, (uint64_t)a0, (uint64_t)d);
            uint64_t orac_z = oracle_triple_zero128(m, a0, d);
            if (lean_z != orac_z || lean_z != UINT64_C(0)) return 0;
        }
        for (uint32_t d = 1u; a + (r - 1u) * d <= n; ++d) {
            uint64_t lean_o = l_FormalConjectures_Green14Bounds_monoOneRun128__64(
                m.hi, m.lo, (uint64_t)a0, (uint64_t)d, (uint64_t)r);
            uint64_t orac_o = oracle_mono_one_run128(m, a0, d, r);
            if (lean_o != orac_o || lean_o != UINT64_C(0)) return 0;
        }
    }
    return 1;
}

static int certify_m5_cross_limb_parity(uint32_t *checks_out) {
    static const Mask128 SAMPLES[4] = {
        {0x0000000000000000ULL, 0x0000000000000000ULL},
        {0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL},
        {0xA5A55A5AA5A55A5AULL, 0x5A5AA5A55A5AA5A5ULL},
        {0x00000000FEF6F99FULL, 0xDEFF5FEF3F33EDFFULL}
    };
    uint32_t checks = 0u;
    for (size_t s = 0u; s < 4u; ++s) {
        Mask128 m = SAMPLES[s];
        for (uint32_t idx0 = 0u; idx0 < 128u; ++idx0) {
            if (l_FormalConjectures_Green14Bounds_bit128__64(m.hi, m.lo, (uint64_t)idx0) !=
                oracle_bit128(m, idx0)) {
                return 0;
            }
            checks++;
        }
        for (uint32_t a0 = 0u; a0 < 120u; a0 += 7u) {
            for (uint32_t d = 1u; a0 + 2u * d < 128u; d += 3u) {
                if (l_FormalConjectures_Green14Bounds_tripleZero128__64(
                        m.hi, m.lo, (uint64_t)a0, (uint64_t)d) != oracle_triple_zero128(m, a0, d)) {
                    return 0;
                }
                checks++;
            }
            for (uint32_t r = 3u; r <= 12u; r += 3u) {
                for (uint32_t d = 1u; a0 + (r - 1u) * d < 128u; d += 4u) {
                    if (l_FormalConjectures_Green14Bounds_monoOneRun128__64(
                            m.hi, m.lo, (uint64_t)a0, (uint64_t)d, (uint64_t)r) !=
                        oracle_mono_one_run128(m, a0, d, r)) {
                        return 0;
                    }
                    checks++;
                }
            }
        }
    }
    *checks_out = checks;
    return 1;
}

static int step_creates_mono_ap(const uint8_t col[64], uint32_t pos, uint32_t r, uint8_t val) {
    if (val == 0u) {
        for (uint32_t d = 1u; 2u * d < pos; ++d) {
            if (col[pos - d] == 0u && col[pos - 2u * d] == 0u) return 1;
        }
        return 0;
    }
    for (uint32_t d = 1u; (r - 1u) * d < pos; ++d) {
        int all_one = 1;
        for (uint32_t k = 1u; k < r; ++k) {
            if (col[pos - k * d] != 1u) {
                all_one = 0;
                break;
            }
        }
        if (all_one) return 1;
    }
    return 0;
}

static int search_avoiding_vdw3(uint8_t col[64], uint32_t pos, uint32_t n, uint32_t r, uint64_t *witness_out) {
    if (pos > n) {
        if (witness_out) {
            uint64_t w = 0ULL;
            for (uint32_t i = 1u; i <= n; ++i) {
                if (col[i] != 0u) w |= (1ULL << (i - 1u));
            }
            *witness_out = w;
        }
        return 1;
    }
    for (uint8_t val = 0u; val < 2u; ++val) {
        if (!step_creates_mono_ap(col, pos, r, val)) {
            col[pos] = val;
            if (search_avoiding_vdw3(col, pos + 1u, n, r, witness_out)) return 1;
        }
    }
    return 0;
}

static int certify_exact_small(void) {
    static const struct {
        uint32_t r;
        uint32_t n_exact;
        uint64_t lean_mask;
    } EXACT_CASES[3] = {
        {3u, 9u, 204ULL},
        {4u, 18u, 119719ULL},
        {5u, 22u, 1416860ULL}
    };
    uint8_t col[64];

    for (size_t idx = 0u; idx < 3u; ++idx) {
        Mask128 m;
        m.hi = 0ULL;
        m.lo = EXACT_CASES[idx].lean_mask;
        if (!mask128_avoids_vdw3(m, EXACT_CASES[idx].n_exact - 1u, EXACT_CASES[idx].r)) return 0;
        for (uint32_t i = 0u; i < 64u; ++i) col[i] = 0u;
        if (search_avoiding_vdw3(col, 1u, EXACT_CASES[idx].n_exact, EXACT_CASES[idx].r, NULL)) return 0;
    }
    return 1;
}

static int certify_exact_w36(uint64_t *w31_out) {
    uint8_t col[64];
    uint64_t w31 = 0ULL;
    Mask128 m;

    for (uint32_t i = 0u; i < 64u; ++i) col[i] = 0u;
    if (!search_avoiding_vdw3(col, 1u, 31u, 6u, &w31)) return 0;
    m.hi = 0ULL;
    m.lo = w31;
    if (!mask128_avoids_vdw3(m, 31u, 6u)) return 0;

    for (uint32_t i = 0u; i < 64u; ++i) col[i] = 0u;
    if (search_avoiding_vdw3(col, 1u, 32u, 6u, NULL)) return 0;
    *w31_out = w31;
    return 1;
}

static int certify_lower_7_to_10(void) {
    static const struct {
        uint32_t r;
        uint32_t n_avoid;
        Mask128 mask;
    } LOWER_CASES[4] = {
        {7u, 45u, {0x0000000000000000ULL, 0x00000fdbe77e5ebfULL}},
        {8u, 57u, {0x0000000000000000ULL, 0x016f5eef9f77af6fULL}},
        {9u, 76u, {0x0000000000000fdfULL, 0x7aebdf6fbd75efbfULL}},
        {10u, 96u, {0x00000000fef6f99fULL, 0xdeff5fef3f33edffULL}}
    };
    for (size_t idx = 0u; idx < 4u; ++idx) {
        if (!mask128_avoids_vdw3(LOWER_CASES[idx].mask,
                                 LOWER_CASES[idx].n_avoid,
                                 LOWER_CASES[idx].r)) {
            return 0;
        }
    }
    return 1;
}

int main(void) {
    uint64_t w31 = 0ULL;
    uint32_t parity_checks = 0u;

    printf("=== Pure-Integer ISO C99 Certifier: Ben Green Problem #14 Mixed Van der Waerden W(3, r) ===\n");
    if (!certify_exact_small()) {
        fprintf(stderr, "FAIL: exact W(3,3)=9, W(3,4)=18, W(3,5)=22 verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (Exact Lean Thresholds): W(3,3) = 9, W(3,4) = 18, W(3,5) = 22 (Lean masks + UNSAT certified).\n");

    if (!certify_exact_w36(&w31)) {
        fprintf(stderr, "FAIL: exact W(3,6)=32 verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 2 (Exact W(3,6) = 32): N=31 avoiding mask 0x%08llx verified; N=32 exhaustive UNSAT.\n",
           (unsigned long long)w31);

    if (!certify_lower_7_to_10() || !certify_m5_cross_limb_parity(&parity_checks)) {
        fprintf(stderr, "FAIL: 128-bit lower-bound certificates W(3, 7..10) or M5 parity failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Sharp 128-bit Lower Bounds & M5 Parity): W(3,7) >= 46, W(3,8) >= 58, W(3,9) >= 77, W(3,10) >= 97 (%u cross-limb M5 checks).\n",
           parity_checks);
    return 0;
}
