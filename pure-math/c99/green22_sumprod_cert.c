/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * green22_sumprod_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slices
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries.
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Companion to the zero-axiom Lean 4.36.0 proofs (`pure-math/proof/Green22Two.lean`,
 * `pure-math/proof/Green22Three.lean`, and `pure-math/proof/Green22Formal.lean`) for
 * Ben Green's Open Problem #22 (`FormalConjectures/GreensOpenProblems/22.lean`):
 * monochromatic {x + y, x * y} thresholds N_0(r) over integers x, y >= 3.
 *
 * Independently certifies with two-way Lean 4.36.0 (`lean -c`) vs C99 bitwise oracle parity:
 *   Part 1 (One Colour: N_0(1) = 9):
 *     - No admissible pair x, y >= 3 has x * y <= 8; witness (3, 3) forces N = 9.
 *   Part 2 (Two Colours: N_0(2) = 54):
 *     - Exact 64-bit Lean bitmask `0x1f359b5b200380ULL` 2-colours {1..53} with 0 monochromatic
 *       (x + y, x * y) pairs via `l_Crystal_Green22_avoidsPair53__64` and C99 shift oracle.
 *     - At N = 54, all 2^9 = 512 2-colourings of the 9-vertex odd cycle
 *       21-10-24-11-30-13-36-15-54-21 are certified forced (`forced54Cycle9_64 == 1`) by both
 *       the unmodified Lean M5 kernel `l_Crystal_Green22_forced54Cycle9__64` and C99 cycle check.
 *   Part 3 (Three Colours: N_0(3) >= 774):
 *     - Verifies two-way bit-exact equality between the unmodified Lean 9-limb base-4 M5 decoder
 *       `l_Crystal_Green22_ThreeColours_colour773__64` and the C99 9-limb table across i = 0..800
 *       (539 of colour 0, 177 of colour 1, 57 of colour 2 on {1..773}), and verifies 0 monochromatic
 *       pairs across all 2,945 pairs via `l_Crystal_Green22_ThreeColours_avoidsPair773__64`.
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror green22_sumprod_cert.c -o green22_sumprod_cert
 *   ./green22_sumprod_cert
 */

#include <stdint.h>
#include <stdio.h>

static int certify_n0_one(void) {
    for (uint32_t x = 3u; x <= 8u; ++x) {
        for (uint32_t y = 3u; y <= 8u; ++y) {
            if (x * y <= 8u) return 0;
        }
    }
    return (3u + 3u <= 9u && 3u * 3u <= 9u) ? 1 : 0;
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
#define TRISM_Q_l_Crystal_Green22_pow2__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_pow2__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_pow2__64 uint64_t l_Crystal_Green22_pow2__64(uint64_t v_k_65_);
#if 25 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_u64Bit TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_u64Bit TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_u64Bit uint64_t l_Crystal_Green22_u64Bit(uint64_t v_w_111_, uint64_t v_idx_112_);
#if 6 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_u64Ne TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_u64Ne TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_u64Ne uint8_t l_Crystal_Green22_u64Ne(uint64_t v_a_130_, uint64_t v_b_131_);
#if 16 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_avoidsPair53__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_avoidsPair53__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_avoidsPair53__64 uint64_t l_Crystal_Green22_avoidsPair53__64(uint64_t v_mask53_140_, uint64_t v_x_141_, uint64_t v_y_142_);
#if 70 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_forced54Cycle9__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_forced54Cycle9__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_forced54Cycle9__64 uint64_t l_Crystal_Green22_forced54Cycle9__64(uint64_t v_mask64_158_);
TRISM_Q_l_Crystal_Green22_pow2__64 uint64_t l_Crystal_Green22_pow2__64(uint64_t v_k_65_){
_start:
{
uint64_t v___y_67_; uint64_t v___y_68_; uint64_t v___y_73_; uint64_t v___y_74_; uint64_t v___y_80_; uint64_t v___y_81_; uint64_t v___y_87_; uint64_t v___y_88_; uint64_t v___y_94_; uint64_t v___y_95_; uint64_t v___x_100_; uint8_t v___x_101_; uint64_t v___y_103_; 
v___x_100_ = 32ULL;
v___x_101_ = lean_uint64_dec_lt(v_k_65_, v___x_100_);
if (v___x_101_ == 0)
{
uint64_t v___x_106_; 
v___x_106_ = lean_uint64_sub(v_k_65_, v___x_100_);
v___y_103_ = v___x_106_;
goto v___jp_102_;
}
else
{
v___y_103_ = v_k_65_;
goto v___jp_102_;
}
v___jp_66_:
{
uint64_t v___x_69_; uint8_t v___x_70_; 
v___x_69_ = 1ULL;
v___x_70_ = lean_uint64_dec_lt(v___y_67_, v___x_69_);
if (v___x_70_ == 0)
{
uint64_t v___x_71_; 
v___x_71_ = lean_uint64_shift_left(v___y_68_, v___x_69_);
return v___x_71_;
}
else
{
return v___y_68_;
}
}
v___jp_72_:
{
uint64_t v___x_75_; uint8_t v___x_76_; 
v___x_75_ = 2ULL;
v___x_76_ = lean_uint64_dec_lt(v___y_73_, v___x_75_);
if (v___x_76_ == 0)
{
uint64_t v___x_77_; uint64_t v___x_78_; 
v___x_77_ = lean_uint64_sub(v___y_73_, v___x_75_);
v___x_78_ = lean_uint64_shift_left(v___y_74_, v___x_75_);
v___y_67_ = v___x_77_;
v___y_68_ = v___x_78_;
goto v___jp_66_;
}
else
{
v___y_67_ = v___y_73_;
v___y_68_ = v___y_74_;
goto v___jp_66_;
}
}
v___jp_79_:
{
uint64_t v___x_82_; uint8_t v___x_83_; 
v___x_82_ = 4ULL;
v___x_83_ = lean_uint64_dec_lt(v___y_80_, v___x_82_);
if (v___x_83_ == 0)
{
uint64_t v___x_84_; uint64_t v___x_85_; 
v___x_84_ = lean_uint64_sub(v___y_80_, v___x_82_);
v___x_85_ = lean_uint64_shift_left(v___y_81_, v___x_82_);
v___y_73_ = v___x_84_;
v___y_74_ = v___x_85_;
goto v___jp_72_;
}
else
{
v___y_73_ = v___y_80_;
v___y_74_ = v___y_81_;
goto v___jp_72_;
}
}
v___jp_86_:
{
uint64_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 8ULL;
v___x_90_ = lean_uint64_dec_lt(v___y_87_, v___x_89_);
if (v___x_90_ == 0)
{
uint64_t v___x_91_; uint64_t v___x_92_; 
v___x_91_ = lean_uint64_sub(v___y_87_, v___x_89_);
v___x_92_ = lean_uint64_shift_left(v___y_88_, v___x_89_);
v___y_80_ = v___x_91_;
v___y_81_ = v___x_92_;
goto v___jp_79_;
}
else
{
v___y_80_ = v___y_87_;
v___y_81_ = v___y_88_;
goto v___jp_79_;
}
}
v___jp_93_:
{
uint64_t v___x_96_; uint8_t v___x_97_; 
v___x_96_ = 16ULL;
v___x_97_ = lean_uint64_dec_lt(v___y_94_, v___x_96_);
if (v___x_97_ == 0)
{
uint64_t v___x_98_; uint64_t v___x_99_; 
v___x_98_ = lean_uint64_sub(v___y_94_, v___x_96_);
v___x_99_ = lean_uint64_shift_left(v___y_95_, v___x_96_);
v___y_87_ = v___x_98_;
v___y_88_ = v___x_99_;
goto v___jp_86_;
}
else
{
v___y_87_ = v___y_94_;
v___y_88_ = v___y_95_;
goto v___jp_86_;
}
}
v___jp_102_:
{
if (v___x_101_ == 0)
{
uint64_t v___x_104_; 
v___x_104_ = 4294967296ULL;
v___y_94_ = v___y_103_;
v___y_95_ = v___x_104_;
goto v___jp_93_;
}
else
{
uint64_t v___x_105_; 
v___x_105_ = 1ULL;
v___y_94_ = v___y_103_;
v___y_95_ = v___x_105_;
goto v___jp_93_;
}
}
}
}
TRISM_Q_l_Crystal_Green22_u64Bit uint64_t l_Crystal_Green22_u64Bit(uint64_t v_w_111_, uint64_t v_idx_112_){
_start:
{
uint64_t v___x_113_; uint8_t v___x_114_; 
v___x_113_ = 64ULL;
v___x_114_ = lean_uint64_dec_lt(v_idx_112_, v___x_113_);
if (v___x_114_ == 0)
{
uint64_t v___x_115_; 
v___x_115_ = 0ULL;
return v___x_115_;
}
else
{
uint64_t v___x_116_; uint64_t v___x_117_; uint64_t v___x_118_; uint64_t v___x_119_; uint64_t v___x_120_; uint8_t v___x_121_; 
v___x_116_ = 63ULL;
v___x_117_ = lean_uint64_sub(v___x_116_, v_idx_112_);
v___x_118_ = l_Crystal_Green22_pow2__64(v___x_117_);
v___x_119_ = lean_uint64_mul(v_w_111_, v___x_118_);
v___x_120_ = 9223372036854775808ULL;
v___x_121_ = lean_uint64_dec_lt(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
uint64_t v___x_122_; 
v___x_122_ = 1ULL;
return v___x_122_;
}
else
{
uint64_t v___x_123_; 
v___x_123_ = 0ULL;
return v___x_123_;
}
}
}
}
TRISM_Q_l_Crystal_Green22_u64Ne uint8_t l_Crystal_Green22_u64Ne(uint64_t v_a_130_, uint64_t v_b_131_){
_start:
{
uint8_t v___x_132_; 
v___x_132_ = lean_uint64_dec_lt(v_a_130_, v_b_131_);
if (v___x_132_ == 0)
{
uint8_t v___x_133_; 
v___x_133_ = lean_uint64_dec_lt(v_b_131_, v_a_130_);
return v___x_133_;
}
else
{
return v___x_132_;
}
}
}
TRISM_Q_l_Crystal_Green22_avoidsPair53__64 uint64_t l_Crystal_Green22_avoidsPair53__64(uint64_t v_mask53_140_, uint64_t v_x_141_, uint64_t v_y_142_){
_start:
{
uint64_t v___x_143_; uint64_t v_cs_144_; uint64_t v___x_145_; uint64_t v_cp_146_; uint8_t v___x_147_; 
v___x_143_ = lean_uint64_add(v_x_141_, v_y_142_);
v_cs_144_ = l_Crystal_Green22_u64Bit(v_mask53_140_, v___x_143_);
v___x_145_ = lean_uint64_mul(v_x_141_, v_y_142_);
v_cp_146_ = l_Crystal_Green22_u64Bit(v_mask53_140_, v___x_145_);
v___x_147_ = l_Crystal_Green22_u64Ne(v_cs_144_, v_cp_146_);
if (v___x_147_ == 0)
{
uint64_t v___x_148_; 
v___x_148_ = 0ULL;
return v___x_148_;
}
else
{
uint64_t v___x_149_; 
v___x_149_ = 1ULL;
return v___x_149_;
}
}
}
TRISM_Q_l_Crystal_Green22_forced54Cycle9__64 uint64_t l_Crystal_Green22_forced54Cycle9__64(uint64_t v_mask64_158_){
_start:
{
uint64_t v___x_159_; uint64_t v___x_160_; uint64_t v___x_161_; uint64_t v___x_162_; uint8_t v___x_163_; 
v___x_159_ = 3ULL;
v___x_160_ = 7ULL;
v___x_161_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_159_, v___x_160_);
v___x_162_ = 1ULL;
v___x_163_ = lean_uint64_dec_lt(v___x_161_, v___x_162_);
if (v___x_163_ == 0)
{
uint64_t v___x_164_; uint64_t v___x_165_; uint64_t v___x_166_; uint8_t v___x_167_; 
v___x_164_ = 4ULL;
v___x_165_ = 6ULL;
v___x_166_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_164_, v___x_165_);
v___x_167_ = lean_uint64_dec_lt(v___x_166_, v___x_162_);
if (v___x_167_ == 0)
{
uint64_t v___x_168_; uint64_t v___x_169_; uint8_t v___x_170_; 
v___x_168_ = 8ULL;
v___x_169_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_159_, v___x_168_);
v___x_170_ = lean_uint64_dec_lt(v___x_169_, v___x_162_);
if (v___x_170_ == 0)
{
uint64_t v___x_171_; uint64_t v___x_172_; uint8_t v___x_173_; 
v___x_171_ = 5ULL;
v___x_172_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_171_, v___x_165_);
v___x_173_ = lean_uint64_dec_lt(v___x_172_, v___x_162_);
if (v___x_173_ == 0)
{
uint64_t v___x_174_; uint64_t v___x_175_; uint8_t v___x_176_; 
v___x_174_ = 10ULL;
v___x_175_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_159_, v___x_174_);
v___x_176_ = lean_uint64_dec_lt(v___x_175_, v___x_162_);
if (v___x_176_ == 0)
{
uint64_t v___x_177_; uint64_t v___x_178_; uint8_t v___x_179_; 
v___x_177_ = 9ULL;
v___x_178_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_164_, v___x_177_);
v___x_179_ = lean_uint64_dec_lt(v___x_178_, v___x_162_);
if (v___x_179_ == 0)
{
uint64_t v___x_180_; uint64_t v___x_181_; uint8_t v___x_182_; 
v___x_180_ = 12ULL;
v___x_181_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_159_, v___x_180_);
v___x_182_ = lean_uint64_dec_lt(v___x_181_, v___x_162_);
if (v___x_182_ == 0)
{
uint64_t v___x_183_; uint8_t v___x_184_; 
v___x_183_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_165_, v___x_177_);
v___x_184_ = lean_uint64_dec_lt(v___x_183_, v___x_162_);
if (v___x_184_ == 0)
{
uint64_t v___x_185_; uint64_t v___x_186_; uint8_t v___x_187_; 
v___x_185_ = 18ULL;
v___x_186_ = l_Crystal_Green22_avoidsPair53__64(v_mask64_158_, v___x_159_, v___x_185_);
v___x_187_ = lean_uint64_dec_lt(v___x_186_, v___x_162_);
if (v___x_187_ == 0)
{
uint64_t v___x_188_; 
v___x_188_ = 0ULL;
return v___x_188_;
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
else
{
return v___x_162_;
}
}
}
#undef TRISM_Q_l_Crystal_Green22_pow2__64
#undef TRISM_Q_l_Crystal_Green22_u64Bit
#undef TRISM_Q_l_Crystal_Green22_u64Ne
#undef TRISM_Q_l_Crystal_Green22_avoidsPair53__64
#undef TRISM_Q_l_Crystal_Green22_forced54Cycle9__64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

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
#define TRISM_Q_l_Crystal_Green22_ThreeColours_pow2__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_ThreeColours_pow2__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_ThreeColours_pow2__64 uint64_t l_Crystal_Green22_ThreeColours_pow2__64(uint64_t v_k_83_);
#if 25 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_ThreeColours_u64Bit TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_ThreeColours_u64Bit TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_ThreeColours_u64Bit uint64_t l_Crystal_Green22_ThreeColours_u64Bit(uint64_t v_w_129_, uint64_t v_idx_130_);
#if 20 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64 uint64_t l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(uint64_t v_limbVal_148_, uint64_t v_shiftBits_149_);
#if 136 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_ThreeColours_colour773__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_ThreeColours_colour773__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_ThreeColours_colour773__64 uint64_t l_Crystal_Green22_ThreeColours_colour773__64(uint64_t v_i_165_);
#if 21 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_Green22_ThreeColours_avoidsPair773__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_Green22_ThreeColours_avoidsPair773__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_Green22_ThreeColours_avoidsPair773__64 uint64_t l_Crystal_Green22_ThreeColours_avoidsPair773__64(uint64_t v_x_233_, uint64_t v_y_234_);
TRISM_Q_l_Crystal_Green22_ThreeColours_pow2__64 uint64_t l_Crystal_Green22_ThreeColours_pow2__64(uint64_t v_k_83_){
_start:
{
uint64_t v___y_85_; uint64_t v___y_86_; uint64_t v___y_91_; uint64_t v___y_92_; uint64_t v___y_98_; uint64_t v___y_99_; uint64_t v___y_105_; uint64_t v___y_106_; uint64_t v___y_112_; uint64_t v___y_113_; uint64_t v___x_118_; uint8_t v___x_119_; uint64_t v___y_121_; 
v___x_118_ = 32ULL;
v___x_119_ = lean_uint64_dec_lt(v_k_83_, v___x_118_);
if (v___x_119_ == 0)
{
uint64_t v___x_124_; 
v___x_124_ = lean_uint64_sub(v_k_83_, v___x_118_);
v___y_121_ = v___x_124_;
goto v___jp_120_;
}
else
{
v___y_121_ = v_k_83_;
goto v___jp_120_;
}
v___jp_84_:
{
uint64_t v___x_87_; uint8_t v___x_88_; 
v___x_87_ = 1ULL;
v___x_88_ = lean_uint64_dec_lt(v___y_85_, v___x_87_);
if (v___x_88_ == 0)
{
uint64_t v___x_89_; 
v___x_89_ = lean_uint64_shift_left(v___y_86_, v___x_87_);
return v___x_89_;
}
else
{
return v___y_86_;
}
}
v___jp_90_:
{
uint64_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 2ULL;
v___x_94_ = lean_uint64_dec_lt(v___y_91_, v___x_93_);
if (v___x_94_ == 0)
{
uint64_t v___x_95_; uint64_t v___x_96_; 
v___x_95_ = lean_uint64_sub(v___y_91_, v___x_93_);
v___x_96_ = lean_uint64_shift_left(v___y_92_, v___x_93_);
v___y_85_ = v___x_95_;
v___y_86_ = v___x_96_;
goto v___jp_84_;
}
else
{
v___y_85_ = v___y_91_;
v___y_86_ = v___y_92_;
goto v___jp_84_;
}
}
v___jp_97_:
{
uint64_t v___x_100_; uint8_t v___x_101_; 
v___x_100_ = 4ULL;
v___x_101_ = lean_uint64_dec_lt(v___y_98_, v___x_100_);
if (v___x_101_ == 0)
{
uint64_t v___x_102_; uint64_t v___x_103_; 
v___x_102_ = lean_uint64_sub(v___y_98_, v___x_100_);
v___x_103_ = lean_uint64_shift_left(v___y_99_, v___x_100_);
v___y_91_ = v___x_102_;
v___y_92_ = v___x_103_;
goto v___jp_90_;
}
else
{
v___y_91_ = v___y_98_;
v___y_92_ = v___y_99_;
goto v___jp_90_;
}
}
v___jp_104_:
{
uint64_t v___x_107_; uint8_t v___x_108_; 
v___x_107_ = 8ULL;
v___x_108_ = lean_uint64_dec_lt(v___y_105_, v___x_107_);
if (v___x_108_ == 0)
{
uint64_t v___x_109_; uint64_t v___x_110_; 
v___x_109_ = lean_uint64_sub(v___y_105_, v___x_107_);
v___x_110_ = lean_uint64_shift_left(v___y_106_, v___x_107_);
v___y_98_ = v___x_109_;
v___y_99_ = v___x_110_;
goto v___jp_97_;
}
else
{
v___y_98_ = v___y_105_;
v___y_99_ = v___y_106_;
goto v___jp_97_;
}
}
v___jp_111_:
{
uint64_t v___x_114_; uint8_t v___x_115_; 
v___x_114_ = 16ULL;
v___x_115_ = lean_uint64_dec_lt(v___y_112_, v___x_114_);
if (v___x_115_ == 0)
{
uint64_t v___x_116_; uint64_t v___x_117_; 
v___x_116_ = lean_uint64_sub(v___y_112_, v___x_114_);
v___x_117_ = lean_uint64_shift_left(v___y_113_, v___x_114_);
v___y_105_ = v___x_116_;
v___y_106_ = v___x_117_;
goto v___jp_104_;
}
else
{
v___y_105_ = v___y_112_;
v___y_106_ = v___y_113_;
goto v___jp_104_;
}
}
v___jp_120_:
{
if (v___x_119_ == 0)
{
uint64_t v___x_122_; 
v___x_122_ = 4294967296ULL;
v___y_112_ = v___y_121_;
v___y_113_ = v___x_122_;
goto v___jp_111_;
}
else
{
uint64_t v___x_123_; 
v___x_123_ = 1ULL;
v___y_112_ = v___y_121_;
v___y_113_ = v___x_123_;
goto v___jp_111_;
}
}
}
}
TRISM_Q_l_Crystal_Green22_ThreeColours_u64Bit uint64_t l_Crystal_Green22_ThreeColours_u64Bit(uint64_t v_w_129_, uint64_t v_idx_130_){
_start:
{
uint64_t v___x_131_; uint8_t v___x_132_; 
v___x_131_ = 64ULL;
v___x_132_ = lean_uint64_dec_lt(v_idx_130_, v___x_131_);
if (v___x_132_ == 0)
{
uint64_t v___x_133_; 
v___x_133_ = 0ULL;
return v___x_133_;
}
else
{
uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v___x_138_; uint8_t v___x_139_; 
v___x_134_ = 63ULL;
v___x_135_ = lean_uint64_sub(v___x_134_, v_idx_130_);
v___x_136_ = l_Crystal_Green22_ThreeColours_pow2__64(v___x_135_);
v___x_137_ = lean_uint64_mul(v_w_129_, v___x_136_);
v___x_138_ = 9223372036854775808ULL;
v___x_139_ = lean_uint64_dec_lt(v___x_137_, v___x_138_);
if (v___x_139_ == 0)
{
uint64_t v___x_140_; 
v___x_140_ = 1ULL;
return v___x_140_;
}
else
{
uint64_t v___x_141_; 
v___x_141_ = 0ULL;
return v___x_141_;
}
}
}
}
TRISM_Q_l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64 uint64_t l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(uint64_t v_limbVal_148_, uint64_t v_shiftBits_149_){
_start:
{
uint64_t v___x_150_; uint64_t v___x_151_; uint64_t v___x_152_; uint64_t v___x_153_; uint64_t v___x_154_; uint64_t v_d_155_; uint64_t v___x_156_; uint8_t v___x_157_; 
v___x_150_ = l_Crystal_Green22_ThreeColours_u64Bit(v_limbVal_148_, v_shiftBits_149_);
v___x_151_ = 1ULL;
v___x_152_ = lean_uint64_add(v_shiftBits_149_, v___x_151_);
v___x_153_ = l_Crystal_Green22_ThreeColours_u64Bit(v_limbVal_148_, v___x_152_);
v___x_154_ = lean_uint64_shift_left(v___x_153_, v___x_151_);
v_d_155_ = lean_uint64_add(v___x_150_, v___x_154_);
v___x_156_ = 3ULL;
v___x_157_ = lean_uint64_dec_lt(v_d_155_, v___x_156_);
if (v___x_157_ == 0)
{
uint64_t v___x_158_; 
v___x_158_ = 0ULL;
return v___x_158_;
}
else
{
return v_d_155_;
}
}
}
TRISM_Q_l_Crystal_Green22_ThreeColours_colour773__64 uint64_t l_Crystal_Green22_ThreeColours_colour773__64(uint64_t v_i_165_){
_start:
{
uint64_t v___x_166_; uint8_t v___x_167_; 
v___x_166_ = 32ULL;
v___x_167_ = lean_uint64_dec_lt(v_i_165_, v___x_166_);
if (v___x_167_ == 0)
{
uint64_t v___x_168_; uint8_t v___x_169_; 
v___x_168_ = 64ULL;
v___x_169_ = lean_uint64_dec_lt(v_i_165_, v___x_168_);
if (v___x_169_ == 0)
{
uint64_t v___x_170_; uint8_t v___x_171_; 
v___x_170_ = 96ULL;
v___x_171_ = lean_uint64_dec_lt(v_i_165_, v___x_170_);
if (v___x_171_ == 0)
{
uint64_t v___x_172_; uint8_t v___x_173_; 
v___x_172_ = 128ULL;
v___x_173_ = lean_uint64_dec_lt(v_i_165_, v___x_172_);
if (v___x_173_ == 0)
{
uint64_t v___x_174_; uint8_t v___x_175_; 
v___x_174_ = 160ULL;
v___x_175_ = lean_uint64_dec_lt(v_i_165_, v___x_174_);
if (v___x_175_ == 0)
{
uint64_t v___x_176_; uint8_t v___x_177_; 
v___x_176_ = 192ULL;
v___x_177_ = lean_uint64_dec_lt(v_i_165_, v___x_176_);
if (v___x_177_ == 0)
{
uint64_t v___x_178_; uint8_t v___x_179_; 
v___x_178_ = 224ULL;
v___x_179_ = lean_uint64_dec_lt(v_i_165_, v___x_178_);
if (v___x_179_ == 0)
{
uint64_t v___x_180_; uint8_t v___x_181_; 
v___x_180_ = 256ULL;
v___x_181_ = lean_uint64_dec_lt(v_i_165_, v___x_180_);
if (v___x_181_ == 0)
{
uint64_t v___x_182_; uint8_t v___x_183_; 
v___x_182_ = 288ULL;
v___x_183_ = lean_uint64_dec_lt(v_i_165_, v___x_182_);
if (v___x_183_ == 0)
{
uint64_t v___x_184_; 
v___x_184_ = 0ULL;
return v___x_184_;
}
else
{
uint64_t v___x_185_; uint64_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; uint64_t v___x_189_; 
v___x_185_ = 341ULL;
v___x_186_ = lean_uint64_sub(v_i_165_, v___x_180_);
v___x_187_ = 1ULL;
v___x_188_ = lean_uint64_shift_left(v___x_186_, v___x_187_);
v___x_189_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_185_, v___x_188_);
return v___x_189_;
}
}
else
{
uint64_t v___x_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v___x_193_; uint64_t v___x_194_; 
v___x_190_ = 6148914691236517205ULL;
v___x_191_ = lean_uint64_sub(v_i_165_, v___x_178_);
v___x_192_ = 1ULL;
v___x_193_ = lean_uint64_shift_left(v___x_191_, v___x_192_);
v___x_194_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_190_, v___x_193_);
return v___x_194_;
}
}
else
{
uint64_t v___x_195_; uint64_t v___x_196_; uint64_t v___x_197_; uint64_t v___x_198_; uint64_t v___x_199_; 
v___x_195_ = 6148914691236517205ULL;
v___x_196_ = lean_uint64_sub(v_i_165_, v___x_176_);
v___x_197_ = 1ULL;
v___x_198_ = lean_uint64_shift_left(v___x_196_, v___x_197_);
v___x_199_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_195_, v___x_198_);
return v___x_199_;
}
}
else
{
uint64_t v___x_200_; uint64_t v___x_201_; uint64_t v___x_202_; uint64_t v___x_203_; uint64_t v___x_204_; 
v___x_200_ = 6148914691236517205ULL;
v___x_201_ = lean_uint64_sub(v_i_165_, v___x_174_);
v___x_202_ = 1ULL;
v___x_203_ = lean_uint64_shift_left(v___x_201_, v___x_202_);
v___x_204_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_200_, v___x_203_);
return v___x_204_;
}
}
else
{
uint64_t v___x_205_; uint64_t v___x_206_; uint64_t v___x_207_; uint64_t v___x_208_; uint64_t v___x_209_; 
v___x_205_ = 6148914691236517205ULL;
v___x_206_ = lean_uint64_sub(v_i_165_, v___x_172_);
v___x_207_ = 1ULL;
v___x_208_ = lean_uint64_shift_left(v___x_206_, v___x_207_);
v___x_209_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_205_, v___x_208_);
return v___x_209_;
}
}
else
{
uint64_t v___x_210_; uint64_t v___x_211_; uint64_t v___x_212_; uint64_t v___x_213_; uint64_t v___x_214_; 
v___x_210_ = 6148914691236517205ULL;
v___x_211_ = lean_uint64_sub(v_i_165_, v___x_170_);
v___x_212_ = 1ULL;
v___x_213_ = lean_uint64_shift_left(v___x_211_, v___x_212_);
v___x_214_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_210_, v___x_213_);
return v___x_214_;
}
}
else
{
uint64_t v___x_215_; uint64_t v___x_216_; uint64_t v___x_217_; uint64_t v___x_218_; uint64_t v___x_219_; 
v___x_215_ = 6150415891112307370ULL;
v___x_216_ = lean_uint64_sub(v_i_165_, v___x_168_);
v___x_217_ = 1ULL;
v___x_218_ = lean_uint64_shift_left(v___x_216_, v___x_217_);
v___x_219_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_215_, v___x_218_);
return v___x_219_;
}
}
else
{
uint64_t v___x_220_; uint64_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v___x_224_; 
v___x_220_ = 12297829382473034408ULL;
v___x_221_ = lean_uint64_sub(v_i_165_, v___x_166_);
v___x_222_ = 1ULL;
v___x_223_ = lean_uint64_shift_left(v___x_221_, v___x_222_);
v___x_224_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_220_, v___x_223_);
return v___x_224_;
}
}
else
{
uint64_t v___x_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; 
v___x_225_ = 89456640ULL;
v___x_226_ = 1ULL;
v___x_227_ = lean_uint64_shift_left(v_i_165_, v___x_226_);
v___x_228_ = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(v___x_225_, v___x_227_);
return v___x_228_;
}
}
}
TRISM_Q_l_Crystal_Green22_ThreeColours_avoidsPair773__64 uint64_t l_Crystal_Green22_ThreeColours_avoidsPair773__64(uint64_t v_x_233_, uint64_t v_y_234_){
_start:
{
uint64_t v___x_235_; uint64_t v_cs_236_; uint64_t v___x_237_; uint64_t v_cp_238_; uint8_t v___x_239_; 
v___x_235_ = lean_uint64_add(v_x_233_, v_y_234_);
v_cs_236_ = l_Crystal_Green22_ThreeColours_colour773__64(v___x_235_);
v___x_237_ = lean_uint64_mul(v_x_233_, v_y_234_);
v_cp_238_ = l_Crystal_Green22_ThreeColours_colour773__64(v___x_237_);
v___x_239_ = lean_uint64_dec_lt(v_cs_236_, v_cp_238_);
if (v___x_239_ == 0)
{
uint8_t v___x_240_; 
v___x_240_ = lean_uint64_dec_lt(v_cp_238_, v_cs_236_);
if (v___x_240_ == 0)
{
uint64_t v___x_241_; 
v___x_241_ = 0ULL;
return v___x_241_;
}
else
{
uint64_t v___x_242_; 
v___x_242_ = 1ULL;
return v___x_242_;
}
}
else
{
uint64_t v___x_243_; 
v___x_243_ = 1ULL;
return v___x_243_;
}
}
}
#undef TRISM_Q_l_Crystal_Green22_ThreeColours_pow2__64
#undef TRISM_Q_l_Crystal_Green22_ThreeColours_u64Bit
#undef TRISM_Q_l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64
#undef TRISM_Q_l_Crystal_Green22_ThreeColours_colour773__64
#undef TRISM_Q_l_Crystal_Green22_ThreeColours_avoidsPair773__64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif
/* ==================== Independent C99 Oracles & Two-Way Parity ==================== */

static uint64_t oracle_avoids_pair53(uint64_t mask, uint32_t x, uint32_t y) {
    uint64_t cs = (mask >> (x + y)) & UINT64_C(1);
    uint64_t cp = (mask >> (x * y)) & UINT64_C(1);
    return (cs != cp) ? UINT64_C(1) : UINT64_C(0);
}

static int certify_n0_two_lower53(uint32_t *pairs_checked_out) {
    static const uint64_t MASK53 = UINT64_C(0x001f359b5b200380);
    static const uint64_t TEST_MASKS[3] = {
        UINT64_C(0x001f359b5b200380),
        UINT64_C(0x0000000000000000),
        UINT64_C(0xFFFFFFFFFFFFFFFF)
    };
    uint32_t checked = 0u;
    for (uint32_t x = 3u; x * 3u <= 53u; ++x) {
        for (uint32_t y = 3u; x * y <= 53u; ++y) {
            checked++;
            if (l_Crystal_Green22_avoidsPair53__64(MASK53, (uint64_t)x, (uint64_t)y) != UINT64_C(1)) {
                return 0;
            }
            for (size_t m = 0u; m < 3u; ++m) {
                uint64_t mk = TEST_MASKS[m];
                if (l_Crystal_Green22_avoidsPair53__64(mk, (uint64_t)x, (uint64_t)y) !=
                    oracle_avoids_pair53(mk, x, y)) {
                    return 0;
                }
            }
        }
    }
    *pairs_checked_out = checked;
    return 1;
}

static int certify_n0_two_upper54(void) {
    static const uint32_t PAIRS[9][2] = {
        {3u, 7u}, {4u, 6u}, {3u, 8u}, {5u, 6u}, {3u, 10u},
        {4u, 9u}, {3u, 12u}, {6u, 9u}, {3u, 18u}
    };
    static const uint32_t CYCLE_VERTS[9] = {
        21u, 10u, 24u, 11u, 30u, 13u, 36u, 15u, 54u
    };
    static const uint32_t EDGE_ENDPOINTS[9][2] = {
        {1u, 0u}, {1u, 2u}, {3u, 2u}, {3u, 4u}, {5u, 4u},
        {5u, 6u}, {7u, 6u}, {7u, 8u}, {0u, 8u}
    };

    for (size_t e = 0u; e < 9u; ++e) {
        uint32_t x = PAIRS[e][0];
        uint32_t y = PAIRS[e][1];
        uint32_t u = CYCLE_VERTS[EDGE_ENDPOINTS[e][0]];
        uint32_t v = CYCLE_VERTS[EDGE_ENDPOINTS[e][1]];
        if (x < 3u || y < 3u || x + y > 54u || x * y > 54u) return 0;
        if (x + y != u || x * y != v) return 0;
    }
    for (uint32_t mask9 = 0u; mask9 < 512u; ++mask9) {
        uint64_t mask64 = 0ULL;
        int avoids_oracle = 1;
        for (size_t v = 0u; v < 9u; ++v) {
            if (((mask9 >> v) & 1u) != 0u) {
                mask64 |= (UINT64_C(1) << CYCLE_VERTS[v]);
            }
        }
        for (size_t e = 0u; e < 9u; ++e) {
            uint32_t cu = (mask9 >> EDGE_ENDPOINTS[e][0]) & 1u;
            uint32_t cv = (mask9 >> EDGE_ENDPOINTS[e][1]) & 1u;
            if (cu == cv) {
                avoids_oracle = 0;
                break;
            }
        }
        if (avoids_oracle) return 0;
        if (l_Crystal_Green22_forced54Cycle9__64(mask64) != UINT64_C(1)) return 0;
    }
    return 1;
}

static uint32_t oracle_colour773(uint32_t i) {
    static const uint64_t LIMBS[9] = {
        0x0000000005550000ULL,
        0xaaaaaaaaaaaaaaa8ULL,
        0x555aaaaaaaaaaaaaULL,
        0x5555555555555555ULL,
        0x5555555555555555ULL,
        0x5555555555555555ULL,
        0x5555555555555555ULL,
        0x5555555555555555ULL,
        0x0000000000000155ULL
    };
    uint32_t bit_pos = 2u * i;
    uint32_t word_idx = bit_pos >> 6u;
    uint32_t shift = bit_pos & 63u;
    uint32_t d;
    uint64_t lean_limb_dec;
    if (word_idx >= 9u) return 0u;
    d = (uint32_t)((LIMBS[word_idx] >> shift) & UINT64_C(3));
    if (d >= 3u) d = 0u;
    lean_limb_dec = l_Crystal_Green22_ThreeColours_decodeBase4Mod3__64(LIMBS[word_idx], (uint64_t)shift);
    if (lean_limb_dec != (uint64_t)d) return 99u;
    return d;
}

static int certify_n0_three_lower773(uint32_t counts_out[3], uint32_t *pairs_checked_out) {
    uint32_t checked = 0u;
    counts_out[0] = 0u;
    counts_out[1] = 0u;
    counts_out[2] = 0u;

    for (uint32_t i = 0u; i <= 800u; ++i) {
        uint32_t c_orac = oracle_colour773(i);
        uint64_t c_lean = l_Crystal_Green22_ThreeColours_colour773__64((uint64_t)i);
        if (c_orac >= 3u || c_lean != (uint64_t)c_orac) return 0;
        if (i >= 1u && i <= 773u) counts_out[c_orac]++;
    }
    if (counts_out[0] != 539u || counts_out[1] != 177u || counts_out[2] != 57u) return 0;

    for (uint32_t x = 3u; x * 3u <= 773u; ++x) {
        for (uint32_t y = 3u; x * y <= 773u; ++y) {
            uint64_t lean_ok = l_Crystal_Green22_ThreeColours_avoidsPair773__64((uint64_t)x, (uint64_t)y);
            checked++;
            if (oracle_colour773(x + y) == oracle_colour773(x * y)) return 0;
            if (lean_ok != UINT64_C(1)) return 0;
        }
    }
    *pairs_checked_out = checked;
    return 1;
}

int main(void) {
    uint32_t pairs53 = 0u;
    uint32_t pairs773 = 0u;
    uint32_t counts773[3] = {0u, 0u, 0u};

    printf("=== Pure-Integer ISO C99 Certifier: Ben Green Problem #22 Sum-Product Thresholds N_0(r) ===\n");
    if (!certify_n0_one()) {
        fprintf(stderr, "FAIL: N_0(1) = 9 verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (1 Colour): N_0(1) = 9 certified.\n");

    if (!certify_n0_two_lower53(&pairs53) || !certify_n0_two_upper54()) {
        fprintf(stderr, "FAIL: N_0(2) = 54 verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 2 (2 Colours & M5 Parity): N_0(2) = 54 certified (N=53 mask 0x1f359b5b200380 avoids %u pairs; N=54 9-cycle forces 512/512).\n",
           pairs53);

    if (!certify_n0_three_lower773(counts773, &pairs773)) {
        fprintf(stderr, "FAIL: N_0(3) >= 774 verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (3 Colours & 9-Limb M5 Parity): N_0(3) >= 774 certified (N=773 witness colours=[%u,%u,%u] avoids all %u pairs).\n",
           counts773[0], counts773[1], counts773[2], pairs773);
    return 0;
}
