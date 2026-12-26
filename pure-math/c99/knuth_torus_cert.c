/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * knuth_torus_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Router Slice
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries, ZERO division
 * or modulo operators inside the unmodified Lean 4.36.0 (`lean -c`) 64-bit router kernel.
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/Knuth.lean`,
 * theorem `directed_torus_three_hamiltonian_cycles_iff`), an independent zero-import
 * formalization of the solved classification for Donald E. Knuth's 2026 problem on
 * decomposing all 3*m^3 directed edges of the 3D directed torus (Z / mZ)^3 into three
 * arc-disjoint directed Hamiltonian cycles of length m^3:
 *
 *   HasThreeHamiltonianCycles(m)  <==>  m >= 3   (for all integers m >= 2).
 *
 * The classification was already known and earlier formal proofs of its three parts
 * (odd m, even m, m = 2) exist; see the repository README for references.
 *
 * Independently certifies:
 *   Part 0 (Permutation Table):
 *     - Checks that the 6 rows used by Part 1 are pairwise distinct permutations of
 *       {0, 1, 2}, i.e. that the sweep really ranges over all of S_3 at every vertex.
 *   Part 1 (Exhaustive m = 2 Impossibility):
 *     - Sweeps all (3!)^8 = 1,679,616 local arc-colour permutations on (Z / 2Z)^3
 *       with zero symmetry reductions and confirms 0 valid decompositions.
 *   Part 2 (Division-Free Lean 4.36.0 Router across Odd AND Even m >= 3):
 *     - Executes the unmodified Lean 4.36.0 (`lean -c`) division-free 64-bit scalar router
 *       `l_Crystal_KnuthCycles_torusStep64` (`torusStep64` in `Knuth.lean`) across odd moduli (m = 3, 5, 7, 9, 11) and
 *       even moduli (m = 4, 6, 8, 10, 12, 16, 24, 32), verifying:
 *         (a) Bijective local dispatch of {+e_0, +e_1, +e_2} at all m^3 vertices
 *             (exact partition of all 3*m^3 directed torus arcs);
 *         (b) Single-orbit period-m^3 Hamiltonian cycle for each colour c in {0,1,2}.
 *   Part 3 (Command Line):
 *     - Run `./knuth_torus_cert [m1 m2 ...]` to certify custom moduli 3 <= m <= 512
 *       (plain decimal digits only; anything else is rejected with exit code 1).
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror knuth_torus_cert.c -o knuth_torus_cert
 *   ./knuth_torus_cert
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* ==================== Unmodified Lean 4.36.0 (`lean -c`) Division-Free 64-bit Router ==================== */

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
#if 8 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_addMod64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_addMod64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_addMod64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_addMod64(uint64_t v_m_1787_, uint64_t v_a_1788_, uint64_t v_b_1789_);
#if 9 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd uint8_t l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd(uint64_t v_m_1766_);
#if 11 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64Eq TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64Eq TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64Eq uint8_t l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(uint64_t v_a_1754_, uint64_t v_b_1755_);
#if 53 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64(uint64_t v_m_1850_, uint64_t v_i_1851_, uint64_t v_j_1852_);
#if 92 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_routePerm64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_routePerm64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_routePerm64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_routePerm64(uint64_t v_m_1883_, uint64_t v_i_1884_, uint64_t v_j_1885_, uint64_t v_k_1886_);
#if 11 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_pick3 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_pick3 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_pick3 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_pick3(uint64_t v_c_1801_, uint64_t v_d0_1802_, uint64_t v_d1_1803_, uint64_t v_d2_1804_);
#if 52 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_permDir64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_permDir64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_permDir64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_permDir64(uint64_t v_p_1819_, uint64_t v_c_1820_);
#if 10 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_incMod64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_incMod64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_incMod64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_incMod64(uint64_t v_m_1775_, uint64_t v_x_1776_);
#if 57 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_Crystal_KnuthCycles_torusStep64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_Crystal_KnuthCycles_torusStep64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_Crystal_KnuthCycles_torusStep64 uint64_t l_Crystal_KnuthCycles_torusStep64(uint64_t v_m_1934_, uint64_t v_c_1935_, uint64_t v_i_1936_, uint64_t v_j_1937_, uint64_t v_k_1938_);
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_addMod64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_addMod64(uint64_t v_m_1787_, uint64_t v_a_1788_, uint64_t v_b_1789_){
_start:
{
uint64_t v_ab_1790_; uint8_t v___x_1791_; 
v_ab_1790_ = lean_uint64_add(v_a_1788_, v_b_1789_);
v___x_1791_ = lean_uint64_dec_lt(v_ab_1790_, v_m_1787_);
if (v___x_1791_ == 0)
{
uint64_t v___x_1792_; 
v___x_1792_ = lean_uint64_sub(v_ab_1790_, v_m_1787_);
return v___x_1792_;
}
else
{
return v_ab_1790_;
}
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd uint8_t l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd(uint64_t v_m_1766_){
_start:
{
uint64_t v___x_1767_; uint64_t v___x_1768_; uint64_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1767_ = 0ULL;
v___x_1768_ = 63ULL;
v___x_1769_ = lean_uint64_shift_left(v_m_1766_, v___x_1768_);
v___x_1770_ = lean_uint64_dec_lt(v___x_1767_, v___x_1769_);
return v___x_1770_;
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64Eq uint8_t l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(uint64_t v_a_1754_, uint64_t v_b_1755_){
_start:
{
uint8_t v___x_1756_; 
v___x_1756_ = lean_uint64_dec_lt(v_a_1754_, v_b_1755_);
if (v___x_1756_ == 0)
{
uint8_t v___x_1757_; 
v___x_1757_ = lean_uint64_dec_lt(v_b_1755_, v_a_1754_);
if (v___x_1757_ == 0)
{
uint8_t v___x_1758_; 
v___x_1758_ = 1;
return v___x_1758_;
}
else
{
return v___x_1756_;
}
}
else
{
uint8_t v___x_1759_; 
v___x_1759_ = 0;
return v___x_1759_;
}
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64(uint64_t v_m_1850_, uint64_t v_i_1851_, uint64_t v_j_1852_){
_start:
{
uint64_t v___x_1853_; uint64_t v_m1_1854_; uint8_t v___x_1855_; 
v___x_1853_ = 1ULL;
v_m1_1854_ = lean_uint64_sub(v_m_1850_, v___x_1853_);
v___x_1855_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1851_, v_m1_1854_);
if (v___x_1855_ == 0)
{
uint64_t v___x_1856_; uint64_t v_m2_1857_; uint8_t v___x_1858_; 
v___x_1856_ = 2ULL;
v_m2_1857_ = lean_uint64_sub(v_m_1850_, v___x_1856_);
v___x_1858_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_j_1852_, v_m1_1854_);
if (v___x_1858_ == 0)
{
uint64_t v___x_1859_; uint8_t v___x_1860_; 
v___x_1859_ = lean_uint64_add(v_i_1851_, v_j_1852_);
v___x_1860_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v___x_1859_, v_m2_1857_);
if (v___x_1860_ == 0)
{
uint64_t v___x_1861_; 
v___x_1861_ = 0ULL;
return v___x_1861_;
}
else
{
uint8_t v___x_1862_; 
v___x_1862_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1851_, v_m2_1857_);
if (v___x_1862_ == 0)
{
return v___x_1856_;
}
else
{
uint64_t v___x_1863_; 
v___x_1863_ = 3ULL;
return v___x_1863_;
}
}
}
else
{
uint64_t v___x_1864_; uint8_t v___x_1865_; 
v___x_1864_ = 0ULL;
v___x_1865_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1851_, v___x_1864_);
if (v___x_1865_ == 0)
{
uint8_t v___x_1866_; 
v___x_1866_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1851_, v_m2_1857_);
if (v___x_1866_ == 0)
{
uint64_t v___x_1867_; 
v___x_1867_ = 5ULL;
return v___x_1867_;
}
else
{
uint64_t v___x_1868_; 
v___x_1868_ = 4ULL;
return v___x_1868_;
}
}
else
{
uint64_t v___x_1869_; 
v___x_1869_ = 3ULL;
return v___x_1869_;
}
}
}
else
{
uint64_t v___x_1870_; uint8_t v___x_1871_; 
v___x_1870_ = 0ULL;
v___x_1871_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_j_1852_, v___x_1870_);
if (v___x_1871_ == 0)
{
uint8_t v___x_1872_; 
v___x_1872_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_j_1852_, v_m1_1854_);
if (v___x_1872_ == 0)
{
return v___x_1853_;
}
else
{
uint64_t v___x_1873_; 
v___x_1873_ = 5ULL;
return v___x_1873_;
}
}
else
{
uint64_t v___x_1874_; 
v___x_1874_ = 4ULL;
return v___x_1874_;
}
}
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_routePerm64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_routePerm64(uint64_t v_m_1883_, uint64_t v_i_1884_, uint64_t v_j_1885_, uint64_t v_k_1886_){
_start:
{
uint64_t v___x_1887_; uint64_t v_s_1888_; uint64_t v___x_1889_; uint64_t v_m1_1890_; uint8_t v___x_1891_; 
v___x_1887_ = l___private_Knuth_0__Crystal_KnuthCycles_addMod64(v_m_1883_, v_i_1884_, v_j_1885_);
v_s_1888_ = l___private_Knuth_0__Crystal_KnuthCycles_addMod64(v_m_1883_, v___x_1887_, v_k_1886_);
v___x_1889_ = 1ULL;
v_m1_1890_ = lean_uint64_sub(v_m_1883_, v___x_1889_);
v___x_1891_ = l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd(v_m_1883_);
if (v___x_1891_ == 0)
{
uint64_t v___x_1892_; uint8_t v___x_1893_; 
v___x_1892_ = 4ULL;
v___x_1893_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_m_1883_, v___x_1892_);
if (v___x_1893_ == 0)
{
uint64_t v___x_1894_; uint8_t v___x_1895_; 
v___x_1894_ = 0ULL;
v___x_1895_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1894_);
if (v___x_1895_ == 0)
{
uint64_t v___x_1896_; uint8_t v___x_1897_; 
v___x_1896_ = 2ULL;
v___x_1897_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1889_);
if (v___x_1897_ == 0)
{
uint64_t v_m2_1898_; uint8_t v___x_1899_; 
v_m2_1898_ = lean_uint64_sub(v_m_1883_, v___x_1896_);
v___x_1899_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1896_);
if (v___x_1899_ == 0)
{
uint64_t v___x_1900_; uint8_t v___x_1901_; 
v___x_1900_ = 3ULL;
v___x_1901_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1900_);
if (v___x_1901_ == 0)
{
uint8_t v___x_1902_; 
v___x_1902_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1892_);
if (v___x_1902_ == 0)
{
return v___x_1894_;
}
else
{
uint8_t v___x_1903_; 
v___x_1903_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1884_, v___x_1894_);
if (v___x_1903_ == 0)
{
return v___x_1894_;
}
else
{
return v___x_1889_;
}
}
}
else
{
uint8_t v___x_1904_; 
v___x_1904_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_j_1885_, v_m2_1898_);
if (v___x_1904_ == 0)
{
return v___x_1894_;
}
else
{
uint64_t v___x_1905_; 
v___x_1905_ = 5ULL;
return v___x_1905_;
}
}
}
else
{
uint8_t v___x_1906_; 
v___x_1906_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1884_, v_m2_1898_);
if (v___x_1906_ == 0)
{
return v___x_1894_;
}
else
{
return v___x_1889_;
}
}
}
else
{
uint8_t v___x_1907_; 
v___x_1907_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_k_1886_, v___x_1896_);
if (v___x_1907_ == 0)
{
uint64_t v___x_1908_; 
v___x_1908_ = 3ULL;
return v___x_1908_;
}
else
{
return v___x_1889_;
}
}
}
else
{
uint64_t v___x_1909_; 
v___x_1909_ = l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64(v_m_1883_, v_i_1884_, v_j_1885_);
return v___x_1909_;
}
}
else
{
uint64_t v___x_1910_; uint8_t v___x_1911_; 
v___x_1910_ = 0ULL;
v___x_1911_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1910_);
if (v___x_1911_ == 0)
{
uint8_t v___x_1912_; 
v___x_1912_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1889_);
if (v___x_1912_ == 0)
{
return v___x_1892_;
}
else
{
uint64_t v___x_1913_; 
v___x_1913_ = 3ULL;
return v___x_1913_;
}
}
else
{
uint64_t v___x_1914_; 
v___x_1914_ = l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64(v_m_1883_, v_i_1884_, v_j_1885_);
return v___x_1914_;
}
}
}
else
{
uint64_t v___x_1915_; uint8_t v___x_1916_; 
v___x_1915_ = 0ULL;
v___x_1916_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v___x_1915_);
if (v___x_1916_ == 0)
{
uint8_t v___x_1917_; 
v___x_1917_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_s_1888_, v_m1_1890_);
if (v___x_1917_ == 0)
{
uint8_t v___x_1918_; 
v___x_1918_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1884_, v_m1_1890_);
if (v___x_1918_ == 0)
{
uint64_t v___x_1919_; 
v___x_1919_ = 4ULL;
return v___x_1919_;
}
else
{
uint64_t v___x_1920_; 
v___x_1920_ = 2ULL;
return v___x_1920_;
}
}
else
{
uint8_t v___x_1921_; 
v___x_1921_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_i_1884_, v___x_1915_);
if (v___x_1921_ == 0)
{
uint64_t v___x_1922_; 
v___x_1922_ = 5ULL;
return v___x_1922_;
}
else
{
uint64_t v___x_1923_; 
v___x_1923_ = 3ULL;
return v___x_1923_;
}
}
}
else
{
return v___x_1915_;
}
}
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_pick3 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_pick3(uint64_t v_c_1801_, uint64_t v_d0_1802_, uint64_t v_d1_1803_, uint64_t v_d2_1804_){
_start:
{
uint64_t v___x_1805_; uint8_t v___x_1806_; 
v___x_1805_ = 1ULL;
v___x_1806_ = lean_uint64_dec_lt(v_c_1801_, v___x_1805_);
if (v___x_1806_ == 0)
{
uint64_t v___x_1807_; uint8_t v___x_1808_; 
v___x_1807_ = 2ULL;
v___x_1808_ = lean_uint64_dec_lt(v_c_1801_, v___x_1807_);
if (v___x_1808_ == 0)
{
return v_d2_1804_;
}
else
{
return v_d1_1803_;
}
}
else
{
return v_d0_1802_;
}
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_permDir64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_permDir64(uint64_t v_p_1819_, uint64_t v_c_1820_){
_start:
{
uint64_t v___x_1821_; uint8_t v___x_1822_; 
v___x_1821_ = 1ULL;
v___x_1822_ = lean_uint64_dec_lt(v_p_1819_, v___x_1821_);
if (v___x_1822_ == 0)
{
uint64_t v___x_1823_; uint8_t v___x_1824_; 
v___x_1823_ = 2ULL;
v___x_1824_ = lean_uint64_dec_lt(v_p_1819_, v___x_1823_);
if (v___x_1824_ == 0)
{
uint64_t v___x_1825_; uint8_t v___x_1826_; 
v___x_1825_ = 3ULL;
v___x_1826_ = lean_uint64_dec_lt(v_p_1819_, v___x_1825_);
if (v___x_1826_ == 0)
{
uint64_t v___x_1827_; uint8_t v___x_1828_; 
v___x_1827_ = 4ULL;
v___x_1828_ = lean_uint64_dec_lt(v_p_1819_, v___x_1827_);
if (v___x_1828_ == 0)
{
uint64_t v___x_1829_; uint8_t v___x_1830_; 
v___x_1829_ = 5ULL;
v___x_1830_ = lean_uint64_dec_lt(v_p_1819_, v___x_1829_);
if (v___x_1830_ == 0)
{
uint64_t v___x_1831_; uint64_t v___x_1832_; 
v___x_1831_ = 0ULL;
v___x_1832_ = l___private_Knuth_0__Crystal_KnuthCycles_pick3(v_c_1820_, v___x_1823_, v___x_1821_, v___x_1831_);
return v___x_1832_;
}
else
{
uint64_t v___x_1833_; uint64_t v___x_1834_; 
v___x_1833_ = 0ULL;
v___x_1834_ = l___private_Knuth_0__Crystal_KnuthCycles_pick3(v_c_1820_, v___x_1823_, v___x_1833_, v___x_1821_);
return v___x_1834_;
}
}
else
{
uint64_t v___x_1835_; uint64_t v___x_1836_; 
v___x_1835_ = 0ULL;
v___x_1836_ = l___private_Knuth_0__Crystal_KnuthCycles_pick3(v_c_1820_, v___x_1821_, v___x_1823_, v___x_1835_);
return v___x_1836_;
}
}
else
{
uint64_t v___x_1837_; uint64_t v___x_1838_; 
v___x_1837_ = 0ULL;
v___x_1838_ = l___private_Knuth_0__Crystal_KnuthCycles_pick3(v_c_1820_, v___x_1821_, v___x_1837_, v___x_1823_);
return v___x_1838_;
}
}
else
{
uint64_t v___x_1839_; uint64_t v___x_1840_; 
v___x_1839_ = 0ULL;
v___x_1840_ = l___private_Knuth_0__Crystal_KnuthCycles_pick3(v_c_1820_, v___x_1839_, v___x_1823_, v___x_1821_);
return v___x_1840_;
}
}
else
{
uint64_t v___x_1841_; uint64_t v___x_1842_; uint64_t v___x_1843_; 
v___x_1841_ = 0ULL;
v___x_1842_ = 2ULL;
v___x_1843_ = l___private_Knuth_0__Crystal_KnuthCycles_pick3(v_c_1820_, v___x_1841_, v___x_1821_, v___x_1842_);
return v___x_1843_;
}
}
}
TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_incMod64 uint64_t l___private_Knuth_0__Crystal_KnuthCycles_incMod64(uint64_t v_m_1775_, uint64_t v_x_1776_){
_start:
{
uint64_t v___x_1777_; uint64_t v_x1_1778_; uint8_t v___x_1779_; 
v___x_1777_ = 1ULL;
v_x1_1778_ = lean_uint64_add(v_x_1776_, v___x_1777_);
v___x_1779_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_x1_1778_, v_m_1775_);
if (v___x_1779_ == 0)
{
return v_x1_1778_;
}
else
{
uint64_t v___x_1780_; 
v___x_1780_ = 0ULL;
return v___x_1780_;
}
}
}
TRISM_Q_l_Crystal_KnuthCycles_torusStep64 uint64_t l_Crystal_KnuthCycles_torusStep64(uint64_t v_m_1934_, uint64_t v_c_1935_, uint64_t v_i_1936_, uint64_t v_j_1937_, uint64_t v_k_1938_){
_start:
{
uint64_t v___y_1940_; uint64_t v___y_1941_; uint64_t v___y_1942_; uint64_t v___x_1949_; uint64_t v_a_1950_; uint64_t v___y_1952_; uint64_t v___y_1953_; uint64_t v___x_1957_; uint64_t v___y_1959_; uint8_t v___x_1962_; 
v___x_1949_ = l___private_Knuth_0__Crystal_KnuthCycles_routePerm64(v_m_1934_, v_i_1936_, v_j_1937_, v_k_1938_);
v_a_1950_ = l___private_Knuth_0__Crystal_KnuthCycles_permDir64(v___x_1949_, v_c_1935_);
v___x_1957_ = 1ULL;
v___x_1962_ = lean_uint64_dec_lt(v_a_1950_, v___x_1957_);
if (v___x_1962_ == 0)
{
v___y_1959_ = v_i_1936_;
goto v___jp_1958_;
}
else
{
uint64_t v___x_1963_; 
v___x_1963_ = l___private_Knuth_0__Crystal_KnuthCycles_incMod64(v_m_1934_, v_i_1936_);
v___y_1959_ = v___x_1963_;
goto v___jp_1958_;
}
v___jp_1939_:
{
uint64_t v___x_1943_; uint64_t v___x_1944_; uint64_t v___x_1945_; uint64_t v___x_1946_; uint64_t v___x_1947_; uint64_t v___x_1948_; 
v___x_1943_ = 40ULL;
v___x_1944_ = lean_uint64_shift_left(v___y_1940_, v___x_1943_);
v___x_1945_ = 20ULL;
v___x_1946_ = lean_uint64_shift_left(v___y_1941_, v___x_1945_);
v___x_1947_ = lean_uint64_add(v___x_1944_, v___x_1946_);
v___x_1948_ = lean_uint64_add(v___x_1947_, v___y_1942_);
return v___x_1948_;
}
v___jp_1951_:
{
uint64_t v___x_1954_; uint8_t v___x_1955_; 
v___x_1954_ = 2ULL;
v___x_1955_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_a_1950_, v___x_1954_);
if (v___x_1955_ == 0)
{
v___y_1940_ = v___y_1952_;
v___y_1941_ = v___y_1953_;
v___y_1942_ = v_k_1938_;
goto v___jp_1939_;
}
else
{
uint64_t v___x_1956_; 
v___x_1956_ = l___private_Knuth_0__Crystal_KnuthCycles_incMod64(v_m_1934_, v_k_1938_);
v___y_1940_ = v___y_1952_;
v___y_1941_ = v___y_1953_;
v___y_1942_ = v___x_1956_;
goto v___jp_1939_;
}
}
v___jp_1958_:
{
uint8_t v___x_1960_; 
v___x_1960_ = l___private_Knuth_0__Crystal_KnuthCycles_u64Eq(v_a_1950_, v___x_1957_);
if (v___x_1960_ == 0)
{
v___y_1952_ = v___y_1959_;
v___y_1953_ = v_j_1937_;
goto v___jp_1951_;
}
else
{
uint64_t v___x_1961_; 
v___x_1961_ = l___private_Knuth_0__Crystal_KnuthCycles_incMod64(v_m_1934_, v_j_1937_);
v___y_1952_ = v___y_1959_;
v___y_1953_ = v___x_1961_;
goto v___jp_1951_;
}
}
}
}
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_addMod64
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64IsOdd
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_u64Eq
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_lStarPerm64
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_routePerm64
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_pick3
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_permDir64
#undef TRISM_Q_l___private_Knuth_0__Crystal_KnuthCycles_incMod64
#undef TRISM_Q_l_Crystal_KnuthCycles_torusStep64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

/* ==================== Part 1: Exhaustive m = 2 Refutation ((3!)^8 = 1,679,616) ==================== */

static const uint8_t PERM_TABLE[6][3] = {
    {0u, 1u, 2u}, {0u, 2u, 1u}, {1u, 0u, 2u},
    {1u, 2u, 0u}, {2u, 0u, 1u}, {2u, 1u, 0u}
};

/* Part 0: the table must list every permutation of {0,1,2} exactly once (|S_3| = 6). */
static int perm_table_is_s3(void) {
    for (uint32_t r = 0u; r < 6u; ++r) {
        uint32_t mask = 0u;
        for (uint32_t c = 0u; c < 3u; ++c) {
            if (PERM_TABLE[r][c] > 2u) return 0;
            mask |= (1u << PERM_TABLE[r][c]);
        }
        if (mask != 7u) return 0;
        for (uint32_t q = 0u; q < r; ++q) {
            if (PERM_TABLE[q][0] == PERM_TABLE[r][0] &&
                PERM_TABLE[q][1] == PERM_TABLE[r][1] &&
                PERM_TABLE[q][2] == PERM_TABLE[r][2]) return 0;
        }
    }
    return 1;
}

static int m2_colour_is_8cycle(const uint8_t perm_at[8], uint32_t c) {
    uint32_t cur = 0u;
    uint32_t visited = 0u;
    for (uint32_t step = 0u; step < 8u; ++step) {
        uint32_t axis;
        if ((visited & (1u << cur)) != 0u) return 0;
        visited |= (1u << cur);
        axis = PERM_TABLE[perm_at[cur]][c];
        cur ^= (1u << axis);
    }
    return (cur == 0u && visited == 0xFFu) ? 1 : 0;
}

static int certify_m2_impossible(uint32_t *tested_out) {
    uint8_t digits[8] = {0u, 0u, 0u, 0u, 0u, 0u, 0u, 0u};
    uint32_t total = 0u;
    uint32_t valid = 0u;

    for (;;) {
        total++;
        if (m2_colour_is_8cycle(digits, 0u) &&
            m2_colour_is_8cycle(digits, 1u) &&
            m2_colour_is_8cycle(digits, 2u)) {
            valid++;
        }
        {
            int pos = 0;
            while (pos < 8) {
                digits[pos] = (uint8_t)(digits[pos] + 1u);
                if (digits[pos] < 6u) break;
                digits[pos] = 0u;
                pos++;
            }
            if (pos == 8) break;
        }
    }
    *tested_out = total;
    return (total == 1679616u && valid == 0u) ? 1 : 0;
}

/* ==================== Part 2: Full Arc-Partition & Single-Orbit Hamiltonian Check ==================== */

static int certify_local_arc_partition(uint64_t m) {
    for (uint64_t i = 0ULL; i < m; ++i) {
        uint64_t ni = (i + 1ULL == m) ? 0ULL : (i + 1ULL);
        if (l___private_Knuth_0__Crystal_KnuthCycles_incMod64(m, i) != ni) return 0;
        for (uint64_t j = 0ULL; j < m; ++j) {
            uint64_t nj = (j + 1ULL == m) ? 0ULL : (j + 1ULL);
            for (uint64_t k = 0ULL; k < m; ++k) {
                uint64_t nk = (k + 1ULL == m) ? 0ULL : (k + 1ULL);
                uint64_t exp_i = (ni << 40u) + (j << 20u) + k;
                uint64_t exp_j = (i << 40u) + (nj << 20u) + k;
                uint64_t exp_k = (i << 40u) + (j << 20u) + nk;
                uint32_t axis_mask = 0u;
                for (uint64_t c = 0ULL; c < 3ULL; ++c) {
                    uint64_t nxt = l_Crystal_KnuthCycles_torusStep64(m, c, i, j, k);
                    if (nxt == exp_i) axis_mask |= 1u;
                    else if (nxt == exp_j) axis_mask |= 2u;
                    else if (nxt == exp_k) axis_mask |= 4u;
                    else return 0;
                }
                if (axis_mask != 7u) return 0;
            }
        }
    }
    return 1;
}

static int certify_single_orbit_cycles(uint64_t m) {
    uint64_t n_verts;
    uint8_t *seen;
    if (m < 3ULL || m > 512ULL) return 0;
    n_verts = m * m * m;
    seen = (uint8_t *)malloc((size_t)n_verts);
    if (!seen) return 0;

    for (uint64_t c = 0ULL; c < 3ULL; ++c) {
        uint64_t ci = 0ULL, cj = 0ULL, ck = 0ULL;
        for (uint64_t u = 0ULL; u < n_verts; ++u) seen[u] = 0u;
        for (uint64_t step = 0ULL; step < n_verts; ++step) {
            uint64_t idx = (ci * m + cj) * m + ck;
            uint64_t packed;
            if (seen[idx] != 0u) {
                free(seen);
                return 0;
            }
            seen[idx] = 1u;
            packed = l_Crystal_KnuthCycles_torusStep64(m, c, ci, cj, ck);
            ci = (packed >> 40u) & 0xFFFFFULL;
            cj = (packed >> 20u) & 0xFFFFFULL;
            ck = packed & 0xFFFFFULL;
            if (ci >= m || cj >= m || ck >= m) {
                free(seen);
                return 0;
            }
        }
        if (ci != 0ULL || cj != 0ULL || ck != 0ULL) {
            free(seen);
            return 0;
        }
    }
    free(seen);
    return 1;
}

static int certify_modulus(uint64_t m) {
    if (!certify_local_arc_partition(m)) return 0;
    if (!certify_single_orbit_cycles(m)) return 0;
    return 1;
}

/* Strict decimal parser for the command line: digits only, value in 3..512. */
static int parse_modulus(const char *s, uint64_t *out) {
    uint64_t v = 0ULL;
    size_t n = 0u;
    if (s == NULL || s[0] == '\0') return 0;
    for (; s[n] != '\0'; ++n) {
        unsigned digit;
        if (s[n] < '0' || s[n] > '9') return 0;
        digit = (unsigned)(s[n] - '0');
        v = v * 10u + digit;
        if (v > 512u) return 0;
    }
    if (v < 3ULL) return 0;
    *out = v;
    return 1;
}

int main(int argc, char **argv) {
    static const uint64_t DEFAULT_MODULI[13] = {
        3ULL, 4ULL, 5ULL, 6ULL, 7ULL, 8ULL, 9ULL, 10ULL, 11ULL, 12ULL, 16ULL, 24ULL, 32ULL
    };
    uint32_t m2_tested = 0u;
    uint64_t total_arcs = 0ULL;

    printf("=== Pure-Integer ISO C99 Certifier: Knuth Directed 3D Torus Cycles ===\n");
    if (!perm_table_is_s3()) {
        fprintf(stderr, "FAIL: permutation table is not the full symmetric group S_3!\n");
        return 1;
    }
    printf("[PASS] Part 0 (Permutation Table): 6 pairwise distinct permutations of {0,1,2} = all of S_3.\n");
    if (!certify_m2_impossible(&m2_tested)) {
        fprintf(stderr, "FAIL: m = 2 exhaustive refutation check failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (m = 2 Exhaustive Impossibility): %u / 1,679,616 colourings checked, 0 valid decompositions.\n",
           m2_tested);

    for (size_t idx = 0u; idx < 13u; ++idx) {
        uint64_t m = DEFAULT_MODULI[idx];
        if (!certify_modulus(m)) {
            fprintf(stderr, "FAIL: Hamiltonian decomposition failed for m = %llu\n",
                    (unsigned long long)m);
            return 1;
        }
        total_arcs += 3ULL * m * m * m;
    }
    printf("[PASS] Part 2 (Division-Free Lean 4.36.0 Router): odd & even m in {3..12, 16, 24, 32} certified (%llu directed arcs partitioned into single-orbit m^3 cycles).\n",
           (unsigned long long)total_arcs);

    for (int a = 1; a < argc; ++a) {
        uint64_t m = 0ULL;
        if (!parse_modulus(argv[a], &m)) {
            fprintf(stderr, "FAIL: CLI modulus \"%s\" is not a decimal integer in 3..512\n", argv[a]);
            return 1;
        }
        if (!certify_modulus(m)) {
            fprintf(stderr, "FAIL: Hamiltonian decomposition failed for CLI modulus m = %llu\n",
                    (unsigned long long)m);
            return 1;
        }
        printf("[PASS] CLI Custom Modulus m = %llu (%s): 3 x %llu-vertex directed Hamiltonian cycles verified.\n",
               (unsigned long long)m, (m & 1ULL) ? "odd" : "even", (unsigned long long)(m * m * m));
    }
    return 0;
}
