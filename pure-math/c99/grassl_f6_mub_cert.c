/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * grassl_f6_mub_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slice
 *                         (Grassl's F_6 = F_2 x F_3 MUB-6 Core)
 *
 * Companion to the zero-axiom Lean 4.36.0 proof `pure-math/proof/GrasslF6MubCore.lean` (0 imports).
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror -Wconversion -Wsign-conversion).
 * ZERO floating-point types (no float/double), ZERO math.h, ZERO dynamic heap allocation (no malloc/free),
 * ZERO mutable file-scope state.
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Certifies four coupled algebraic & word-level facts for MUBs in dimension 6:
 *   Part 1 (Exact Ring Z[mu, i] / (mu^4 - 12, i^2 + 1), CRT Equivalence, & M2 3-MUB Sharpness):
 *     - Certifies symH(1) = F_2 (x) F_3 and standard 6-point Fourier matrix DFT_6 satisfy H * H^* = 6 * I_6
 *       with |H_{r,c}|^2 = 1, and exact CRT permutation identity DFT_6[r,c] = symH(1)[sr[r], sc[c]].
 *     - Certifies constructive M2 3-MUB witnesses {I_6, symH(1), isoK} and {I_6, DFT_6, dftIsoK}.
 *   Part 2 (Exact 48-Root Variety in Z[mu, i]^6):
 *     - Reconstructs all 60 factorized symbols Sym60 = Rad5 x Phase12 from (repMc[rad] * zeta4Mc[ph]) / 4.
 *     - Verifies all 48 Grassl roots are pairwise distinct and mutually unbiased to both {I_6, symH(1)}
 *       and (under CRT row involution sr) {I_6, DFT_6}.
 *   Part 3 (16 Orthonormal 6-Bases & 19th-State / 4th-MUB Impossibility):
 *     - Evaluates all 48 x 48 = 2,304 exact Z[mu, i] inner products: 300 undirected orthogonality edges
 *       forming exactly 16 orthonormal 6-bases, 144 undirected unbiasedness edges, and max_ext_clique = 2 (< 6)
 *       inside the unbiased neighborhood of every root (0 surviving 3-cliques -> no 19th state & no 4th MUB).
 *   Part 4 (Lean 4.36.0 M5 64-Bit SWAR & Zero-Division Polynomial Kernel Bit-Exact Parity):
 *     - Verifies 2,304 / 2,304 bit-exact agreement of all 8 unpacked biased SWAR limbs between the exact
 *       ring, an independent C99 oracle, and the embedded unmodified `lean -c` kernels
 *       `l_GrasslF6Mub_grasslInnerRe64`, `l_GrasslF6Mub_grasslInnerIm64`, `l_GrasslF6Mub_grasslIsOrth64`
 *       and `l_GrasslF6Mub_grasslIsUnbiased64` (`grasslInnerRe64`, `grasslInnerIm64`, `grasslIsOrth64`,
 *       `grasslIsUnbiased64` in `GrasslF6MubCore.lean`).
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror grassl_f6_mub_cert.c -o grassl_f6_mub_cert
 *   ./grassl_f6_mub_cert
 */

#include <stdio.h>
#include <stdint.h>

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
#if 31 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_tagRad64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_tagRad64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_tagRad64 uint64_t l_GrasslF6Mub_tagRad64(uint64_t v_t_536_);
#if 29 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_tagPhase64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_tagPhase64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_tagPhase64 uint64_t l_GrasslF6Mub_tagPhase64(uint64_t v_t_554_);
#if 12 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_phaseDiff12__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_phaseDiff12__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_phaseDiff12__64 uint64_t l_GrasslF6Mub_phaseDiff12__64(uint64_t v_pa_571_, uint64_t v_pb_572_);
#if 4 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_iteLt64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_iteLt64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_iteLt64 uint64_t l_GrasslF6Mub_iteLt64(uint64_t v_a_584_, uint64_t v_b_585_, uint64_t v_t_586_, uint64_t v_e_587_);
#if 467 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_radPhaseRe64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_radPhaseRe64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_radPhaseRe64 uint64_t l_GrasslF6Mub_radPhaseRe64(uint64_t v_ra_599_, uint64_t v_rb_600_, uint64_t v_dp_601_);
#if 13 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_kroneckerPairRe64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_kroneckerPairRe64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_kroneckerPairRe64 uint64_t l_GrasslF6Mub_kroneckerPairRe64(uint64_t v_tx_1087_, uint64_t v_ty_1088_);
#if 23 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_grasslInnerRe64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_grasslInnerRe64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_grasslInnerRe64 uint64_t l_GrasslF6Mub_grasslInnerRe64(uint64_t v_u1_1115_, uint64_t v_u2_1116_, uint64_t v_u3_1117_, uint64_t v_u4_1118_, uint64_t v_u5_1119_, uint64_t v_w1_1120_, uint64_t v_w2_1121_, uint64_t v_w3_1122_, uint64_t v_w4_1123_, uint64_t v_w5_1124_);
#if 467 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_radPhaseIm64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_radPhaseIm64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_radPhaseIm64 uint64_t l_GrasslF6Mub_radPhaseIm64(uint64_t v_ra_843_, uint64_t v_rb_844_, uint64_t v_dp_845_);
#if 13 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_kroneckerPairIm64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_kroneckerPairIm64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_kroneckerPairIm64 uint64_t l_GrasslF6Mub_kroneckerPairIm64(uint64_t v_tx_1101_, uint64_t v_ty_1102_);
#if 23 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_grasslInnerIm64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_grasslInnerIm64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_grasslInnerIm64 uint64_t l_GrasslF6Mub_grasslInnerIm64(uint64_t v_u1_1158_, uint64_t v_u2_1159_, uint64_t v_u3_1160_, uint64_t v_u4_1161_, uint64_t v_u5_1162_, uint64_t v_w1_1163_, uint64_t v_w2_1164_, uint64_t v_w3_1165_, uint64_t v_w4_1166_, uint64_t v_w5_1167_);
#if 13 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_u64Eq1 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_u64Eq1 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_u64Eq1 uint64_t l_GrasslF6Mub_u64Eq1(uint64_t v_a_27_, uint64_t v_b_28_);
#if 13 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_grasslIsOrth64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_grasslIsOrth64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_grasslIsOrth64 uint64_t l_GrasslF6Mub_grasslIsOrth64(uint64_t v_u1_1201_, uint64_t v_u2_1202_, uint64_t v_u3_1203_, uint64_t v_u4_1204_, uint64_t v_u5_1205_, uint64_t v_w1_1206_, uint64_t v_w2_1207_, uint64_t v_w3_1208_, uint64_t v_w4_1209_, uint64_t v_w5_1210_);
#if 10 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_divStepBase64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_divStepBase64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_divStepBase64 uint64_t l_GrasslF6Mub_divStepBase64(uint64_t v_base_1239_, uint64_t v_B_1240_, uint64_t v_w_1241_, uint64_t v_q_1242_, uint64_t v_s_1243_);
#if 43 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_divB10Base64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_divB10Base64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_divB10Base64 uint64_t l_GrasslF6Mub_divB10Base64(uint64_t v_base_1260_, uint64_t v_B_1261_, uint64_t v_w_1262_);
#if 199 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_grasslUnbiasedPoly64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_grasslUnbiasedPoly64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_grasslUnbiasedPoly64 uint64_t l_GrasslF6Mub_grasslUnbiasedPoly64(uint64_t v_r0_1292_, uint64_t v_r1_1293_, uint64_t v_r2_1294_, uint64_t v_r3_1295_, uint64_t v_i0_1296_, uint64_t v_i1_1297_, uint64_t v_i2_1298_, uint64_t v_i3_1299_);
#if 59 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_GrasslF6Mub_grasslIsUnbiased64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_GrasslF6Mub_grasslIsUnbiased64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_GrasslF6Mub_grasslIsUnbiased64 uint64_t l_GrasslF6Mub_grasslIsUnbiased64(uint64_t v_u1_1417_, uint64_t v_u2_1418_, uint64_t v_u3_1419_, uint64_t v_u4_1420_, uint64_t v_u5_1421_, uint64_t v_w1_1422_, uint64_t v_w2_1423_, uint64_t v_w3_1424_, uint64_t v_w4_1425_, uint64_t v_w5_1426_);
TRISM_Q_l_GrasslF6Mub_tagRad64 uint64_t l_GrasslF6Mub_tagRad64(uint64_t v_t_536_){
_start:
{
uint64_t v___x_537_; uint8_t v___x_538_; 
v___x_537_ = 12ULL;
v___x_538_ = lean_uint64_dec_lt(v_t_536_, v___x_537_);
if (v___x_538_ == 0)
{
uint64_t v___x_539_; uint8_t v___x_540_; 
v___x_539_ = 24ULL;
v___x_540_ = lean_uint64_dec_lt(v_t_536_, v___x_539_);
if (v___x_540_ == 0)
{
uint64_t v___x_541_; uint8_t v___x_542_; 
v___x_541_ = 36ULL;
v___x_542_ = lean_uint64_dec_lt(v_t_536_, v___x_541_);
if (v___x_542_ == 0)
{
uint64_t v___x_543_; uint8_t v___x_544_; 
v___x_543_ = 48ULL;
v___x_544_ = lean_uint64_dec_lt(v_t_536_, v___x_543_);
if (v___x_544_ == 0)
{
uint64_t v___x_545_; 
v___x_545_ = 4ULL;
return v___x_545_;
}
else
{
uint64_t v___x_546_; 
v___x_546_ = 3ULL;
return v___x_546_;
}
}
else
{
uint64_t v___x_547_; 
v___x_547_ = 2ULL;
return v___x_547_;
}
}
else
{
uint64_t v___x_548_; 
v___x_548_ = 1ULL;
return v___x_548_;
}
}
else
{
uint64_t v___x_549_; 
v___x_549_ = 0ULL;
return v___x_549_;
}
}
}
TRISM_Q_l_GrasslF6Mub_tagPhase64 uint64_t l_GrasslF6Mub_tagPhase64(uint64_t v_t_554_){
_start:
{
uint64_t v___x_555_; uint8_t v___x_556_; 
v___x_555_ = 12ULL;
v___x_556_ = lean_uint64_dec_lt(v_t_554_, v___x_555_);
if (v___x_556_ == 0)
{
uint64_t v___x_557_; uint8_t v___x_558_; 
v___x_557_ = 24ULL;
v___x_558_ = lean_uint64_dec_lt(v_t_554_, v___x_557_);
if (v___x_558_ == 0)
{
uint64_t v___x_559_; uint8_t v___x_560_; 
v___x_559_ = 36ULL;
v___x_560_ = lean_uint64_dec_lt(v_t_554_, v___x_559_);
if (v___x_560_ == 0)
{
uint64_t v___x_561_; uint8_t v___x_562_; 
v___x_561_ = 48ULL;
v___x_562_ = lean_uint64_dec_lt(v_t_554_, v___x_561_);
if (v___x_562_ == 0)
{
uint64_t v___x_563_; 
v___x_563_ = lean_uint64_sub(v_t_554_, v___x_561_);
return v___x_563_;
}
else
{
uint64_t v___x_564_; 
v___x_564_ = lean_uint64_sub(v_t_554_, v___x_559_);
return v___x_564_;
}
}
else
{
uint64_t v___x_565_; 
v___x_565_ = lean_uint64_sub(v_t_554_, v___x_557_);
return v___x_565_;
}
}
else
{
uint64_t v___x_566_; 
v___x_566_ = lean_uint64_sub(v_t_554_, v___x_555_);
return v___x_566_;
}
}
else
{
return v_t_554_;
}
}
}
TRISM_Q_l_GrasslF6Mub_phaseDiff12__64 uint64_t l_GrasslF6Mub_phaseDiff12__64(uint64_t v_pa_571_, uint64_t v_pb_572_){
_start:
{
uint8_t v___x_573_; 
v___x_573_ = lean_uint64_dec_le(v_pa_571_, v_pb_572_);
if (v___x_573_ == 0)
{
uint64_t v___x_574_; uint64_t v___x_575_; uint64_t v___x_576_; 
v___x_574_ = 12ULL;
v___x_575_ = lean_uint64_add(v_pb_572_, v___x_574_);
v___x_576_ = lean_uint64_sub(v___x_575_, v_pa_571_);
return v___x_576_;
}
else
{
uint64_t v___x_577_; 
v___x_577_ = lean_uint64_sub(v_pb_572_, v_pa_571_);
return v___x_577_;
}
}
}
TRISM_Q_l_GrasslF6Mub_iteLt64 uint64_t l_GrasslF6Mub_iteLt64(uint64_t v_a_584_, uint64_t v_b_585_, uint64_t v_t_586_, uint64_t v_e_587_){
_start:
{
uint8_t v___x_588_; 
v___x_588_ = lean_uint64_dec_lt(v_a_584_, v_b_585_);
if (v___x_588_ == 0)
{
return v_e_587_;
}
else
{
return v_t_586_;
}
}
}
TRISM_Q_l_GrasslF6Mub_radPhaseRe64 uint64_t l_GrasslF6Mub_radPhaseRe64(uint64_t v_ra_599_, uint64_t v_rb_600_, uint64_t v_dp_601_){
_start:
{
uint64_t v___x_602_; uint64_t v___x_603_; uint64_t v___x_604_; uint64_t v___x_605_; uint64_t v___x_606_; uint64_t v___x_607_; uint64_t v___x_608_; uint64_t v___x_609_; uint64_t v___x_610_; uint64_t v___x_611_; uint64_t v___x_612_; uint64_t v___x_613_; uint64_t v___x_614_; uint64_t v___x_615_; uint64_t v___x_616_; uint64_t v___x_617_; uint64_t v___x_618_; uint64_t v___x_619_; uint64_t v___x_620_; uint64_t v___x_621_; uint64_t v___x_622_; uint64_t v___x_623_; uint64_t v___x_624_; uint64_t v___x_625_; uint64_t v___x_626_; uint64_t v___x_627_; uint64_t v___x_628_; uint64_t v___x_629_; uint64_t v___x_630_; uint64_t v___x_631_; uint64_t v___x_632_; uint64_t v___x_633_; uint64_t v___x_634_; uint64_t v___x_635_; uint64_t v___x_636_; uint64_t v___x_637_; uint64_t v___x_638_; uint64_t v___x_639_; uint64_t v___x_640_; uint64_t v___x_641_; uint64_t v___x_642_; uint64_t v___x_643_; uint64_t v___x_644_; uint64_t v___x_645_; uint64_t v___x_646_; uint64_t v___x_647_; uint64_t v___x_648_; uint64_t v___x_649_; uint64_t v___x_650_; uint64_t v___x_651_; uint64_t v___x_652_; uint64_t v___x_653_; uint64_t v___x_654_; uint64_t v___x_655_; uint64_t v___x_656_; uint64_t v___x_657_; uint64_t v___x_658_; uint64_t v___x_659_; uint64_t v___x_660_; uint64_t v___x_661_; uint64_t v___x_662_; uint64_t v___x_663_; uint64_t v___x_664_; uint64_t v___x_665_; uint64_t v___x_666_; uint64_t v___x_667_; uint64_t v___x_668_; uint64_t v___x_669_; uint64_t v___x_670_; uint64_t v___x_671_; uint64_t v___x_672_; uint64_t v___x_673_; uint64_t v___x_674_; uint64_t v___x_675_; uint64_t v___x_676_; uint64_t v___x_677_; uint64_t v___x_678_; uint64_t v___x_679_; uint64_t v___x_680_; uint64_t v___x_681_; uint64_t v___x_682_; uint64_t v___x_683_; uint64_t v___x_684_; uint64_t v___x_685_; uint64_t v___x_686_; uint64_t v___x_687_; uint64_t v___x_688_; uint64_t v___x_689_; uint64_t v___x_690_; uint64_t v___x_691_; uint64_t v___x_692_; uint64_t v___x_693_; uint64_t v___x_694_; uint64_t v___x_695_; uint64_t v___x_696_; uint64_t v___x_697_; uint64_t v___x_698_; uint64_t v___x_699_; uint64_t v___x_700_; uint64_t v___x_701_; uint64_t v___x_702_; uint64_t v___x_703_; uint64_t v___x_704_; uint64_t v___x_705_; uint64_t v___x_706_; uint64_t v___x_707_; uint64_t v___x_708_; uint64_t v___x_709_; uint64_t v___x_710_; uint64_t v___x_711_; uint64_t v___x_712_; uint64_t v___x_713_; uint64_t v___x_714_; uint64_t v___x_715_; uint64_t v___x_716_; uint64_t v___x_717_; uint64_t v___x_718_; uint64_t v___x_719_; uint64_t v___x_720_; uint64_t v___x_721_; uint64_t v___x_722_; uint64_t v___x_723_; uint64_t v___x_724_; uint64_t v___x_725_; uint64_t v___x_726_; uint64_t v___x_727_; uint64_t v___x_728_; uint64_t v___x_729_; uint64_t v___x_730_; uint64_t v___x_731_; uint64_t v___x_732_; uint64_t v___x_733_; uint64_t v___x_734_; uint64_t v___x_735_; uint64_t v___x_736_; uint64_t v___x_737_; uint64_t v___x_738_; uint64_t v___x_739_; uint64_t v___x_740_; uint64_t v___x_741_; uint64_t v___x_742_; uint64_t v___x_743_; uint64_t v___x_744_; uint64_t v___x_745_; uint64_t v___x_746_; uint64_t v___x_747_; uint64_t v___x_748_; uint64_t v___x_749_; uint64_t v___x_750_; uint64_t v___x_751_; uint64_t v___x_752_; uint64_t v___x_753_; uint64_t v___x_754_; uint64_t v___x_755_; uint64_t v___x_756_; uint64_t v___x_757_; uint64_t v___x_758_; uint64_t v___x_759_; uint64_t v___x_760_; uint64_t v___x_761_; uint64_t v___x_762_; uint64_t v___x_763_; uint64_t v___x_764_; uint64_t v___x_765_; uint64_t v___x_766_; uint64_t v___x_767_; uint64_t v___x_768_; uint64_t v___x_769_; uint64_t v___x_770_; uint64_t v___x_771_; uint64_t v___x_772_; uint64_t v___x_773_; uint64_t v___x_774_; uint64_t v___x_775_; uint64_t v___x_776_; uint64_t v___x_777_; uint64_t v___x_778_; uint64_t v___x_779_; uint64_t v___x_780_; uint64_t v___x_781_; uint64_t v___x_782_; uint64_t v___x_783_; uint64_t v___x_784_; uint64_t v___x_785_; uint64_t v___x_786_; uint64_t v___x_787_; uint64_t v___x_788_; uint64_t v___x_789_; uint64_t v___x_790_; uint64_t v___x_791_; uint64_t v___x_792_; uint64_t v___x_793_; uint64_t v___x_794_; uint64_t v___x_795_; uint64_t v___x_796_; uint64_t v___x_797_; uint64_t v___x_798_; uint64_t v___x_799_; uint64_t v___x_800_; uint64_t v___x_801_; uint64_t v___x_802_; uint64_t v___x_803_; uint64_t v___x_804_; uint64_t v___x_805_; uint64_t v___x_806_; uint64_t v___x_807_; uint64_t v___x_808_; uint64_t v___x_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v___x_812_; uint64_t v___x_813_; uint64_t v___x_814_; uint64_t v___x_815_; uint64_t v___x_816_; uint64_t v___x_817_; uint64_t v___x_818_; uint64_t v___x_819_; uint64_t v___x_820_; uint64_t v___x_821_; uint64_t v___x_822_; uint64_t v___x_823_; uint64_t v___x_824_; uint64_t v___x_825_; uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v___x_828_; uint64_t v___x_829_; uint64_t v___x_830_; uint64_t v___x_831_; uint64_t v___x_832_; uint64_t v___x_833_; uint64_t v___x_834_; 
v___x_602_ = 2ULL;
v___x_603_ = 1ULL;
v___x_604_ = 6ULL;
v___x_605_ = 3ULL;
v___x_606_ = 18014673391583304ULL;
v___x_607_ = 18014681981517888ULL;
v___x_608_ = 18014673391583300ULL;
v___x_609_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_607_, v___x_608_);
v___x_610_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_606_, v___x_609_);
v___x_611_ = 4ULL;
v___x_612_ = 18014673391583296ULL;
v___x_613_ = 5ULL;
v___x_614_ = 18014673391583292ULL;
v___x_615_ = 18014664801648704ULL;
v___x_616_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_614_, v___x_615_);
v___x_617_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_612_, v___x_616_);
v___x_618_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_610_, v___x_617_);
v___x_619_ = 9ULL;
v___x_620_ = 7ULL;
v___x_621_ = 18014673391583288ULL;
v___x_622_ = 8ULL;
v___x_623_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_615_, v___x_614_);
v___x_624_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_621_, v___x_623_);
v___x_625_ = 10ULL;
v___x_626_ = 11ULL;
v___x_627_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_608_, v___x_607_);
v___x_628_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_612_, v___x_627_);
v___x_629_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_624_, v___x_628_);
v___x_630_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_618_, v___x_629_);
v___x_631_ = 18014677686419514ULL;
v___x_632_ = 18014664801648708ULL;
v___x_633_ = 18014677686681658ULL;
v___x_634_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_632_, v___x_633_);
v___x_635_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_631_, v___x_634_);
v___x_636_ = 18296144073326658ULL;
v___x_637_ = 18014673391845440ULL;
v___x_638_ = 18296152663261246ULL;
v___x_639_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_637_, v___x_638_);
v___x_640_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_636_, v___x_639_);
v___x_641_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_635_, v___x_640_);
v___x_642_ = 18014669096747078ULL;
v___x_643_ = 18014681981517884ULL;
v___x_644_ = 18014669096484934ULL;
v___x_645_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_643_, v___x_644_);
v___x_646_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_642_, v___x_645_);
v___x_647_ = 17733202709839934ULL;
v___x_648_ = 18014673391321152ULL;
v___x_649_ = 17733194119905346ULL;
v___x_650_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_648_, v___x_649_);
v___x_651_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_647_, v___x_650_);
v___x_652_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_646_, v___x_651_);
v___x_653_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_641_, v___x_652_);
v___x_654_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_603_, v___x_630_, v___x_653_);
v___x_655_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_649_, v___x_648_);
v___x_656_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_631_, v___x_655_);
v___x_657_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_644_, v___x_643_);
v___x_658_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_647_, v___x_657_);
v___x_659_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_656_, v___x_658_);
v___x_660_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_638_, v___x_637_);
v___x_661_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_642_, v___x_660_);
v___x_662_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_633_, v___x_632_);
v___x_663_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_636_, v___x_662_);
v___x_664_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_661_, v___x_663_);
v___x_665_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_659_, v___x_664_);
v___x_666_ = 18296156957835324ULL;
v___x_667_ = 17733189825069132ULL;
v___x_668_ = 18014690571452472ULL;
v___x_669_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_667_, v___x_668_);
v___x_670_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_666_, v___x_669_);
v___x_671_ = 18296139778228300ULL;
v___x_672_ = 17733207005200444ULL;
v___x_673_ = 18577623344742464ULL;
v___x_674_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_672_, v___x_673_);
v___x_675_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_671_, v___x_674_);
v___x_676_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_670_, v___x_675_);
v___x_677_ = 17733189825331268ULL;
v___x_678_ = 18296156958097460ULL;
v___x_679_ = 18014656211714120ULL;
v___x_680_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_678_, v___x_679_);
v___x_681_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_677_, v___x_680_);
v___x_682_ = 17733207004938292ULL;
v___x_683_ = 18296139777966148ULL;
v___x_684_ = 17451723438424128ULL;
v___x_685_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_683_, v___x_684_);
v___x_686_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_682_, v___x_685_);
v___x_687_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_681_, v___x_686_);
v___x_688_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_676_, v___x_687_);
v___x_689_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_684_, v___x_683_);
v___x_690_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_666_, v___x_689_);
v___x_691_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_679_, v___x_678_);
v___x_692_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_682_, v___x_691_);
v___x_693_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_690_, v___x_692_);
v___x_694_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_673_, v___x_672_);
v___x_695_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_677_, v___x_694_);
v___x_696_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_668_, v___x_667_);
v___x_697_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_671_, v___x_696_);
v___x_698_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_695_, v___x_697_);
v___x_699_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_693_, v___x_698_);
v___x_700_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_611_, v___x_688_, v___x_699_);
v___x_701_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_605_, v___x_665_, v___x_700_);
v___x_702_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_602_, v___x_654_, v___x_701_);
v___x_703_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_603_, v___x_665_, v___x_630_);
v___x_704_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_673_, v___x_672_);
v___x_705_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_677_, v___x_704_);
v___x_706_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_668_, v___x_667_);
v___x_707_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_671_, v___x_706_);
v___x_708_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_705_, v___x_707_);
v___x_709_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_684_, v___x_683_);
v___x_710_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_666_, v___x_709_);
v___x_711_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_679_, v___x_678_);
v___x_712_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_682_, v___x_711_);
v___x_713_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_710_, v___x_712_);
v___x_714_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_708_, v___x_713_);
v___x_715_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_643_, v___x_644_);
v___x_716_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_642_, v___x_715_);
v___x_717_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_648_, v___x_649_);
v___x_718_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_647_, v___x_717_);
v___x_719_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_716_, v___x_718_);
v___x_720_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_632_, v___x_633_);
v___x_721_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_631_, v___x_720_);
v___x_722_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_637_, v___x_638_);
v___x_723_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_636_, v___x_722_);
v___x_724_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_721_, v___x_723_);
v___x_725_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_719_, v___x_724_);
v___x_726_ = 16888773485527104ULL;
v___x_727_ = 18859085436026958ULL;
v___x_728_ = 17451753503326254ULL;
v___x_729_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_727_, v___x_728_);
v___x_730_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_726_, v___x_729_);
v___x_731_ = 18014647621779548ULL;
v___x_732_ = 18577653409382446ULL;
v___x_733_ = 17170235577335886ULL;
v___x_734_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_732_, v___x_733_);
v___x_735_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_731_, v___x_734_);
v___x_736_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_730_, v___x_735_);
v___x_737_ = 19140573297639488ULL;
v___x_738_ = 17170261347139634ULL;
v___x_739_ = 18577593279840338ULL;
v___x_740_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_738_, v___x_739_);
v___x_741_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_737_, v___x_740_);
v___x_742_ = 18014699161387044ULL;
v___x_743_ = 17451693373784146ULL;
v___x_744_ = 18859111205830706ULL;
v___x_745_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_743_, v___x_744_);
v___x_746_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_742_, v___x_745_);
v___x_747_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_741_, v___x_746_);
v___x_748_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_736_, v___x_747_);
v___x_749_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_611_, v___x_725_, v___x_748_);
v___x_750_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_605_, v___x_714_, v___x_749_);
v___x_751_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_602_, v___x_703_, v___x_750_);
v___x_752_ = l_GrasslF6Mub_iteLt64(v_ra_599_, v___x_603_, v___x_702_, v___x_751_);
v___x_753_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_678_, v___x_679_);
v___x_754_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_677_, v___x_753_);
v___x_755_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_683_, v___x_684_);
v___x_756_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_682_, v___x_755_);
v___x_757_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_754_, v___x_756_);
v___x_758_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_667_, v___x_668_);
v___x_759_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_666_, v___x_758_);
v___x_760_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_672_, v___x_673_);
v___x_761_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_671_, v___x_760_);
v___x_762_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_759_, v___x_761_);
v___x_763_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_757_, v___x_762_);
v___x_764_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_603_, v___x_653_, v___x_763_);
v___x_765_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_744_, v___x_743_);
v___x_766_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_726_, v___x_765_);
v___x_767_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_739_, v___x_738_);
v___x_768_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_742_, v___x_767_);
v___x_769_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_766_, v___x_768_);
v___x_770_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_733_, v___x_732_);
v___x_771_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_737_, v___x_770_);
v___x_772_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_728_, v___x_727_);
v___x_773_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_731_, v___x_772_);
v___x_774_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_771_, v___x_773_);
v___x_775_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_769_, v___x_774_);
v___x_776_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_638_, v___x_637_);
v___x_777_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_642_, v___x_776_);
v___x_778_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_633_, v___x_632_);
v___x_779_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_636_, v___x_778_);
v___x_780_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_777_, v___x_779_);
v___x_781_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_649_, v___x_648_);
v___x_782_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_631_, v___x_781_);
v___x_783_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_644_, v___x_643_);
v___x_784_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_647_, v___x_783_);
v___x_785_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_782_, v___x_784_);
v___x_786_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_780_, v___x_785_);
v___x_787_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_611_, v___x_775_, v___x_786_);
v___x_788_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_605_, v___x_630_, v___x_787_);
v___x_789_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_602_, v___x_764_, v___x_788_);
v___x_790_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_603_, v___x_699_, v___x_786_);
v___x_791_ = 15762907939209252ULL;
v___x_792_ = 19140513167835248ULL;
v___x_793_ = 18014742111059976ULL;
v___x_794_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_792_, v___x_793_);
v___x_795_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_791_, v___x_794_);
v___x_796_ = 16888713356247152ULL;
v___x_797_ = 20266507563434020ULL;
v___x_798_ = 15762873579995200ULL;
v___x_799_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_797_, v___x_798_);
v___x_800_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_796_, v___x_799_);
v___x_801_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_795_, v___x_800_);
v___x_802_ = 20266438843957340ULL;
v___x_803_ = 16888833615331344ULL;
v___x_804_ = 18014604672106616ULL;
v___x_805_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_803_, v___x_804_);
v___x_806_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_802_, v___x_805_);
v___x_807_ = 19140633426919440ULL;
v___x_808_ = 15762839219732572ULL;
v___x_809_ = 20266473203171392ULL;
v___x_810_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_808_, v___x_809_);
v___x_811_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_807_, v___x_810_);
v___x_812_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_806_, v___x_811_);
v___x_813_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_801_, v___x_812_);
v___x_814_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_611_, v___x_630_, v___x_813_);
v___x_815_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_605_, v___x_748_, v___x_814_);
v___x_816_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_602_, v___x_790_, v___x_815_);
v___x_817_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_603_, v___x_688_, v___x_775_);
v___x_818_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_602_, v___x_809_, v___x_808_);
v___x_819_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_603_, v___x_791_, v___x_818_);
v___x_820_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_613_, v___x_804_, v___x_803_);
v___x_821_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_611_, v___x_807_, v___x_820_);
v___x_822_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_605_, v___x_819_, v___x_821_);
v___x_823_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_622_, v___x_798_, v___x_797_);
v___x_824_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_620_, v___x_802_, v___x_823_);
v___x_825_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_626_, v___x_793_, v___x_792_);
v___x_826_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_625_, v___x_796_, v___x_825_);
v___x_827_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_619_, v___x_824_, v___x_826_);
v___x_828_ = l_GrasslF6Mub_iteLt64(v_dp_601_, v___x_604_, v___x_822_, v___x_827_);
v___x_829_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_611_, v___x_828_, v___x_630_);
v___x_830_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_605_, v___x_725_, v___x_829_);
v___x_831_ = l_GrasslF6Mub_iteLt64(v_rb_600_, v___x_602_, v___x_817_, v___x_830_);
v___x_832_ = l_GrasslF6Mub_iteLt64(v_ra_599_, v___x_611_, v___x_816_, v___x_831_);
v___x_833_ = l_GrasslF6Mub_iteLt64(v_ra_599_, v___x_605_, v___x_789_, v___x_832_);
v___x_834_ = l_GrasslF6Mub_iteLt64(v_ra_599_, v___x_602_, v___x_752_, v___x_833_);
return v___x_834_;
}
}
TRISM_Q_l_GrasslF6Mub_kroneckerPairRe64 uint64_t l_GrasslF6Mub_kroneckerPairRe64(uint64_t v_tx_1087_, uint64_t v_ty_1088_){
_start:
{
uint64_t v___x_1089_; uint64_t v___x_1090_; uint64_t v___x_1091_; uint64_t v___x_1092_; uint64_t v___x_1093_; uint64_t v___x_1094_; 
v___x_1089_ = l_GrasslF6Mub_tagRad64(v_tx_1087_);
v___x_1090_ = l_GrasslF6Mub_tagRad64(v_ty_1088_);
v___x_1091_ = l_GrasslF6Mub_tagPhase64(v_tx_1087_);
v___x_1092_ = l_GrasslF6Mub_tagPhase64(v_ty_1088_);
v___x_1093_ = l_GrasslF6Mub_phaseDiff12__64(v___x_1091_, v___x_1092_);
v___x_1094_ = l_GrasslF6Mub_radPhaseRe64(v___x_1089_, v___x_1090_, v___x_1093_);
return v___x_1094_;
}
}
TRISM_Q_l_GrasslF6Mub_grasslInnerRe64 uint64_t l_GrasslF6Mub_grasslInnerRe64(uint64_t v_u1_1115_, uint64_t v_u2_1116_, uint64_t v_u3_1117_, uint64_t v_u4_1118_, uint64_t v_u5_1119_, uint64_t v_w1_1120_, uint64_t v_w2_1121_, uint64_t v_w3_1122_, uint64_t v_w4_1123_, uint64_t v_w5_1124_){
_start:
{
uint64_t v___x_1125_; uint64_t v___x_1126_; uint64_t v___x_1127_; uint64_t v___x_1128_; uint64_t v___x_1129_; uint64_t v___x_1130_; uint64_t v___x_1131_; uint64_t v___x_1132_; uint64_t v___x_1133_; uint64_t v___x_1134_; uint64_t v___x_1135_; 
v___x_1125_ = 18014673391583304ULL;
v___x_1126_ = l_GrasslF6Mub_kroneckerPairRe64(v_u1_1115_, v_w1_1120_);
v___x_1127_ = lean_uint64_add(v___x_1125_, v___x_1126_);
v___x_1128_ = l_GrasslF6Mub_kroneckerPairRe64(v_u2_1116_, v_w2_1121_);
v___x_1129_ = lean_uint64_add(v___x_1127_, v___x_1128_);
v___x_1130_ = l_GrasslF6Mub_kroneckerPairRe64(v_u3_1117_, v_w3_1122_);
v___x_1131_ = lean_uint64_add(v___x_1129_, v___x_1130_);
v___x_1132_ = l_GrasslF6Mub_kroneckerPairRe64(v_u4_1118_, v_w4_1123_);
v___x_1133_ = lean_uint64_add(v___x_1131_, v___x_1132_);
v___x_1134_ = l_GrasslF6Mub_kroneckerPairRe64(v_u5_1119_, v_w5_1124_);
v___x_1135_ = lean_uint64_add(v___x_1133_, v___x_1134_);
return v___x_1135_;
}
}
TRISM_Q_l_GrasslF6Mub_radPhaseIm64 uint64_t l_GrasslF6Mub_radPhaseIm64(uint64_t v_ra_843_, uint64_t v_rb_844_, uint64_t v_dp_845_){
_start:
{
uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v___x_848_; uint64_t v___x_849_; uint64_t v___x_850_; uint64_t v___x_851_; uint64_t v___x_852_; uint64_t v___x_853_; uint64_t v___x_854_; uint64_t v___x_855_; uint64_t v___x_856_; uint64_t v___x_857_; uint64_t v___x_858_; uint64_t v___x_859_; uint64_t v___x_860_; uint64_t v___x_861_; uint64_t v___x_862_; uint64_t v___x_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v___x_866_; uint64_t v___x_867_; uint64_t v___x_868_; uint64_t v___x_869_; uint64_t v___x_870_; uint64_t v___x_871_; uint64_t v___x_872_; uint64_t v___x_873_; uint64_t v___x_874_; uint64_t v___x_875_; uint64_t v___x_876_; uint64_t v___x_877_; uint64_t v___x_878_; uint64_t v___x_879_; uint64_t v___x_880_; uint64_t v___x_881_; uint64_t v___x_882_; uint64_t v___x_883_; uint64_t v___x_884_; uint64_t v___x_885_; uint64_t v___x_886_; uint64_t v___x_887_; uint64_t v___x_888_; uint64_t v___x_889_; uint64_t v___x_890_; uint64_t v___x_891_; uint64_t v___x_892_; uint64_t v___x_893_; uint64_t v___x_894_; uint64_t v___x_895_; uint64_t v___x_896_; uint64_t v___x_897_; uint64_t v___x_898_; uint64_t v___x_899_; uint64_t v___x_900_; uint64_t v___x_901_; uint64_t v___x_902_; uint64_t v___x_903_; uint64_t v___x_904_; uint64_t v___x_905_; uint64_t v___x_906_; uint64_t v___x_907_; uint64_t v___x_908_; uint64_t v___x_909_; uint64_t v___x_910_; uint64_t v___x_911_; uint64_t v___x_912_; uint64_t v___x_913_; uint64_t v___x_914_; uint64_t v___x_915_; uint64_t v___x_916_; uint64_t v___x_917_; uint64_t v___x_918_; uint64_t v___x_919_; uint64_t v___x_920_; uint64_t v___x_921_; uint64_t v___x_922_; uint64_t v___x_923_; uint64_t v___x_924_; uint64_t v___x_925_; uint64_t v___x_926_; uint64_t v___x_927_; uint64_t v___x_928_; uint64_t v___x_929_; uint64_t v___x_930_; uint64_t v___x_931_; uint64_t v___x_932_; uint64_t v___x_933_; uint64_t v___x_934_; uint64_t v___x_935_; uint64_t v___x_936_; uint64_t v___x_937_; uint64_t v___x_938_; uint64_t v___x_939_; uint64_t v___x_940_; uint64_t v___x_941_; uint64_t v___x_942_; uint64_t v___x_943_; uint64_t v___x_944_; uint64_t v___x_945_; uint64_t v___x_946_; uint64_t v___x_947_; uint64_t v___x_948_; uint64_t v___x_949_; uint64_t v___x_950_; uint64_t v___x_951_; uint64_t v___x_952_; uint64_t v___x_953_; uint64_t v___x_954_; uint64_t v___x_955_; uint64_t v___x_956_; uint64_t v___x_957_; uint64_t v___x_958_; uint64_t v___x_959_; uint64_t v___x_960_; uint64_t v___x_961_; uint64_t v___x_962_; uint64_t v___x_963_; uint64_t v___x_964_; uint64_t v___x_965_; uint64_t v___x_966_; uint64_t v___x_967_; uint64_t v___x_968_; uint64_t v___x_969_; uint64_t v___x_970_; uint64_t v___x_971_; uint64_t v___x_972_; uint64_t v___x_973_; uint64_t v___x_974_; uint64_t v___x_975_; uint64_t v___x_976_; uint64_t v___x_977_; uint64_t v___x_978_; uint64_t v___x_979_; uint64_t v___x_980_; uint64_t v___x_981_; uint64_t v___x_982_; uint64_t v___x_983_; uint64_t v___x_984_; uint64_t v___x_985_; uint64_t v___x_986_; uint64_t v___x_987_; uint64_t v___x_988_; uint64_t v___x_989_; uint64_t v___x_990_; uint64_t v___x_991_; uint64_t v___x_992_; uint64_t v___x_993_; uint64_t v___x_994_; uint64_t v___x_995_; uint64_t v___x_996_; uint64_t v___x_997_; uint64_t v___x_998_; uint64_t v___x_999_; uint64_t v___x_1000_; uint64_t v___x_1001_; uint64_t v___x_1002_; uint64_t v___x_1003_; uint64_t v___x_1004_; uint64_t v___x_1005_; uint64_t v___x_1006_; uint64_t v___x_1007_; uint64_t v___x_1008_; uint64_t v___x_1009_; uint64_t v___x_1010_; uint64_t v___x_1011_; uint64_t v___x_1012_; uint64_t v___x_1013_; uint64_t v___x_1014_; uint64_t v___x_1015_; uint64_t v___x_1016_; uint64_t v___x_1017_; uint64_t v___x_1018_; uint64_t v___x_1019_; uint64_t v___x_1020_; uint64_t v___x_1021_; uint64_t v___x_1022_; uint64_t v___x_1023_; uint64_t v___x_1024_; uint64_t v___x_1025_; uint64_t v___x_1026_; uint64_t v___x_1027_; uint64_t v___x_1028_; uint64_t v___x_1029_; uint64_t v___x_1030_; uint64_t v___x_1031_; uint64_t v___x_1032_; uint64_t v___x_1033_; uint64_t v___x_1034_; uint64_t v___x_1035_; uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; uint64_t v___x_1039_; uint64_t v___x_1040_; uint64_t v___x_1041_; uint64_t v___x_1042_; uint64_t v___x_1043_; uint64_t v___x_1044_; uint64_t v___x_1045_; uint64_t v___x_1046_; uint64_t v___x_1047_; uint64_t v___x_1048_; uint64_t v___x_1049_; uint64_t v___x_1050_; uint64_t v___x_1051_; uint64_t v___x_1052_; uint64_t v___x_1053_; uint64_t v___x_1054_; uint64_t v___x_1055_; uint64_t v___x_1056_; uint64_t v___x_1057_; uint64_t v___x_1058_; uint64_t v___x_1059_; uint64_t v___x_1060_; uint64_t v___x_1061_; uint64_t v___x_1062_; uint64_t v___x_1063_; uint64_t v___x_1064_; uint64_t v___x_1065_; uint64_t v___x_1066_; uint64_t v___x_1067_; uint64_t v___x_1068_; uint64_t v___x_1069_; uint64_t v___x_1070_; uint64_t v___x_1071_; uint64_t v___x_1072_; uint64_t v___x_1073_; uint64_t v___x_1074_; uint64_t v___x_1075_; uint64_t v___x_1076_; uint64_t v___x_1077_; uint64_t v___x_1078_; 
v___x_846_ = 2ULL;
v___x_847_ = 1ULL;
v___x_848_ = 6ULL;
v___x_849_ = 3ULL;
v___x_850_ = 18014673391583296ULL;
v___x_851_ = 18014673391583300ULL;
v___x_852_ = 18014681981517888ULL;
v___x_853_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_851_, v___x_852_);
v___x_854_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_850_, v___x_853_);
v___x_855_ = 4ULL;
v___x_856_ = 18014673391583304ULL;
v___x_857_ = 5ULL;
v___x_858_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_852_, v___x_851_);
v___x_859_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_856_, v___x_858_);
v___x_860_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_854_, v___x_859_);
v___x_861_ = 9ULL;
v___x_862_ = 7ULL;
v___x_863_ = 8ULL;
v___x_864_ = 18014673391583292ULL;
v___x_865_ = 18014664801648704ULL;
v___x_866_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_864_, v___x_865_);
v___x_867_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_850_, v___x_866_);
v___x_868_ = 10ULL;
v___x_869_ = 18014673391583288ULL;
v___x_870_ = 11ULL;
v___x_871_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_865_, v___x_864_);
v___x_872_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_869_, v___x_871_);
v___x_873_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_867_, v___x_872_);
v___x_874_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_860_, v___x_873_);
v___x_875_ = 17733202709839934ULL;
v___x_876_ = 18014673391321152ULL;
v___x_877_ = 17733194119905346ULL;
v___x_878_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_876_, v___x_877_);
v___x_879_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_875_, v___x_878_);
v___x_880_ = 18014677686419514ULL;
v___x_881_ = 18014664801648708ULL;
v___x_882_ = 18014677686681658ULL;
v___x_883_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_881_, v___x_882_);
v___x_884_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_880_, v___x_883_);
v___x_885_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_879_, v___x_884_);
v___x_886_ = 18296144073326658ULL;
v___x_887_ = 18014673391845440ULL;
v___x_888_ = 18296152663261246ULL;
v___x_889_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_887_, v___x_888_);
v___x_890_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_886_, v___x_889_);
v___x_891_ = 18014669096747078ULL;
v___x_892_ = 18014681981517884ULL;
v___x_893_ = 18014669096484934ULL;
v___x_894_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_892_, v___x_893_);
v___x_895_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_891_, v___x_894_);
v___x_896_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_890_, v___x_895_);
v___x_897_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_885_, v___x_896_);
v___x_898_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_847_, v___x_874_, v___x_897_);
v___x_899_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_882_, v___x_881_);
v___x_900_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_886_, v___x_899_);
v___x_901_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_877_, v___x_876_);
v___x_902_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_880_, v___x_901_);
v___x_903_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_900_, v___x_902_);
v___x_904_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_893_, v___x_892_);
v___x_905_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_875_, v___x_904_);
v___x_906_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_888_, v___x_887_);
v___x_907_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_891_, v___x_906_);
v___x_908_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_905_, v___x_907_);
v___x_909_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_903_, v___x_908_);
v___x_910_ = 17733207004938292ULL;
v___x_911_ = 18296139777966148ULL;
v___x_912_ = 17451723438424128ULL;
v___x_913_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_911_, v___x_912_);
v___x_914_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_910_, v___x_913_);
v___x_915_ = 18296156957835324ULL;
v___x_916_ = 17733189825069132ULL;
v___x_917_ = 18014690571452472ULL;
v___x_918_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_916_, v___x_917_);
v___x_919_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_915_, v___x_918_);
v___x_920_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_914_, v___x_919_);
v___x_921_ = 18296139778228300ULL;
v___x_922_ = 17733207005200444ULL;
v___x_923_ = 18577623344742464ULL;
v___x_924_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_922_, v___x_923_);
v___x_925_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_921_, v___x_924_);
v___x_926_ = 17733189825331268ULL;
v___x_927_ = 18296156958097460ULL;
v___x_928_ = 18014656211714120ULL;
v___x_929_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_927_, v___x_928_);
v___x_930_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_926_, v___x_929_);
v___x_931_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_925_, v___x_930_);
v___x_932_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_920_, v___x_931_);
v___x_933_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_917_, v___x_916_);
v___x_934_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_921_, v___x_933_);
v___x_935_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_912_, v___x_911_);
v___x_936_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_915_, v___x_935_);
v___x_937_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_934_, v___x_936_);
v___x_938_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_928_, v___x_927_);
v___x_939_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_910_, v___x_938_);
v___x_940_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_923_, v___x_922_);
v___x_941_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_926_, v___x_940_);
v___x_942_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_939_, v___x_941_);
v___x_943_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_937_, v___x_942_);
v___x_944_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_855_, v___x_932_, v___x_943_);
v___x_945_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_849_, v___x_909_, v___x_944_);
v___x_946_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_846_, v___x_898_, v___x_945_);
v___x_947_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_847_, v___x_909_, v___x_874_);
v___x_948_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_928_, v___x_927_);
v___x_949_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_910_, v___x_948_);
v___x_950_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_923_, v___x_922_);
v___x_951_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_926_, v___x_950_);
v___x_952_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_949_, v___x_951_);
v___x_953_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_917_, v___x_916_);
v___x_954_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_921_, v___x_953_);
v___x_955_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_912_, v___x_911_);
v___x_956_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_915_, v___x_955_);
v___x_957_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_954_, v___x_956_);
v___x_958_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_952_, v___x_957_);
v___x_959_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_887_, v___x_888_);
v___x_960_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_886_, v___x_959_);
v___x_961_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_892_, v___x_893_);
v___x_962_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_891_, v___x_961_);
v___x_963_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_960_, v___x_962_);
v___x_964_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_876_, v___x_877_);
v___x_965_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_875_, v___x_964_);
v___x_966_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_881_, v___x_882_);
v___x_967_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_880_, v___x_966_);
v___x_968_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_965_, v___x_967_);
v___x_969_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_963_, v___x_968_);
v___x_970_ = 18014699161387044ULL;
v___x_971_ = 17451693373784146ULL;
v___x_972_ = 18859111205830706ULL;
v___x_973_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_971_, v___x_972_);
v___x_974_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_970_, v___x_973_);
v___x_975_ = 16888773485527104ULL;
v___x_976_ = 18859085436026958ULL;
v___x_977_ = 17451753503326254ULL;
v___x_978_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_976_, v___x_977_);
v___x_979_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_975_, v___x_978_);
v___x_980_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_974_, v___x_979_);
v___x_981_ = 18014647621779548ULL;
v___x_982_ = 18577653409382446ULL;
v___x_983_ = 17170235577335886ULL;
v___x_984_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_982_, v___x_983_);
v___x_985_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_981_, v___x_984_);
v___x_986_ = 19140573297639488ULL;
v___x_987_ = 17170261347139634ULL;
v___x_988_ = 18577593279840338ULL;
v___x_989_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_987_, v___x_988_);
v___x_990_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_986_, v___x_989_);
v___x_991_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_985_, v___x_990_);
v___x_992_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_980_, v___x_991_);
v___x_993_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_855_, v___x_969_, v___x_992_);
v___x_994_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_849_, v___x_958_, v___x_993_);
v___x_995_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_846_, v___x_947_, v___x_994_);
v___x_996_ = l_GrasslF6Mub_iteLt64(v_ra_843_, v___x_847_, v___x_946_, v___x_995_);
v___x_997_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_922_, v___x_923_);
v___x_998_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_921_, v___x_997_);
v___x_999_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_927_, v___x_928_);
v___x_1000_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_926_, v___x_999_);
v___x_1001_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_998_, v___x_1000_);
v___x_1002_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_911_, v___x_912_);
v___x_1003_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_910_, v___x_1002_);
v___x_1004_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_916_, v___x_917_);
v___x_1005_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_915_, v___x_1004_);
v___x_1006_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_1003_, v___x_1005_);
v___x_1007_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_1001_, v___x_1006_);
v___x_1008_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_847_, v___x_897_, v___x_1007_);
v___x_1009_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_977_, v___x_976_);
v___x_1010_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_981_, v___x_1009_);
v___x_1011_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_972_, v___x_971_);
v___x_1012_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_975_, v___x_1011_);
v___x_1013_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_1010_, v___x_1012_);
v___x_1014_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_988_, v___x_987_);
v___x_1015_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_970_, v___x_1014_);
v___x_1016_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_983_, v___x_982_);
v___x_1017_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_986_, v___x_1016_);
v___x_1018_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_1015_, v___x_1017_);
v___x_1019_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_1013_, v___x_1018_);
v___x_1020_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_893_, v___x_892_);
v___x_1021_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_875_, v___x_1020_);
v___x_1022_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_888_, v___x_887_);
v___x_1023_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_891_, v___x_1022_);
v___x_1024_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_1021_, v___x_1023_);
v___x_1025_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_882_, v___x_881_);
v___x_1026_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_886_, v___x_1025_);
v___x_1027_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_877_, v___x_876_);
v___x_1028_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_880_, v___x_1027_);
v___x_1029_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_1026_, v___x_1028_);
v___x_1030_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_1024_, v___x_1029_);
v___x_1031_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_855_, v___x_1019_, v___x_1030_);
v___x_1032_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_849_, v___x_874_, v___x_1031_);
v___x_1033_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_846_, v___x_1008_, v___x_1032_);
v___x_1034_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_847_, v___x_943_, v___x_1030_);
v___x_1035_ = 19140633426919440ULL;
v___x_1036_ = 15762839219732572ULL;
v___x_1037_ = 20266473203171392ULL;
v___x_1038_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_1036_, v___x_1037_);
v___x_1039_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_1035_, v___x_1038_);
v___x_1040_ = 15762907939209252ULL;
v___x_1041_ = 19140513167835248ULL;
v___x_1042_ = 18014742111059976ULL;
v___x_1043_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_1041_, v___x_1042_);
v___x_1044_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_1040_, v___x_1043_);
v___x_1045_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_1039_, v___x_1044_);
v___x_1046_ = 16888713356247152ULL;
v___x_1047_ = 20266507563434020ULL;
v___x_1048_ = 15762873579995200ULL;
v___x_1049_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_1047_, v___x_1048_);
v___x_1050_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_1046_, v___x_1049_);
v___x_1051_ = 20266438843957340ULL;
v___x_1052_ = 16888833615331344ULL;
v___x_1053_ = 18014604672106616ULL;
v___x_1054_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_1052_, v___x_1053_);
v___x_1055_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_1051_, v___x_1054_);
v___x_1056_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_1050_, v___x_1055_);
v___x_1057_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_1045_, v___x_1056_);
v___x_1058_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_855_, v___x_874_, v___x_1057_);
v___x_1059_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_849_, v___x_992_, v___x_1058_);
v___x_1060_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_846_, v___x_1034_, v___x_1059_);
v___x_1061_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_847_, v___x_932_, v___x_1019_);
v___x_1062_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_846_, v___x_1042_, v___x_1041_);
v___x_1063_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_847_, v___x_1046_, v___x_1062_);
v___x_1064_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_857_, v___x_1037_, v___x_1036_);
v___x_1065_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_855_, v___x_1040_, v___x_1064_);
v___x_1066_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_849_, v___x_1063_, v___x_1065_);
v___x_1067_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_863_, v___x_1053_, v___x_1052_);
v___x_1068_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_862_, v___x_1035_, v___x_1067_);
v___x_1069_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_870_, v___x_1048_, v___x_1047_);
v___x_1070_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_868_, v___x_1051_, v___x_1069_);
v___x_1071_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_861_, v___x_1068_, v___x_1070_);
v___x_1072_ = l_GrasslF6Mub_iteLt64(v_dp_845_, v___x_848_, v___x_1066_, v___x_1071_);
v___x_1073_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_855_, v___x_1072_, v___x_874_);
v___x_1074_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_849_, v___x_969_, v___x_1073_);
v___x_1075_ = l_GrasslF6Mub_iteLt64(v_rb_844_, v___x_846_, v___x_1061_, v___x_1074_);
v___x_1076_ = l_GrasslF6Mub_iteLt64(v_ra_843_, v___x_855_, v___x_1060_, v___x_1075_);
v___x_1077_ = l_GrasslF6Mub_iteLt64(v_ra_843_, v___x_849_, v___x_1033_, v___x_1076_);
v___x_1078_ = l_GrasslF6Mub_iteLt64(v_ra_843_, v___x_846_, v___x_996_, v___x_1077_);
return v___x_1078_;
}
}
TRISM_Q_l_GrasslF6Mub_kroneckerPairIm64 uint64_t l_GrasslF6Mub_kroneckerPairIm64(uint64_t v_tx_1101_, uint64_t v_ty_1102_){
_start:
{
uint64_t v___x_1103_; uint64_t v___x_1104_; uint64_t v___x_1105_; uint64_t v___x_1106_; uint64_t v___x_1107_; uint64_t v___x_1108_; 
v___x_1103_ = l_GrasslF6Mub_tagRad64(v_tx_1101_);
v___x_1104_ = l_GrasslF6Mub_tagRad64(v_ty_1102_);
v___x_1105_ = l_GrasslF6Mub_tagPhase64(v_tx_1101_);
v___x_1106_ = l_GrasslF6Mub_tagPhase64(v_ty_1102_);
v___x_1107_ = l_GrasslF6Mub_phaseDiff12__64(v___x_1105_, v___x_1106_);
v___x_1108_ = l_GrasslF6Mub_radPhaseIm64(v___x_1103_, v___x_1104_, v___x_1107_);
return v___x_1108_;
}
}
TRISM_Q_l_GrasslF6Mub_grasslInnerIm64 uint64_t l_GrasslF6Mub_grasslInnerIm64(uint64_t v_u1_1158_, uint64_t v_u2_1159_, uint64_t v_u3_1160_, uint64_t v_u4_1161_, uint64_t v_u5_1162_, uint64_t v_w1_1163_, uint64_t v_w2_1164_, uint64_t v_w3_1165_, uint64_t v_w4_1166_, uint64_t v_w5_1167_){
_start:
{
uint64_t v___x_1168_; uint64_t v___x_1169_; uint64_t v___x_1170_; uint64_t v___x_1171_; uint64_t v___x_1172_; uint64_t v___x_1173_; uint64_t v___x_1174_; uint64_t v___x_1175_; uint64_t v___x_1176_; uint64_t v___x_1177_; uint64_t v___x_1178_; 
v___x_1168_ = 18014673391583296ULL;
v___x_1169_ = l_GrasslF6Mub_kroneckerPairIm64(v_u1_1158_, v_w1_1163_);
v___x_1170_ = lean_uint64_add(v___x_1168_, v___x_1169_);
v___x_1171_ = l_GrasslF6Mub_kroneckerPairIm64(v_u2_1159_, v_w2_1164_);
v___x_1172_ = lean_uint64_add(v___x_1170_, v___x_1171_);
v___x_1173_ = l_GrasslF6Mub_kroneckerPairIm64(v_u3_1160_, v_w3_1165_);
v___x_1174_ = lean_uint64_add(v___x_1172_, v___x_1173_);
v___x_1175_ = l_GrasslF6Mub_kroneckerPairIm64(v_u4_1161_, v_w4_1166_);
v___x_1176_ = lean_uint64_add(v___x_1174_, v___x_1175_);
v___x_1177_ = l_GrasslF6Mub_kroneckerPairIm64(v_u5_1162_, v_w5_1167_);
v___x_1178_ = lean_uint64_add(v___x_1176_, v___x_1177_);
return v___x_1178_;
}
}
TRISM_Q_l_GrasslF6Mub_u64Eq1 uint64_t l_GrasslF6Mub_u64Eq1(uint64_t v_a_27_, uint64_t v_b_28_){
_start:
{
uint8_t v___x_29_; 
v___x_29_ = lean_uint64_dec_le(v_a_27_, v_b_28_);
if (v___x_29_ == 0)
{
uint64_t v___x_30_; 
v___x_30_ = 0ULL;
return v___x_30_;
}
else
{
uint8_t v___x_31_; 
v___x_31_ = lean_uint64_dec_le(v_b_28_, v_a_27_);
if (v___x_31_ == 0)
{
uint64_t v___x_32_; 
v___x_32_ = 0ULL;
return v___x_32_;
}
else
{
uint64_t v___x_33_; 
v___x_33_ = 1ULL;
return v___x_33_;
}
}
}
}
TRISM_Q_l_GrasslF6Mub_grasslIsOrth64 uint64_t l_GrasslF6Mub_grasslIsOrth64(uint64_t v_u1_1201_, uint64_t v_u2_1202_, uint64_t v_u3_1203_, uint64_t v_u4_1204_, uint64_t v_u5_1205_, uint64_t v_w1_1206_, uint64_t v_w2_1207_, uint64_t v_w3_1208_, uint64_t v_w4_1209_, uint64_t v_w5_1210_){
_start:
{
uint64_t v___x_1211_; uint64_t v___x_1212_; uint64_t v___x_1213_; uint64_t v___x_1214_; uint64_t v___x_1215_; uint64_t v___x_1216_; 
v___x_1211_ = l_GrasslF6Mub_grasslInnerRe64(v_u1_1201_, v_u2_1202_, v_u3_1203_, v_u4_1204_, v_u5_1205_, v_w1_1206_, v_w2_1207_, v_w3_1208_, v_w4_1209_, v_w5_1210_);
v___x_1212_ = 108088040349499776ULL;
v___x_1213_ = l_GrasslF6Mub_u64Eq1(v___x_1211_, v___x_1212_);
v___x_1214_ = l_GrasslF6Mub_grasslInnerIm64(v_u1_1201_, v_u2_1202_, v_u3_1203_, v_u4_1204_, v_u5_1205_, v_w1_1206_, v_w2_1207_, v_w3_1208_, v_w4_1209_, v_w5_1210_);
v___x_1215_ = l_GrasslF6Mub_u64Eq1(v___x_1214_, v___x_1212_);
v___x_1216_ = lean_uint64_mul(v___x_1213_, v___x_1215_);
return v___x_1216_;
}
}
TRISM_Q_l_GrasslF6Mub_divStepBase64 uint64_t l_GrasslF6Mub_divStepBase64(uint64_t v_base_1239_, uint64_t v_B_1240_, uint64_t v_w_1241_, uint64_t v_q_1242_, uint64_t v_s_1243_){
_start:
{
uint64_t v___x_1244_; uint64_t v___x_1245_; uint64_t v___x_1246_; uint8_t v___x_1247_; 
v___x_1244_ = lean_uint64_add(v_q_1242_, v_s_1243_);
v___x_1245_ = lean_uint64_mul(v_B_1240_, v___x_1244_);
v___x_1246_ = lean_uint64_add(v_base_1239_, v___x_1245_);
v___x_1247_ = lean_uint64_dec_le(v___x_1246_, v_w_1241_);
if (v___x_1247_ == 0)
{
return v_q_1242_;
}
else
{
return v___x_1244_;
}
}
}
TRISM_Q_l_GrasslF6Mub_divB10Base64 uint64_t l_GrasslF6Mub_divB10Base64(uint64_t v_base_1260_, uint64_t v_B_1261_, uint64_t v_w_1262_){
_start:
{
uint64_t v___x_1263_; uint64_t v___x_1264_; uint64_t v_q_1265_; uint64_t v___x_1266_; uint64_t v_q_1267_; uint64_t v___x_1268_; uint64_t v_q_1269_; uint64_t v___x_1270_; uint64_t v_q_1271_; uint64_t v___x_1272_; uint64_t v_q_1273_; uint64_t v___x_1274_; uint64_t v_q_1275_; uint64_t v___x_1276_; uint64_t v_q_1277_; uint64_t v___x_1278_; uint64_t v_q_1279_; uint64_t v___x_1280_; uint64_t v_q_1281_; uint64_t v___x_1282_; uint64_t v___x_1283_; 
v___x_1263_ = 0ULL;
v___x_1264_ = 512ULL;
v_q_1265_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v___x_1263_, v___x_1264_);
v___x_1266_ = 256ULL;
v_q_1267_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1265_, v___x_1266_);
v___x_1268_ = 128ULL;
v_q_1269_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1267_, v___x_1268_);
v___x_1270_ = 64ULL;
v_q_1271_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1269_, v___x_1270_);
v___x_1272_ = 32ULL;
v_q_1273_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1271_, v___x_1272_);
v___x_1274_ = 16ULL;
v_q_1275_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1273_, v___x_1274_);
v___x_1276_ = 8ULL;
v_q_1277_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1275_, v___x_1276_);
v___x_1278_ = 4ULL;
v_q_1279_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1277_, v___x_1278_);
v___x_1280_ = 2ULL;
v_q_1281_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1279_, v___x_1280_);
v___x_1282_ = 1ULL;
v___x_1283_ = l_GrasslF6Mub_divStepBase64(v_base_1260_, v_B_1261_, v_w_1262_, v_q_1281_, v___x_1282_);
return v___x_1283_;
}
}
TRISM_Q_l_GrasslF6Mub_grasslUnbiasedPoly64 uint64_t l_GrasslF6Mub_grasslUnbiasedPoly64(uint64_t v_r0_1292_, uint64_t v_r1_1293_, uint64_t v_r2_1294_, uint64_t v_r3_1295_, uint64_t v_i0_1296_, uint64_t v_i1_1297_, uint64_t v_i2_1298_, uint64_t v_i3_1299_){
_start:
{
uint64_t v___x_1300_; uint64_t v___x_1301_; uint64_t v___x_1302_; uint64_t v___x_1303_; uint64_t v___x_1304_; uint64_t v___x_1305_; uint64_t v___x_1306_; uint64_t v___x_1307_; uint64_t v___x_1308_; uint64_t v___x_1309_; uint64_t v___x_1310_; uint64_t v___x_1311_; uint64_t v___x_1312_; uint64_t v___x_1313_; uint64_t v___x_1314_; uint64_t v___x_1315_; uint64_t v___x_1316_; uint64_t v___x_1317_; uint64_t v___x_1318_; uint64_t v___x_1319_; uint64_t v___x_1320_; uint64_t v___x_1321_; uint64_t v___x_1322_; uint64_t v___x_1323_; uint64_t v___x_1324_; uint64_t v___x_1325_; uint64_t v___x_1326_; uint64_t v___x_1327_; uint64_t v___x_1328_; uint64_t v___x_1329_; uint64_t v___x_1330_; uint64_t v___x_1331_; uint64_t v___x_1332_; uint64_t v___x_1333_; uint64_t v___x_1334_; uint64_t v___x_1335_; uint64_t v___x_1336_; uint64_t v___x_1337_; uint64_t v___x_1338_; uint64_t v___x_1339_; uint64_t v___x_1340_; uint64_t v___x_1341_; uint64_t v___x_1342_; uint64_t v___x_1343_; uint64_t v___x_1344_; uint64_t v___x_1345_; uint64_t v___x_1346_; uint64_t v___x_1347_; uint64_t v___x_1348_; uint64_t v___x_1349_; uint64_t v___x_1350_; uint64_t v___x_1351_; uint64_t v___x_1352_; uint64_t v___x_1353_; uint64_t v___x_1354_; uint64_t v___x_1355_; uint64_t v___x_1356_; uint64_t v___x_1357_; uint64_t v___x_1358_; uint64_t v___x_1359_; uint64_t v___x_1360_; uint64_t v___x_1361_; uint64_t v___x_1362_; uint64_t v___x_1363_; uint64_t v___x_1364_; uint64_t v___x_1365_; uint64_t v___x_1366_; uint64_t v___x_1367_; uint64_t v___x_1368_; uint64_t v___x_1369_; uint64_t v___x_1370_; uint64_t v___x_1371_; uint64_t v___x_1372_; uint64_t v___x_1373_; uint64_t v___x_1374_; uint64_t v___x_1375_; uint64_t v___x_1376_; uint64_t v___x_1377_; uint64_t v___x_1378_; uint64_t v___x_1379_; uint64_t v___x_1380_; uint64_t v___x_1381_; uint64_t v___x_1382_; uint64_t v___x_1383_; uint64_t v___x_1384_; uint64_t v___x_1385_; uint64_t v___x_1386_; uint64_t v___x_1387_; uint64_t v___x_1388_; uint64_t v___x_1389_; uint64_t v___x_1390_; uint64_t v___x_1391_; uint64_t v___x_1392_; uint64_t v___x_1393_; uint64_t v___x_1394_; uint64_t v___x_1395_; uint64_t v___x_1396_; uint64_t v___x_1397_; uint64_t v___x_1398_; 
v___x_1300_ = 589824ULL;
v___x_1301_ = lean_uint64_mul(v_r0_1292_, v_r3_1295_);
v___x_1302_ = lean_uint64_mul(v_r1_1293_, v_r2_1294_);
v___x_1303_ = lean_uint64_add(v___x_1301_, v___x_1302_);
v___x_1304_ = lean_uint64_mul(v_i0_1296_, v_i3_1299_);
v___x_1305_ = lean_uint64_add(v___x_1303_, v___x_1304_);
v___x_1306_ = lean_uint64_mul(v_i1_1297_, v_i2_1298_);
v___x_1307_ = lean_uint64_add(v___x_1305_, v___x_1306_);
v___x_1308_ = lean_uint64_add(v___x_1300_, v___x_1307_);
v___x_1309_ = 384ULL;
v___x_1310_ = lean_uint64_add(v_r0_1292_, v_r3_1295_);
v___x_1311_ = lean_uint64_add(v___x_1310_, v_r1_1293_);
v___x_1312_ = lean_uint64_add(v___x_1311_, v_r2_1294_);
v___x_1313_ = lean_uint64_add(v___x_1312_, v_i0_1296_);
v___x_1314_ = lean_uint64_add(v___x_1313_, v_i3_1299_);
v___x_1315_ = lean_uint64_add(v___x_1314_, v_i1_1297_);
v___x_1316_ = lean_uint64_add(v___x_1315_, v_i2_1298_);
v___x_1317_ = lean_uint64_mul(v___x_1309_, v___x_1316_);
v___x_1318_ = l_GrasslF6Mub_u64Eq1(v___x_1308_, v___x_1317_);
v___x_1319_ = 3833856ULL;
v___x_1320_ = lean_uint64_mul(v_r0_1292_, v_r1_1293_);
v___x_1321_ = lean_uint64_mul(v_i0_1296_, v_i1_1297_);
v___x_1322_ = lean_uint64_add(v___x_1320_, v___x_1321_);
v___x_1323_ = 12ULL;
v___x_1324_ = lean_uint64_mul(v_r2_1294_, v_r3_1295_);
v___x_1325_ = lean_uint64_mul(v_i2_1298_, v_i3_1299_);
v___x_1326_ = lean_uint64_add(v___x_1324_, v___x_1325_);
v___x_1327_ = lean_uint64_mul(v___x_1323_, v___x_1326_);
v___x_1328_ = lean_uint64_add(v___x_1322_, v___x_1327_);
v___x_1329_ = lean_uint64_add(v___x_1319_, v___x_1328_);
v___x_1330_ = lean_uint64_add(v_r0_1292_, v_r1_1293_);
v___x_1331_ = lean_uint64_add(v___x_1330_, v_i0_1296_);
v___x_1332_ = lean_uint64_add(v___x_1331_, v_i1_1297_);
v___x_1333_ = lean_uint64_add(v_r2_1294_, v_r3_1295_);
v___x_1334_ = lean_uint64_add(v___x_1333_, v_i2_1298_);
v___x_1335_ = lean_uint64_add(v___x_1334_, v_i3_1299_);
v___x_1336_ = lean_uint64_mul(v___x_1323_, v___x_1335_);
v___x_1337_ = lean_uint64_add(v___x_1332_, v___x_1336_);
v___x_1338_ = lean_uint64_mul(v___x_1309_, v___x_1337_);
v___x_1339_ = l_GrasslF6Mub_u64Eq1(v___x_1329_, v___x_1338_);
v___x_1340_ = 4423680ULL;
v___x_1341_ = lean_uint64_mul(v_r0_1292_, v_r2_1294_);
v___x_1342_ = lean_uint64_mul(v_i0_1296_, v_i2_1298_);
v___x_1343_ = lean_uint64_add(v___x_1341_, v___x_1342_);
v___x_1344_ = 1ULL;
v___x_1345_ = lean_uint64_shift_left(v___x_1343_, v___x_1344_);
v___x_1346_ = lean_uint64_mul(v_r1_1293_, v_r1_1293_);
v___x_1347_ = lean_uint64_mul(v_i1_1297_, v_i1_1297_);
v___x_1348_ = lean_uint64_add(v___x_1346_, v___x_1347_);
v___x_1349_ = lean_uint64_add(v___x_1345_, v___x_1348_);
v___x_1350_ = lean_uint64_mul(v_r3_1295_, v_r3_1295_);
v___x_1351_ = lean_uint64_mul(v_i3_1299_, v_i3_1299_);
v___x_1352_ = lean_uint64_add(v___x_1350_, v___x_1351_);
v___x_1353_ = lean_uint64_mul(v___x_1323_, v___x_1352_);
v___x_1354_ = lean_uint64_add(v___x_1349_, v___x_1353_);
v___x_1355_ = lean_uint64_add(v___x_1340_, v___x_1354_);
v___x_1356_ = lean_uint64_add(v_r0_1292_, v_r2_1294_);
v___x_1357_ = lean_uint64_add(v___x_1356_, v_i0_1296_);
v___x_1358_ = lean_uint64_add(v___x_1357_, v_i2_1298_);
v___x_1359_ = lean_uint64_shift_left(v___x_1358_, v___x_1344_);
v___x_1360_ = lean_uint64_add(v_r1_1293_, v_i1_1297_);
v___x_1361_ = lean_uint64_shift_left(v___x_1360_, v___x_1344_);
v___x_1362_ = lean_uint64_add(v___x_1359_, v___x_1361_);
v___x_1363_ = 24ULL;
v___x_1364_ = lean_uint64_add(v_r3_1295_, v_i3_1299_);
v___x_1365_ = lean_uint64_mul(v___x_1363_, v___x_1364_);
v___x_1366_ = lean_uint64_add(v___x_1362_, v___x_1365_);
v___x_1367_ = lean_uint64_mul(v___x_1309_, v___x_1366_);
v___x_1368_ = l_GrasslF6Mub_u64Eq1(v___x_1355_, v___x_1367_);
v___x_1369_ = 10911744ULL;
v___x_1370_ = lean_uint64_mul(v_r0_1292_, v_r0_1292_);
v___x_1371_ = lean_uint64_mul(v_i0_1296_, v_i0_1296_);
v___x_1372_ = lean_uint64_add(v___x_1370_, v___x_1371_);
v___x_1373_ = lean_uint64_mul(v_r1_1293_, v_r3_1295_);
v___x_1374_ = lean_uint64_mul(v_i1_1297_, v_i3_1299_);
v___x_1375_ = lean_uint64_add(v___x_1373_, v___x_1374_);
v___x_1376_ = lean_uint64_shift_left(v___x_1375_, v___x_1344_);
v___x_1377_ = lean_uint64_mul(v_r2_1294_, v_r2_1294_);
v___x_1378_ = lean_uint64_add(v___x_1376_, v___x_1377_);
v___x_1379_ = lean_uint64_mul(v_i2_1298_, v_i2_1298_);
v___x_1380_ = lean_uint64_add(v___x_1378_, v___x_1379_);
v___x_1381_ = lean_uint64_mul(v___x_1323_, v___x_1380_);
v___x_1382_ = lean_uint64_add(v___x_1372_, v___x_1381_);
v___x_1383_ = lean_uint64_add(v___x_1369_, v___x_1382_);
v___x_1384_ = lean_uint64_add(v_r0_1292_, v_i0_1296_);
v___x_1385_ = lean_uint64_shift_left(v___x_1384_, v___x_1344_);
v___x_1386_ = lean_uint64_add(v_r1_1293_, v_r3_1295_);
v___x_1387_ = lean_uint64_add(v___x_1386_, v_i1_1297_);
v___x_1388_ = lean_uint64_add(v___x_1387_, v_i3_1299_);
v___x_1389_ = lean_uint64_add(v___x_1388_, v_r2_1294_);
v___x_1390_ = lean_uint64_add(v___x_1389_, v_i2_1298_);
v___x_1391_ = lean_uint64_mul(v___x_1363_, v___x_1390_);
v___x_1392_ = lean_uint64_add(v___x_1385_, v___x_1391_);
v___x_1393_ = lean_uint64_mul(v___x_1309_, v___x_1392_);
v___x_1394_ = lean_uint64_add(v___x_1309_, v___x_1393_);
v___x_1395_ = l_GrasslF6Mub_u64Eq1(v___x_1383_, v___x_1394_);
v___x_1396_ = lean_uint64_mul(v___x_1368_, v___x_1395_);
v___x_1397_ = lean_uint64_mul(v___x_1339_, v___x_1396_);
v___x_1398_ = lean_uint64_mul(v___x_1318_, v___x_1397_);
return v___x_1398_;
}
}
TRISM_Q_l_GrasslF6Mub_grasslIsUnbiased64 uint64_t l_GrasslF6Mub_grasslIsUnbiased64(uint64_t v_u1_1417_, uint64_t v_u2_1418_, uint64_t v_u3_1419_, uint64_t v_u4_1420_, uint64_t v_u5_1421_, uint64_t v_w1_1422_, uint64_t v_w2_1423_, uint64_t v_w3_1424_, uint64_t v_w4_1425_, uint64_t v_w5_1426_){
_start:
{
uint64_t v_re_1427_; uint64_t v___x_1428_; uint64_t v___x_1429_; uint64_t v_r3_1430_; uint64_t v___x_1431_; uint64_t v_b3_1432_; uint64_t v___x_1433_; uint64_t v_r2_1434_; uint64_t v___x_1435_; uint64_t v___x_1436_; uint64_t v_b2_1437_; uint64_t v___x_1438_; uint64_t v_r1_1439_; uint64_t v___x_1440_; uint64_t v___x_1441_; uint64_t v_b1_1442_; uint64_t v___x_1443_; uint64_t v_r0_1444_; uint64_t v_im_1445_; uint64_t v_i3_1446_; uint64_t v_c3_1447_; uint64_t v_i2_1448_; uint64_t v___x_1449_; uint64_t v_c2_1450_; uint64_t v_i1_1451_; uint64_t v___x_1452_; uint64_t v_c1_1453_; uint64_t v_i0_1454_; uint64_t v___x_1455_; 
v_re_1427_ = l_GrasslF6Mub_grasslInnerRe64(v_u1_1417_, v_u2_1418_, v_u3_1419_, v_u4_1420_, v_u5_1421_, v_w1_1422_, v_w2_1423_, v_w3_1424_, v_w4_1425_, v_w5_1426_);
v___x_1428_ = 0ULL;
v___x_1429_ = 281474976710656ULL;
v_r3_1430_ = l_GrasslF6Mub_divB10Base64(v___x_1428_, v___x_1429_, v_re_1427_);
v___x_1431_ = 48ULL;
v_b3_1432_ = lean_uint64_shift_left(v_r3_1430_, v___x_1431_);
v___x_1433_ = 4294967296ULL;
v_r2_1434_ = l_GrasslF6Mub_divB10Base64(v_b3_1432_, v___x_1433_, v_re_1427_);
v___x_1435_ = 32ULL;
v___x_1436_ = lean_uint64_shift_left(v_r2_1434_, v___x_1435_);
v_b2_1437_ = lean_uint64_add(v_b3_1432_, v___x_1436_);
v___x_1438_ = 65536ULL;
v_r1_1439_ = l_GrasslF6Mub_divB10Base64(v_b2_1437_, v___x_1438_, v_re_1427_);
v___x_1440_ = 16ULL;
v___x_1441_ = lean_uint64_shift_left(v_r1_1439_, v___x_1440_);
v_b1_1442_ = lean_uint64_add(v_b2_1437_, v___x_1441_);
v___x_1443_ = 1ULL;
v_r0_1444_ = l_GrasslF6Mub_divB10Base64(v_b1_1442_, v___x_1443_, v_re_1427_);
v_im_1445_ = l_GrasslF6Mub_grasslInnerIm64(v_u1_1417_, v_u2_1418_, v_u3_1419_, v_u4_1420_, v_u5_1421_, v_w1_1422_, v_w2_1423_, v_w3_1424_, v_w4_1425_, v_w5_1426_);
v_i3_1446_ = l_GrasslF6Mub_divB10Base64(v___x_1428_, v___x_1429_, v_im_1445_);
v_c3_1447_ = lean_uint64_shift_left(v_i3_1446_, v___x_1431_);
v_i2_1448_ = l_GrasslF6Mub_divB10Base64(v_c3_1447_, v___x_1433_, v_im_1445_);
v___x_1449_ = lean_uint64_shift_left(v_i2_1448_, v___x_1435_);
v_c2_1450_ = lean_uint64_add(v_c3_1447_, v___x_1449_);
v_i1_1451_ = l_GrasslF6Mub_divB10Base64(v_c2_1450_, v___x_1438_, v_im_1445_);
v___x_1452_ = lean_uint64_shift_left(v_i1_1451_, v___x_1440_);
v_c1_1453_ = lean_uint64_add(v_c2_1450_, v___x_1452_);
v_i0_1454_ = l_GrasslF6Mub_divB10Base64(v_c1_1453_, v___x_1443_, v_im_1445_);
v___x_1455_ = l_GrasslF6Mub_grasslUnbiasedPoly64(v_r0_1444_, v_r1_1439_, v_r2_1434_, v_r3_1430_, v_i0_1454_, v_i1_1451_, v_i2_1448_, v_i3_1446_);
return v___x_1455_;
}
}
#undef TRISM_Q_l_GrasslF6Mub_tagRad64
#undef TRISM_Q_l_GrasslF6Mub_tagPhase64
#undef TRISM_Q_l_GrasslF6Mub_phaseDiff12__64
#undef TRISM_Q_l_GrasslF6Mub_iteLt64
#undef TRISM_Q_l_GrasslF6Mub_radPhaseRe64
#undef TRISM_Q_l_GrasslF6Mub_kroneckerPairRe64
#undef TRISM_Q_l_GrasslF6Mub_grasslInnerRe64
#undef TRISM_Q_l_GrasslF6Mub_radPhaseIm64
#undef TRISM_Q_l_GrasslF6Mub_kroneckerPairIm64
#undef TRISM_Q_l_GrasslF6Mub_grasslInnerIm64
#undef TRISM_Q_l_GrasslF6Mub_u64Eq1
#undef TRISM_Q_l_GrasslF6Mub_grasslIsOrth64
#undef TRISM_Q_l_GrasslF6Mub_divStepBase64
#undef TRISM_Q_l_GrasslF6Mub_divB10Base64
#undef TRISM_Q_l_GrasslF6Mub_grasslUnbiasedPoly64
#undef TRISM_Q_l_GrasslF6Mub_grasslIsUnbiased64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

/* ================ PART 1: EXACT RING Z[mu, i] / (mu^4 - 12, i^2 + 1) ================ */

typedef struct {
    int64_t c[4]; /* c[0] + c[1]*mu + c[2]*mu^2 + c[3]*mu^3, with mu^4 = 12 */
} MuRing;

typedef struct {
    MuRing re;
    MuRing im;
} MuCplx;

static MuRing mr_make(int64_t c0, int64_t c1, int64_t c2, int64_t c3) {
    MuRing r;
    r.c[0] = c0; r.c[1] = c1; r.c[2] = c2; r.c[3] = c3;
    return r;
}

static int mr_eq(MuRing a, MuRing b) {
    return a.c[0] == b.c[0] && a.c[1] == b.c[1] && a.c[2] == b.c[2] && a.c[3] == b.c[3];
}

static MuRing mr_add(MuRing a, MuRing b) {
    return mr_make(a.c[0] + b.c[0], a.c[1] + b.c[1], a.c[2] + b.c[2], a.c[3] + b.c[3]);
}

static MuRing mr_sub(MuRing a, MuRing b) {
    return mr_make(a.c[0] - b.c[0], a.c[1] - b.c[1], a.c[2] - b.c[2], a.c[3] - b.c[3]);
}

static MuRing mr_mul(MuRing a, MuRing b) {
    return mr_make(
        a.c[0] * b.c[0] + 12 * (a.c[1] * b.c[3] + a.c[2] * b.c[2] + a.c[3] * b.c[1]),
        a.c[0] * b.c[1] + a.c[1] * b.c[0] + 12 * (a.c[2] * b.c[3] + a.c[3] * b.c[2]),
        a.c[0] * b.c[2] + a.c[1] * b.c[1] + a.c[2] * b.c[0] + 12 * (a.c[3] * b.c[3]),
        a.c[0] * b.c[3] + a.c[1] * b.c[2] + a.c[2] * b.c[1] + a.c[3] * b.c[0]
    );
}

static MuCplx mc_make(MuRing re, MuRing im) {
    MuCplx z;
    z.re = re; z.im = im;
    return z;
}

static MuCplx mc_int(int64_t n) {
    return mc_make(mr_make(n, 0, 0, 0), mr_make(0, 0, 0, 0));
}

static int mc_eq(MuCplx a, MuCplx b) {
    return mr_eq(a.re, b.re) && mr_eq(a.im, b.im);
}

static MuCplx mc_add(MuCplx a, MuCplx b) {
    return mc_make(mr_add(a.re, b.re), mr_add(a.im, b.im));
}

static MuCplx mc_conj(MuCplx a) {
    return mc_make(a.re, mr_sub(mr_make(0, 0, 0, 0), a.im));
}

static MuCplx mc_mul(MuCplx a, MuCplx b) {
    return mc_make(
        mr_sub(mr_mul(a.re, b.re), mr_mul(a.im, b.im)),
        mr_add(mr_mul(a.re, b.im), mr_mul(a.im, b.re))
    );
}

static MuRing mc_norm_sq(MuCplx a) {
    return mr_add(mr_mul(a.re, a.re), mr_mul(a.im, a.im));
}

static MuCplx vec6_inner(const MuCplx u[6], const MuCplx v[6]) {
    MuCplx s = mc_int(0);
    for (int r = 0; r < 6; r++) {
        s = mc_add(s, mc_mul(mc_conj(u[r]), v[r]));
    }
    return s;
}

/* 5 Radical representatives (scaled by 8) & 12 Twelfth-roots zeta_12^p (scaled by 4) */
static const int64_t REP_MC[5][2][4] = {
    {{ 8,  0,  0,  0}, {  0,  0,  0,  0}},
    {{-6, -2,  1,  0}, { -2,  0,  1, -1}},
    {{-6, -2,  1,  0}, {  2,  0, -1,  1}},
    {{-4, -6,  2,  1}, {-12,  2,  2, -1}},
    {{-4, -6,  2,  1}, { 12, -2, -2,  1}}
};

static const int64_t ZETA4_MC[12][2][4] = {
    {{ 4, 0,  0, 0}, { 0, 0,  0, 0}},
    {{ 0, 0,  1, 0}, { 2, 0,  0, 0}},
    {{ 2, 0,  0, 0}, { 0, 0,  1, 0}},
    {{ 0, 0,  0, 0}, { 4, 0,  0, 0}},
    {{-2, 0,  0, 0}, { 0, 0,  1, 0}},
    {{ 0, 0, -1, 0}, { 2, 0,  0, 0}},
    {{-4, 0,  0, 0}, { 0, 0,  0, 0}},
    {{ 0, 0, -1, 0}, {-2, 0,  0, 0}},
    {{-2, 0,  0, 0}, { 0, 0, -1, 0}},
    {{ 0, 0,  0, 0}, {-4, 0,  0, 0}},
    {{ 2, 0,  0, 0}, { 0, 0, -1, 0}},
    {{ 0, 0,  1, 0}, {-2, 0,  0, 0}}
};

static const uint8_t CRT_ROW[6] = {0u, 4u, 2u, 3u, 1u, 5u};
static const uint8_t CRT_COL[6] = {0u, 5u, 1u, 3u, 2u, 4u};

static const uint8_t CODES48[48][5] = {
    {36u, 15u, 41u, 1u, 12u},
    {36u, 15u, 47u, 7u, 18u},
    {48u, 33u, 55u, 11u, 24u},
    {48u, 33u, 49u, 5u, 30u},
    {8u, 8u, 9u, 5u, 5u},
    {8u, 8u, 3u, 11u, 11u},
    {8u, 0u, 9u, 5u, 9u},
    {8u, 0u, 3u, 11u, 3u},
    {4u, 4u, 9u, 1u, 1u},
    {4u, 4u, 3u, 7u, 7u},
    {4u, 0u, 9u, 1u, 9u},
    {4u, 0u, 3u, 7u, 3u},
    {29u, 19u, 9u, 16u, 26u},
    {29u, 19u, 3u, 22u, 32u},
    {29u, 52u, 55u, 32u, 3u},
    {29u, 52u, 49u, 26u, 9u},
    {19u, 29u, 9u, 26u, 16u},
    {19u, 29u, 3u, 32u, 22u},
    {19u, 44u, 41u, 16u, 9u},
    {19u, 44u, 47u, 22u, 3u},
    {56u, 25u, 55u, 7u, 28u},
    {56u, 25u, 49u, 1u, 34u},
    {40u, 23u, 41u, 5u, 20u},
    {40u, 23u, 47u, 11u, 14u},
    {25u, 56u, 55u, 28u, 7u},
    {25u, 56u, 49u, 34u, 1u},
    {25u, 23u, 9u, 12u, 30u},
    {25u, 23u, 3u, 18u, 24u},
    {23u, 40u, 41u, 20u, 5u},
    {23u, 40u, 47u, 14u, 11u},
    {23u, 25u, 9u, 30u, 12u},
    {23u, 25u, 3u, 24u, 18u},
    {15u, 36u, 41u, 12u, 1u},
    {15u, 36u, 47u, 18u, 7u},
    {15u, 33u, 9u, 34u, 20u},
    {15u, 33u, 3u, 28u, 14u},
    {33u, 48u, 55u, 24u, 11u},
    {33u, 48u, 49u, 30u, 5u},
    {33u, 15u, 9u, 20u, 34u},
    {33u, 15u, 3u, 14u, 28u},
    {44u, 19u, 41u, 9u, 16u},
    {44u, 19u, 47u, 3u, 22u},
    {52u, 29u, 55u, 3u, 32u},
    {52u, 29u, 49u, 9u, 26u},
    {0u, 8u, 9u, 9u, 5u},
    {0u, 8u, 3u, 3u, 11u},
    {0u, 4u, 9u, 9u, 1u},
    {0u, 4u, 3u, 3u, 7u}
};

static int decode_sym60(uint8_t tag, MuCplx *out) {
    uint8_t rad = (uint8_t)(tag / 12u);
    uint8_t ph  = (uint8_t)(tag % 12u);
    MuCplx rep, zet, prod;
    if (rad >= 5u) return 0;
    rep = mc_make(mr_make(REP_MC[rad][0][0], REP_MC[rad][0][1], REP_MC[rad][0][2], REP_MC[rad][0][3]),
                  mr_make(REP_MC[rad][1][0], REP_MC[rad][1][1], REP_MC[rad][1][2], REP_MC[rad][1][3]));
    zet = mc_make(mr_make(ZETA4_MC[ph][0][0], ZETA4_MC[ph][0][1], ZETA4_MC[ph][0][2], ZETA4_MC[ph][0][3]),
                  mr_make(ZETA4_MC[ph][1][0], ZETA4_MC[ph][1][1], ZETA4_MC[ph][1][2], ZETA4_MC[ph][1][3]));
    prod = mc_mul(rep, zet);
    for (int k = 0; k < 4; k++) {
        if ((prod.re.c[k] % 4) != 0 || (prod.im.c[k] % 4) != 0) return 0;
        prod.re.c[k] /= 4;
        prod.im.c[k] /= 4;
    }
    *out = prod;
    return mr_eq(mc_norm_sq(prod), mr_make(64, 0, 0, 0));
}

static void build_matrices4(MuCplx symH1[6][6], MuCplx isoK[6][6],
                            MuCplx dft6[6][6], MuCplx dftIsoK[6][6]) {
    static const uint8_t W_PH[3] = {0u, 4u, 8u};
    static const uint8_t D_PH[3] = {0u, 8u, 8u};
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c < 6; c++) {
            uint8_t ph_f3 = W_PH[((r % 3) * (c % 3)) % 3];
            uint8_t ph_h  = (r >= 3 && c >= 3) ? (uint8_t)((ph_f3 + 6u) % 12u) : ph_f3;
            uint8_t ph_g  = (uint8_t)((D_PH[r % 3] + ph_f3) % 12u);
            uint8_t ph_k  = (r < 3) ? ph_g : ((c < 3) ? (uint8_t)((ph_g + 3u) % 12u)
                                                      : (uint8_t)((ph_g + 9u) % 12u));
            uint8_t ph_dft = (uint8_t)(((2 * r * c) % 12));
            symH1[c][r] = mc_make(mr_make(ZETA4_MC[ph_h][0][0], 0, ZETA4_MC[ph_h][0][2], 0),
                                  mr_make(ZETA4_MC[ph_h][1][0], 0, ZETA4_MC[ph_h][1][2], 0));
            isoK[c][r]  = mc_make(mr_make(ZETA4_MC[ph_k][0][0], 0, ZETA4_MC[ph_k][0][2], 0),
                                  mr_make(ZETA4_MC[ph_k][1][0], 0, ZETA4_MC[ph_k][1][2], 0));
            dft6[c][r]  = mc_make(mr_make(ZETA4_MC[ph_dft][0][0], 0, ZETA4_MC[ph_dft][0][2], 0),
                                  mr_make(ZETA4_MC[ph_dft][1][0], 0, ZETA4_MC[ph_dft][1][2], 0));
        }
    }
    for (int c = 0; c < 6; c++) {
        for (int r = 0; r < 6; r++) {
            dftIsoK[c][r] = isoK[c][CRT_ROW[r]];
        }
    }
}

static int verify_hadamard_and_3mub(MuCplx H[6][6], MuCplx K[6][6]) {
    MuRing n16 = mr_make(16, 0, 0, 0);
    MuRing n1536 = mr_make(1536, 0, 0, 0);
    for (int i = 0; i < 6; i++) {
        for (int r = 0; r < 6; r++) {
            if (!mr_eq(mc_norm_sq(H[i][r]), n16) || !mr_eq(mc_norm_sq(K[i][r]), n16)) return 0;
        }
        for (int j = 0; j < 6; j++) {
            MuCplx target = (i == j) ? mc_int(96) : mc_int(0);
            if (!mc_eq(vec6_inner(H[i], H[j]), target)) return 0;
            if (!mc_eq(vec6_inner(K[i], K[j]), target)) return 0;
            if (!mr_eq(mc_norm_sq(vec6_inner(H[i], K[j])), n1536)) return 0;
        }
    }
    return 1;
}

static int verify_part1_and_part2(MuCplx roots48[48][6]) {
    MuCplx symH1[6][6], isoK[6][6], dft6[6][6], dftIsoK[6][6];
    MuCplx alph[60];
    MuRing n6144 = mr_make(6144, 0, 0, 0);

    build_matrices4(symH1, isoK, dft6, dftIsoK);
    for (int r = 0; r < 6; r++) {
        for (int c = 0; c < 6; c++) {
            if (!mc_eq(dft6[c][r], symH1[CRT_COL[c]][CRT_ROW[r]])) return 0;
        }
    }
    if (!verify_hadamard_and_3mub(symH1, isoK)) return 0;
    if (!verify_hadamard_and_3mub(dft6, dftIsoK)) return 0;

    for (uint8_t t = 0u; t < 60u; t++) {
        if (!decode_sym60(t, &alph[t])) return 0;
    }
    for (int i = 0; i < 48; i++) {
        MuCplx dft_v[6];
        roots48[i][0] = alph[0];
        for (int k = 0; k < 5; k++) roots48[i][k + 1] = alph[CODES48[i][k]];
        for (int p = 0; p < i; p++) {
            int same = 1;
            for (int r = 0; r < 6; r++) if (!mc_eq(roots48[i][r], roots48[p][r])) same = 0;
            if (same) return 0;
        }
        for (int r = 0; r < 6; r++) dft_v[r] = roots48[i][CRT_ROW[r]];
        for (int c = 0; c < 6; c++) {
            if (!mr_eq(mc_norm_sq(vec6_inner(symH1[c], roots48[i])), n6144)) return 0;
            if (!mr_eq(mc_norm_sq(vec6_inner(dft6[c], dft_v)), n6144)) return 0;
        }
    }
    return 1;
}

/* ======== PART 3: 16 ORTHONORMAL 6-BASES & 19TH-STATE / 4TH-MUB OBSTRUCTION ======== */

static int count_6bases_rec(const uint64_t orth_mask[48], uint64_t cand, int depth) {
    int total = 0;
    if (depth == 6) return 1;
    while (cand != 0ULL) {
        int v = 0;
        while (((cand >> (unsigned)v) & 1ULL) == 0ULL) v++;
        cand &= ~(UINT64_C(1) << (unsigned)v);
        total += count_6bases_rec(orth_mask, cand & orth_mask[v], depth + 1);
    }
    return total;
}

static int verify_part3_graph_obstruction(MuCplx roots48[48][6],
                                          uint8_t orth_mat[48][48], uint8_t mub_mat[48][48],
                                          int *bases_out, int *orth_edges_out,
                                          int *mub_edges_out, int *max_ext_clique_out) {
    uint64_t orth_mask[48];
    uint64_t mub_mask[48];
    MuCplx zero = mc_int(0);
    MuRing n24576 = mr_make(24576, 0, 0, 0);
    int orth_edges = 0, mub_edges = 0, max_ext = 0;

    for (int i = 0; i < 48; i++) {
        orth_mask[i] = 0ULL;
        mub_mask[i] = 0ULL;
    }
    for (int i = 0; i < 48; i++) {
        for (int j = 0; j < 48; j++) {
            MuCplx ip = vec6_inner(roots48[i], roots48[j]);
            uint8_t is_o = (uint8_t)(mc_eq(ip, zero) ? 1u : 0u);
            uint8_t is_m = (uint8_t)(mr_eq(mc_norm_sq(ip), n24576) ? 1u : 0u);
            orth_mat[i][j] = is_o;
            mub_mat[i][j] = is_m;
            if (is_o) {
                orth_mask[i] |= (UINT64_C(1) << (unsigned)j);
                if (i < j) orth_edges++;
            }
            if (is_m) {
                mub_mask[i] |= (UINT64_C(1) << (unsigned)j);
                if (i < j) mub_edges++;
            }
        }
    }
    for (int w = 0; w < 48; w++) {
        uint64_t nb = mub_mask[w];
        for (int a = 0; a < 48; a++) {
            if (((nb >> (unsigned)a) & 1ULL) == 0ULL) continue;
            if (max_ext < 1) max_ext = 1;
            for (int b = a + 1; b < 48; b++) {
                if (((nb >> (unsigned)b) & 1ULL) == 0ULL || !orth_mat[a][b]) continue;
                if (max_ext < 2) max_ext = 2;
                if ((nb & orth_mask[a] & orth_mask[b]) != 0ULL) return 0;
            }
        }
    }
    *bases_out = count_6bases_rec(orth_mask, (UINT64_C(1) << 48u) - 1ULL, 0);
    *orth_edges_out = orth_edges;
    *mub_edges_out = mub_edges;
    *max_ext_clique_out = max_ext;
    return (*bases_out == 16 && orth_edges == 300 && mub_edges == 144 && max_ext == 2);
}

/* ======== PART 4: LEAN 4.36.0 M5 64-BIT SWAR & ZERO-DIVISION KERNEL PARITY ======== */

static const uint64_t RAD_PHASE_RE64[5][5][12] = {
    {
        {UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040),
         UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040)},
        {UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a), UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e),
         UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046), UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042)},
        {UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040), UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c),
         UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040), UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044)},
        {UINT64_C(0x00410042003a003c), UINT64_C(0x003f003e0042004c), UINT64_C(0x0040004400400038), UINT64_C(0x0041003e003e004c), UINT64_C(0x003f00420046003c), UINT64_C(0x00420040003c0040),
         UINT64_C(0x003f003e00460044), UINT64_C(0x00410042003e0034), UINT64_C(0x0040003c00400048), UINT64_C(0x003f004200420034), UINT64_C(0x0041003e003a0044), UINT64_C(0x003e004000440040)},
        {UINT64_C(0x00410042003a003c), UINT64_C(0x003e004000440040), UINT64_C(0x0041003e003a0044), UINT64_C(0x003f004200420034), UINT64_C(0x0040003c00400048), UINT64_C(0x00410042003e0034),
         UINT64_C(0x003f003e00460044), UINT64_C(0x00420040003c0040), UINT64_C(0x003f00420046003c), UINT64_C(0x0041003e003e004c), UINT64_C(0x0040004400400038), UINT64_C(0x003f003e0042004c)}
    },
    {
        {UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040), UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c),
         UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040), UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044)},
        {UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040),
         UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040)},
        {UINT64_C(0x003f003e00460044), UINT64_C(0x00420040003c0040), UINT64_C(0x003f00420046003c), UINT64_C(0x0041003e003e004c), UINT64_C(0x0040004400400038), UINT64_C(0x003f003e0042004c),
         UINT64_C(0x00410042003a003c), UINT64_C(0x003e004000440040), UINT64_C(0x0041003e003a0044), UINT64_C(0x003f004200420034), UINT64_C(0x0040003c00400048), UINT64_C(0x00410042003e0034)},
        {UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046), UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042),
         UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a), UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e)},
        {UINT64_C(0x003c0040004c0040), UINT64_C(0x0043003d0034004e), UINT64_C(0x003e00470046002e), UINT64_C(0x0040003a0040005c), UINT64_C(0x00420047003a002e), UINT64_C(0x003d003d004c004e),
         UINT64_C(0x0044004000340040), UINT64_C(0x003d0043004c0032), UINT64_C(0x00420039003a0052), UINT64_C(0x0040004600400024), UINT64_C(0x003e003900460052), UINT64_C(0x0043004300340032)}
    },
    {
        {UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a), UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e),
         UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046), UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042)},
        {UINT64_C(0x003f003e00460044), UINT64_C(0x00410042003e0034), UINT64_C(0x0040003c00400048), UINT64_C(0x003f004200420034), UINT64_C(0x0041003e003a0044), UINT64_C(0x003e004000440040),
         UINT64_C(0x00410042003a003c), UINT64_C(0x003f003e0042004c), UINT64_C(0x0040004400400038), UINT64_C(0x0041003e003e004c), UINT64_C(0x003f00420046003c), UINT64_C(0x00420040003c0040)},
        {UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040),
         UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040)},
        {UINT64_C(0x003c0040004c0040), UINT64_C(0x0043004300340032), UINT64_C(0x003e003900460052), UINT64_C(0x0040004600400024), UINT64_C(0x00420039003a0052), UINT64_C(0x003d0043004c0032),
         UINT64_C(0x0044004000340040), UINT64_C(0x003d003d004c004e), UINT64_C(0x00420047003a002e), UINT64_C(0x0040003a0040005c), UINT64_C(0x003e00470046002e), UINT64_C(0x0043003d0034004e)},
        {UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040), UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044),
         UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040), UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c)}
    },
    {
        {UINT64_C(0x00410042003a003c), UINT64_C(0x003e004000440040), UINT64_C(0x0041003e003a0044), UINT64_C(0x003f004200420034), UINT64_C(0x0040003c00400048), UINT64_C(0x00410042003e0034),
         UINT64_C(0x003f003e00460044), UINT64_C(0x00420040003c0040), UINT64_C(0x003f00420046003c), UINT64_C(0x0041003e003e004c), UINT64_C(0x0040004400400038), UINT64_C(0x003f003e0042004c)},
        {UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040), UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044),
         UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040), UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c)},
        {UINT64_C(0x003c0040004c0040), UINT64_C(0x0043003d0034004e), UINT64_C(0x003e00470046002e), UINT64_C(0x0040003a0040005c), UINT64_C(0x00420047003a002e), UINT64_C(0x003d003d004c004e),
         UINT64_C(0x0044004000340040), UINT64_C(0x003d0043004c0032), UINT64_C(0x00420039003a0052), UINT64_C(0x0040004600400024), UINT64_C(0x003e003900460052), UINT64_C(0x0043004300340032)},
        {UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040),
         UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040)},
        {UINT64_C(0x0038004800580024), UINT64_C(0x0044003200300070), UINT64_C(0x0040005000400008), UINT64_C(0x003c003200500070), UINT64_C(0x0048004800280024), UINT64_C(0x0038004000600040),
         UINT64_C(0x004800380028005c), UINT64_C(0x003c004e00500010), UINT64_C(0x0040003000400078), UINT64_C(0x0044004e00300010), UINT64_C(0x003800380058005c), UINT64_C(0x0048004000200040)}
    },
    {
        {UINT64_C(0x00410042003a003c), UINT64_C(0x003f003e0042004c), UINT64_C(0x0040004400400038), UINT64_C(0x0041003e003e004c), UINT64_C(0x003f00420046003c), UINT64_C(0x00420040003c0040),
         UINT64_C(0x003f003e00460044), UINT64_C(0x00410042003e0034), UINT64_C(0x0040003c00400048), UINT64_C(0x003f004200420034), UINT64_C(0x0041003e003a0044), UINT64_C(0x003e004000440040)},
        {UINT64_C(0x003c0040004c0040), UINT64_C(0x0043004300340032), UINT64_C(0x003e003900460052), UINT64_C(0x0040004600400024), UINT64_C(0x00420039003a0052), UINT64_C(0x003d0043004c0032),
         UINT64_C(0x0044004000340040), UINT64_C(0x003d003d004c004e), UINT64_C(0x00420047003a002e), UINT64_C(0x0040003a0040005c), UINT64_C(0x003e00470046002e), UINT64_C(0x0043003d0034004e)},
        {UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046), UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042),
         UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a), UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e)},
        {UINT64_C(0x0038004800580024), UINT64_C(0x0048004000200040), UINT64_C(0x003800380058005c), UINT64_C(0x0044004e00300010), UINT64_C(0x0040003000400078), UINT64_C(0x003c004e00500010),
         UINT64_C(0x004800380028005c), UINT64_C(0x0038004000600040), UINT64_C(0x0048004800280024), UINT64_C(0x003c003200500070), UINT64_C(0x0040005000400008), UINT64_C(0x0044003200300070)},
        {UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040),
         UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040)}
    }
};

static const uint64_t RAD_PHASE_IM64[5][5][12] = {
    {
        {UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044),
         UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040), UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c)},
        {UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042), UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a),
         UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e), UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046)},
        {UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044), UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040),
         UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040)},
        {UINT64_C(0x003f004200420034), UINT64_C(0x0041003e003a0044), UINT64_C(0x003e004000440040), UINT64_C(0x00410042003a003c), UINT64_C(0x003f003e0042004c), UINT64_C(0x0040004400400038),
         UINT64_C(0x0041003e003e004c), UINT64_C(0x003f00420046003c), UINT64_C(0x00420040003c0040), UINT64_C(0x003f003e00460044), UINT64_C(0x00410042003e0034), UINT64_C(0x0040003c00400048)},
        {UINT64_C(0x0041003e003e004c), UINT64_C(0x0040004400400038), UINT64_C(0x003f003e0042004c), UINT64_C(0x00410042003a003c), UINT64_C(0x003e004000440040), UINT64_C(0x0041003e003a0044),
         UINT64_C(0x003f004200420034), UINT64_C(0x0040003c00400048), UINT64_C(0x00410042003e0034), UINT64_C(0x003f003e00460044), UINT64_C(0x00420040003c0040), UINT64_C(0x003f00420046003c)}
    },
    {
        {UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044), UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040),
         UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040)},
        {UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044),
         UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040), UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c)},
        {UINT64_C(0x003f004200420034), UINT64_C(0x0040003c00400048), UINT64_C(0x00410042003e0034), UINT64_C(0x003f003e00460044), UINT64_C(0x00420040003c0040), UINT64_C(0x003f00420046003c),
         UINT64_C(0x0041003e003e004c), UINT64_C(0x0040004400400038), UINT64_C(0x003f003e0042004c), UINT64_C(0x00410042003a003c), UINT64_C(0x003e004000440040), UINT64_C(0x0041003e003a0044)},
        {UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e), UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046),
         UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042), UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a)},
        {UINT64_C(0x0040004600400024), UINT64_C(0x003e003900460052), UINT64_C(0x0043004300340032), UINT64_C(0x003c0040004c0040), UINT64_C(0x0043003d0034004e), UINT64_C(0x003e00470046002e),
         UINT64_C(0x0040003a0040005c), UINT64_C(0x00420047003a002e), UINT64_C(0x003d003d004c004e), UINT64_C(0x0044004000340040), UINT64_C(0x003d0043004c0032), UINT64_C(0x00420039003a0052)}
    },
    {
        {UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042), UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a),
         UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e), UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046)},
        {UINT64_C(0x0041003e003e004c), UINT64_C(0x003f00420046003c), UINT64_C(0x00420040003c0040), UINT64_C(0x003f003e00460044), UINT64_C(0x00410042003e0034), UINT64_C(0x0040003c00400048),
         UINT64_C(0x003f004200420034), UINT64_C(0x0041003e003a0044), UINT64_C(0x003e004000440040), UINT64_C(0x00410042003a003c), UINT64_C(0x003f003e0042004c), UINT64_C(0x0040004400400038)},
        {UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044),
         UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040), UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c)},
        {UINT64_C(0x0040003a0040005c), UINT64_C(0x003e00470046002e), UINT64_C(0x0043003d0034004e), UINT64_C(0x003c0040004c0040), UINT64_C(0x0043004300340032), UINT64_C(0x003e003900460052),
         UINT64_C(0x0040004600400024), UINT64_C(0x00420039003a0052), UINT64_C(0x003d0043004c0032), UINT64_C(0x0044004000340040), UINT64_C(0x003d003d004c004e), UINT64_C(0x00420047003a002e)},
        {UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040),
         UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044), UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040)}
    },
    {
        {UINT64_C(0x0041003e003e004c), UINT64_C(0x0040004400400038), UINT64_C(0x003f003e0042004c), UINT64_C(0x00410042003a003c), UINT64_C(0x003e004000440040), UINT64_C(0x0041003e003a0044),
         UINT64_C(0x003f004200420034), UINT64_C(0x0040003c00400048), UINT64_C(0x00410042003e0034), UINT64_C(0x003f003e00460044), UINT64_C(0x00420040003c0040), UINT64_C(0x003f00420046003c)},
        {UINT64_C(0x003f00410040003e), UINT64_C(0x0040003f003e0046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f00420046), UINT64_C(0x004100410040003e), UINT64_C(0x0040004000440040),
         UINT64_C(0x0041003f00400042), UINT64_C(0x004000410042003a), UINT64_C(0x0040003e00400044), UINT64_C(0x00400041003e003a), UINT64_C(0x003f003f00400042), UINT64_C(0x00400040003c0040)},
        {UINT64_C(0x0040004600400024), UINT64_C(0x003e003900460052), UINT64_C(0x0043004300340032), UINT64_C(0x003c0040004c0040), UINT64_C(0x0043003d0034004e), UINT64_C(0x003e00470046002e),
         UINT64_C(0x0040003a0040005c), UINT64_C(0x00420047003a002e), UINT64_C(0x003d003d004c004e), UINT64_C(0x0044004000340040), UINT64_C(0x003d0043004c0032), UINT64_C(0x00420039003a0052)},
        {UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044),
         UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040), UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c)},
        {UINT64_C(0x0044004e00300010), UINT64_C(0x003800380058005c), UINT64_C(0x0048004000200040), UINT64_C(0x0038004800580024), UINT64_C(0x0044003200300070), UINT64_C(0x0040005000400008),
         UINT64_C(0x003c003200500070), UINT64_C(0x0048004800280024), UINT64_C(0x0038004000600040), UINT64_C(0x004800380028005c), UINT64_C(0x003c004e00500010), UINT64_C(0x0040003000400078)}
    },
    {
        {UINT64_C(0x003f004200420034), UINT64_C(0x0041003e003a0044), UINT64_C(0x003e004000440040), UINT64_C(0x00410042003a003c), UINT64_C(0x003f003e0042004c), UINT64_C(0x0040004400400038),
         UINT64_C(0x0041003e003e004c), UINT64_C(0x003f00420046003c), UINT64_C(0x00420040003c0040), UINT64_C(0x003f003e00460044), UINT64_C(0x00410042003e0034), UINT64_C(0x0040003c00400048)},
        {UINT64_C(0x0040003a0040005c), UINT64_C(0x003e00470046002e), UINT64_C(0x0043003d0034004e), UINT64_C(0x003c0040004c0040), UINT64_C(0x0043004300340032), UINT64_C(0x003e003900460052),
         UINT64_C(0x0040004600400024), UINT64_C(0x00420039003a0052), UINT64_C(0x003d0043004c0032), UINT64_C(0x0044004000340040), UINT64_C(0x003d003d004c004e), UINT64_C(0x00420047003a002e)},
        {UINT64_C(0x0041003f00400042), UINT64_C(0x0040004000440040), UINT64_C(0x004100410040003e), UINT64_C(0x0040003f00420046), UINT64_C(0x004000420040003c), UINT64_C(0x0040003f003e0046),
         UINT64_C(0x003f00410040003e), UINT64_C(0x00400040003c0040), UINT64_C(0x003f003f00400042), UINT64_C(0x00400041003e003a), UINT64_C(0x0040003e00400044), UINT64_C(0x004000410042003a)},
        {UINT64_C(0x003c003200500070), UINT64_C(0x0040005000400008), UINT64_C(0x0044003200300070), UINT64_C(0x0038004800580024), UINT64_C(0x0048004000200040), UINT64_C(0x003800380058005c),
         UINT64_C(0x0044004e00300010), UINT64_C(0x0040003000400078), UINT64_C(0x003c004e00500010), UINT64_C(0x004800380028005c), UINT64_C(0x0038004000600040), UINT64_C(0x0048004800280024)},
        {UINT64_C(0x0040004000400040), UINT64_C(0x0040004000400044), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400048), UINT64_C(0x0040004200400040), UINT64_C(0x0040004000400044),
         UINT64_C(0x0040004000400040), UINT64_C(0x004000400040003c), UINT64_C(0x0040003e00400040), UINT64_C(0x0040004000400038), UINT64_C(0x0040003e00400040), UINT64_C(0x004000400040003c)}
    }
};

static uint64_t m5_tag_rad64(uint64_t t) {
    return (t < 12ULL) ? 0ULL : ((t < 24ULL) ? 1ULL : ((t < 36ULL) ? 2ULL : ((t < 48ULL) ? 3ULL : 4ULL)));
}

static uint64_t m5_tag_phase64(uint64_t t) {
    return (t < 12ULL) ? t : ((t < 24ULL) ? (t - 12ULL) : ((t < 36ULL) ? (t - 24ULL) : ((t < 48ULL) ? (t - 36ULL) : (t - 48ULL))));
}

static uint64_t m5_phase_diff12(uint64_t pa, uint64_t pb) {
    return (pa <= pb) ? (pb - pa) : ((pb + 12ULL) - pa);
}

static uint64_t m5_inner_re64(const uint8_t u[5], const uint8_t w[5]) {
    uint64_t acc = UINT64_C(0x0040004000400048);
    for (int k = 0; k < 5; k++) {
        uint64_t ra = m5_tag_rad64(u[k]), rb = m5_tag_rad64(w[k]);
        uint64_t dp = m5_phase_diff12(m5_tag_phase64(u[k]), m5_tag_phase64(w[k]));
        acc += RAD_PHASE_RE64[ra][rb][dp];
    }
    return acc;
}

static uint64_t m5_inner_im64(const uint8_t u[5], const uint8_t w[5]) {
    uint64_t acc = UINT64_C(0x0040004000400040);
    for (int k = 0; k < 5; k++) {
        uint64_t ra = m5_tag_rad64(u[k]), rb = m5_tag_rad64(w[k]);
        uint64_t dp = m5_phase_diff12(m5_tag_phase64(u[k]), m5_tag_phase64(w[k]));
        acc += RAD_PHASE_IM64[ra][rb][dp];
    }
    return acc;
}

static uint64_t m5_div_b10_base64(uint64_t base, uint64_t stride, uint64_t word) {
    uint64_t q = 0ULL;
    for (unsigned s = 512u; s >= 1u; s >>= 1u) {
        uint64_t cand = q + (uint64_t)s;
        if (base + stride * cand <= word) q = cand;
    }
    return q;
}

static void m5_unpack_word4(uint64_t word, uint64_t out[4]) {
    uint64_t b3, b2, b1;
    out[3] = m5_div_b10_base64(0ULL, UINT64_C(0x0001000000000000), word);
    b3 = out[3] << 48u;
    out[2] = m5_div_b10_base64(b3, UINT64_C(0x0000000100000000), word);
    b2 = b3 + (out[2] << 32u);
    out[1] = m5_div_b10_base64(b2, UINT64_C(0x0000000000010000), word);
    b1 = b2 + (out[1] << 16u);
    out[0] = m5_div_b10_base64(b1, 1ULL, word);
}

static uint64_t m5_is_orth64(const uint8_t u[5], const uint8_t w[5]) {
    uint64_t z = UINT64_C(0x0180018001800180);
    return (m5_inner_re64(u, w) == z && m5_inner_im64(u, w) == z) ? 1ULL : 0ULL;
}

static uint64_t m5_unbiased_poly64(const uint64_t r[4], const uint64_t im[4]) {
    uint64_t B = 384ULL;
    uint64_t lhs3 = r[0]*r[3] + r[1]*r[2] + im[0]*im[3] + im[1]*im[2] + 4ULL*B*B;
    uint64_t rhs3 = B * (r[0] + r[1] + r[2] + r[3] + im[0] + im[1] + im[2] + im[3]);
    uint64_t lhs1 = r[0]*r[1] + im[0]*im[1] + 12ULL*(r[2]*r[3] + im[2]*im[3]) + 26ULL*B*B;
    uint64_t rhs1 = B * (r[0] + r[1] + im[0] + im[1] + 12ULL*(r[2] + r[3] + im[2] + im[3]));
    uint64_t lhs2 = 2ULL*(r[0]*r[2] + im[0]*im[2]) + r[1]*r[1] + im[1]*im[1]
                  + 12ULL*(r[3]*r[3] + im[3]*im[3]) + 30ULL*B*B;
    uint64_t rhs2 = 2ULL*B * (r[0] + r[1] + r[2] + im[0] + im[1] + im[2] + 12ULL*(r[3] + im[3]));
    uint64_t lhs0 = r[0]*r[0] + im[0]*im[0]
                  + 12ULL*(2ULL*(r[1]*r[3] + im[1]*im[3]) + r[2]*r[2] + im[2]*im[2]) + 74ULL*B*B;
    uint64_t rhs0 = 384ULL + 2ULL*B*(r[0] + im[0] + 12ULL*(r[1] + r[2] + r[3] + im[1] + im[2] + im[3]));
    return (lhs3 == rhs3 && lhs1 == rhs1 && lhs2 == rhs2 && lhs0 == rhs0) ? 1ULL : 0ULL;
}

static uint64_t m5_is_unbiased64(const uint8_t u[5], const uint8_t w[5]) {
    uint64_t r[4], im[4];
    m5_unpack_word4(m5_inner_re64(u, w), r);
    m5_unpack_word4(m5_inner_im64(u, w), im);
    return m5_unbiased_poly64(r, im);
}

static int verify_part4_lean_m5_parity(MuCplx roots48[48][6],
                                       uint8_t orth_mat[48][48],
                                       uint8_t mub_mat[48][48]) {
    for (int i = 0; i < 48; i++) {
        for (int j = 0; j < 48; j++) {
            const uint8_t *cu = CODES48[i];
            const uint8_t *cw = CODES48[j];
            MuCplx ip = vec6_inner(roots48[i], roots48[j]);
            uint64_t re_w = m5_inner_re64(cu, cw);
            uint64_t im_w = m5_inner_im64(cu, cw);
            uint64_t r[4], im[4];
            m5_unpack_word4(re_w, r);
            m5_unpack_word4(im_w, im);
            for (int k = 0; k < 4; k++) {
                if ((ip.re.c[k] % 8) != 0 || (ip.im.c[k] % 8) != 0) return 0;
                if ((int64_t)r[k] - 384 != ip.re.c[k] / 8) return 0;
                if ((int64_t)im[k] - 384 != ip.im.c[k] / 8) return 0;
            }
            if (m5_is_orth64(cu, cw) != (uint64_t)orth_mat[i][j]) return 0;
            if (m5_is_unbiased64(cu, cw) != (uint64_t)mub_mat[i][j]) return 0;
            if (l_GrasslF6Mub_grasslInnerRe64(cu[0], cu[1], cu[2], cu[3], cu[4],
                                              cw[0], cw[1], cw[2], cw[3], cw[4]) != re_w) return 0;
            if (l_GrasslF6Mub_grasslInnerIm64(cu[0], cu[1], cu[2], cu[3], cu[4],
                                              cw[0], cw[1], cw[2], cw[3], cw[4]) != im_w) return 0;
            if (l_GrasslF6Mub_grasslIsOrth64(cu[0], cu[1], cu[2], cu[3], cu[4],
                                             cw[0], cw[1], cw[2], cw[3], cw[4]) != (uint64_t)orth_mat[i][j]) return 0;
            if (l_GrasslF6Mub_grasslIsUnbiased64(cu[0], cu[1], cu[2], cu[3], cu[4],
                                                 cw[0], cw[1], cw[2], cw[3], cw[4]) != (uint64_t)mub_mat[i][j]) return 0;
        }
    }
    return 1;
}

int main(void) {
    MuCplx roots48[48][6];
    uint8_t orth_mat[48][48];
    uint8_t mub_mat[48][48];
    int bases = 0, orth_edges = 0, mub_edges = 0, max_ext = 0;

    printf("=== Pure-Integer ISO C99 Certifier: Grassl F_6 = F_2 (x) F_3 & DFT_6 MUB-6 Core ===\n");
    if (!verify_part1_and_part2(roots48)) {
        fprintf(stderr, "FAIL: Part 1/2 exact Z[mu, i] algebra, CRT DFT_6, or 48-root check failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 & 2 (Z[mu, i] Exact Algebra & CRT): symH(1), DFT_6, 3-MUB witnesses, and 48 distinct Grassl roots certified.\n");

    if (!verify_part3_graph_obstruction(roots48, orth_mat, mub_mat, &bases, &orth_edges, &mub_edges, &max_ext)) {
        fprintf(stderr, "FAIL: Part 3 16-basis / 19th-state graph obstruction check failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Exact 48-Root Graph): bases=%d, orth_edges=%d, mub_edges=%d, max_ext_clique=%d (< 6 -> no 19th state & no 4th MUB).\n",
           bases, orth_edges, mub_edges, max_ext);

    if (!verify_part4_lean_m5_parity(roots48, orth_mat, mub_mat)) {
        fprintf(stderr, "FAIL: Part 4 Lean 4.36.0 M5 64-bit SWAR / zero-division parity check failed!\n");
        return 1;
    }
    printf("[PASS] Part 4 (Lean 4.36.0 M5 64-bit SWAR & Zero-Division Kernel Parity): 2,304/2,304 pairs match Z[mu, i], the C99 oracle and the unmodified Lean kernels bit-for-bit.\n");
    return 0;
}
