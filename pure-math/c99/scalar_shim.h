/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Handwritten scalar adapter for the accompanying C examples.
   Part of the trusted computing base for running those examples.
   No allocation, reference counts or general Lean Nat / Int semantics. */
#ifndef COPULL_SCALAR_SHIM_H
#define COPULL_SCALAR_SHIM_H
/* The required exact-width uint8_t type implies eight-bit bytes. */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#define COPULL_HD
#if defined(__GNUC__) || defined(__clang__)
#define COPULL_NOINLINE __attribute__((noinline))
#else
#define COPULL_NOINLINE
#endif
#if defined(__GNUC__) || defined(__clang__)
#define COPULL_OPTIONAL __attribute__((unused))
#else
#define COPULL_OPTIONAL
#endif
#define COPULL_SCALAR_DEV_INLINE static COPULL_HD inline
#define COPULL_SCALAR_DEV_LARGE static COPULL_OPTIONAL COPULL_HD
#ifdef COPULL_SCALAR_OBJECT_MODE
#define COPULL_SCALAR_EXPORT_INLINE COPULL_HD
#define COPULL_SCALAR_EXPORT_LARGE COPULL_HD
#else
#define COPULL_SCALAR_EXPORT_INLINE COPULL_SCALAR_DEV_INLINE
#define COPULL_SCALAR_EXPORT_LARGE COPULL_SCALAR_DEV_LARGE
#endif
#define COPULL_PRIM static COPULL_HD inline
#define LEAN_LIKELY(x) (x)
#define LEAN_UNLIKELY(x) (x)
/* These are residues, never pointers to runtime objects. Only fixed-width
   scalar fragments are supported. Policy for Int and Nat conversions:
   retain the low 64 bits, narrow only at the destination word width. */
typedef uint64_t lean_obj_res;
typedef uint64_t lean_obj_arg;
typedef uint64_t b_lean_obj_arg;
#define lean_obj_once(loc, tok, init) ((init)())
#define lean_uint8_once(loc, tok, init) ((init)())
#define lean_uint16_once(loc, tok, init) ((init)())
#define lean_uint32_once(loc, tok, init) ((init)())
#define lean_uint64_once(loc, tok, init) ((init)())
#define lean_usize_once(loc, tok, init) ((init)())
COPULL_PRIM uint64_t copull_scalar_cstr_to_u64(const char *s) {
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
        if (d >= base) return 0u;
        n = n * base + d;
    }
    return n;
}
COPULL_PRIM lean_obj_res lean_box(uint64_t a) { return a; }
COPULL_PRIM lean_obj_res lean_unsigned_to_nat(unsigned a) { return lean_box((uint64_t)a); }
COPULL_PRIM lean_obj_res lean_cstr_to_nat(const char *s) { return lean_box(copull_scalar_cstr_to_u64(s)); }
COPULL_PRIM lean_obj_res lean_nat_to_int(lean_obj_arg a) { return a; }
COPULL_PRIM lean_obj_res lean_int_neg(b_lean_obj_arg a) { return lean_box(UINT64_C(0) - a); }
COPULL_PRIM lean_obj_res lean_nat_shiftr(b_lean_obj_arg a, b_lean_obj_arg k) {
    return lean_box(k < 64u ? a >> k : UINT64_C(0));
}
#define COPULL_COMMON(N,T,W) \
COPULL_PRIM T lean_##N##_of_nat(b_lean_obj_arg a) { return (T)a; } \
COPULL_PRIM T lean_##N##_add(T a, T b) { return (T)((uint64_t)a + b); } \
COPULL_PRIM T lean_##N##_sub(T a, T b) { return (T)((uint64_t)a - b); } \
COPULL_PRIM T lean_##N##_mul(T a, T b) { return (T)((uint64_t)a * b); } \
COPULL_PRIM T lean_##N##_neg(T a) { return (T)(UINT64_C(0) - (uint64_t)a); } \
COPULL_PRIM T lean_##N##_land(T a, T b) { return (T)(a & b); } \
COPULL_PRIM T lean_##N##_lor(T a, T b) { return (T)(a | b); } \
COPULL_PRIM T lean_##N##_xor(T a, T b) { return (T)(a ^ b); } \
COPULL_PRIM T lean_##N##_complement(T a) { return (T)~((uint64_t)a); } \
COPULL_PRIM T lean_##N##_shift_left(T a, T b) { return (T)(((uint64_t)a) << (b & (W-1U))); } \
COPULL_PRIM uint8_t lean_##N##_dec_eq(T a, T b) { return (uint8_t)(a == b); }
#define COPULL_UNSIGNED(N,T,W) \
COPULL_COMMON(N,T,W) \
COPULL_PRIM lean_obj_res lean_##N##_to_nat(T a) { return lean_box((uint64_t)a); } \
COPULL_PRIM T lean_##N##_of_nat_mk(lean_obj_arg a) { return lean_##N##_of_nat(a); } \
COPULL_PRIM T lean_##N##_div(T a, T b) { return (T)(b ? a / b : 0); } \
COPULL_PRIM T lean_##N##_mod(T a, T b) { return (T)(b ? a % b : a); } \
COPULL_PRIM T lean_##N##_shift_right(T a, T b) { return (T)(a >> (b & (W-1U))); } \
COPULL_PRIM uint8_t lean_##N##_dec_lt(T a, T b) { return (uint8_t)(a < b); } \
COPULL_PRIM uint8_t lean_##N##_dec_le(T a, T b) { return (uint8_t)(a <= b); } \
COPULL_PRIM uint8_t lean_##N##_to_uint8(T a) { return (uint8_t)a; } \
COPULL_PRIM uint16_t lean_##N##_to_uint16(T a) { return (uint16_t)a; } \
COPULL_PRIM uint32_t lean_##N##_to_uint32(T a) { return (uint32_t)a; } \
COPULL_PRIM uint64_t lean_##N##_to_uint64(T a) { return (uint64_t)a; } \
COPULL_PRIM size_t lean_##N##_to_usize(T a) { return (size_t)a; }
#define COPULL_SIGNED(N,T,W) \
COPULL_COMMON(N,T,W) \
COPULL_PRIM T lean_##N##_of_int(b_lean_obj_arg a) { return (T)a; } \
COPULL_PRIM T copull_##N##_mask(T a) { return (T)(UINT64_C(0) - (a >> (W-1U))); } \
COPULL_PRIM T lean_##N##_abs(T a) { return copull_##N##_mask(a) ? lean_##N##_neg(a) : a; } \
COPULL_PRIM T lean_##N##_div(T a, T b) { if (!b) return 0; T q = (T)(lean_##N##_abs(a) / lean_##N##_abs(b)); return copull_##N##_mask((T)(a ^ b)) ? lean_##N##_neg(q) : q; } \
COPULL_PRIM T lean_##N##_mod(T a, T b) { return lean_##N##_sub(a, lean_##N##_mul(b, lean_##N##_div(a,b))); } \
COPULL_PRIM T lean_##N##_shift_right(T a, T b) { T m = copull_##N##_mask(a); return (T)(((a ^ m) >> (b & (W-1U))) ^ m); } \
COPULL_PRIM uint8_t lean_##N##_dec_lt(T a, T b) { return copull_##N##_mask((T)(a ^ b)) ? (uint8_t)(a > b) : (uint8_t)(a < b); } \
COPULL_PRIM uint8_t lean_##N##_dec_le(T a, T b) { return (uint8_t)(!lean_##N##_dec_lt(b,a)); }
COPULL_UNSIGNED(uint8, uint8_t, 8)
COPULL_UNSIGNED(uint16, uint16_t, 16)
COPULL_UNSIGNED(uint32, uint32_t, 32)
COPULL_UNSIGNED(uint64, uint64_t, 64)
COPULL_UNSIGNED(usize, size_t, ((unsigned)(sizeof(size_t)*8u)))
COPULL_SIGNED(int8, uint8_t, 8)
COPULL_SIGNED(int16, uint16_t, 16)
COPULL_SIGNED(int32, uint32_t, 32)
COPULL_SIGNED(int64, uint64_t, 64)
COPULL_SIGNED(isize, size_t, ((unsigned)(sizeof(size_t)*8u)))
COPULL_PRIM uint32_t lean_bool_to_uint32(uint8_t a) { return (uint32_t)(a & 1U); }
COPULL_PRIM uint64_t lean_bool_to_uint64(uint8_t a) { return (uint64_t)(a & 1U); }
#undef COPULL_UNSIGNED
#undef COPULL_SIGNED
#undef COPULL_COMMON
#undef COPULL_PRIM
#endif
