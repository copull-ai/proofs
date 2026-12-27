/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Shared exact-integer 128-bit and 64-bit helper arithmetic for independent
 * C99 edition oracles (`copull_u128.h`). Strictly ISO C99, zero UB.
 */

#ifndef COPULL_U128_H
#define COPULL_U128_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t hi;
    uint64_t lo;
} U128;

static U128 u128_from64(uint64_t x) {
    U128 r;
    r.hi = 0u;
    r.lo = x;
    return r;
}

static U128 u128_add(U128 a, U128 b) {
    U128 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (uint64_t)(r.lo < a.lo);
    return r;
}

static U128 u128_add64(uint64_t a, uint64_t b) {
    U128 r;
    r.lo = a + b;
    r.hi = (uint64_t)(r.lo < a);
    return r;
}

static U128 u128_mul64(uint64_t a, uint64_t b) {
    uint64_t a0 = a & UINT64_C(0xffffffff);
    uint64_t a1 = a >> 32u;
    uint64_t b0 = b & UINT64_C(0xffffffff);
    uint64_t b1 = b >> 32u;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32u) + (p01 & UINT64_C(0xffffffff)) + (p10 & UINT64_C(0xffffffff));
    U128 r;
    r.lo = (p00 & UINT64_C(0xffffffff)) | (mid << 32u);
    r.hi = p11 + (p01 >> 32u) + (p10 >> 32u) + (mid >> 32u);
    return r;
}

static int u128_cmp(U128 a, U128 b) {
    if (a.hi != b.hi) return a.hi < b.hi ? -1 : 1;
    if (a.lo != b.lo) return a.lo < b.lo ? -1 : 1;
    return 0;
}

static U128 u128_divmod64(U128 a, uint64_t d, uint64_t *rem_out) {
    U128 q = {0u, 0u};
    uint64_t r = 0u;
    int bit;
    for (bit = 127; bit >= 0; --bit) {
        uint64_t next_bit = (bit >= 64) ? ((a.hi >> (unsigned)(bit - 64)) & 1u)
                                        : ((a.lo >> (unsigned)bit) & 1u);
        uint64_t carry = r >> 63u;
        r = (r << 1u) | next_bit;
        if (carry || r >= d) {
            r -= d;
            if (bit >= 64) q.hi |= (UINT64_C(1) << (unsigned)(bit - 64));
            else q.lo |= (UINT64_C(1) << (unsigned)bit);
        }
    }
    if (rem_out) *rem_out = r;
    return q;
}

static uint64_t u64_abs_diff(uint64_t a, uint64_t b) {
    return a >= b ? (a - b) : (b - a);
}

static uint64_t u64_monus(uint64_t a, uint64_t b) {
    return a >= b ? (a - b) : 0u;
}

static uint64_t u64_min(uint64_t a, uint64_t b) {
    return a <= b ? a : b;
}

static uint64_t u64_max(uint64_t a, uint64_t b) {
    return a >= b ? a : b;
}

static void oracle_abort(const char *name) {
    fprintf(stderr, "unknown oracle entry: %s\n", name ? name : "(null)");
    exit(2);
}

/* Silence unused helper warnings cleanly in every translation unit. */
static void oracle_use_helpers(void) {
    (void)u128_from64; (void)u128_add; (void)u128_add64;
    (void)u128_mul64; (void)u128_cmp; (void)u128_divmod64;
    (void)u64_abs_diff; (void)u64_monus; (void)u64_min; (void)u64_max;
}

#endif /* COPULL_U128_H */
