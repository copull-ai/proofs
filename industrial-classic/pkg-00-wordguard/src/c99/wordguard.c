/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Handwritten reference implementation for arithmetic model tests.
   The compiler and harness are trusted for execution. The Lean proof
   does not certify compiler output equivalence, hardware constant-time
   behavior or physical memory erasure. */
#include "wordguard.h"

uint32_t wg_equal_mask(uint32_t a, uint32_t b) {
    const uint32_t d = a ^ b;
    const uint32_t low = (d | (d >> 16)) & 65535u;
    const uint32_t half = (uint32_t)(low - 1u) >> 16;
    return half | (half << 16);
}

uint32_t wg_choose(uint32_t a, uint32_t b, uint32_t x, uint32_t y) {
    const uint32_t d = a ^ b;
    const uint32_t low = (d | (d >> 16)) & 65535u;
    const uint32_t half = (uint32_t)(low - 1u) >> 16;
    const uint32_t mask = half | (half << 16);
    return y ^ ((x ^ y) & mask);
}

uint32_t wg_erase_word(uint32_t x) {
    (void)x;
    return 0u;
}

uint32_t wg_scan(uint32_t x, uint32_t y, const uint32_t *a, const uint32_t *b, size_t n) {
    uint32_t state = x;
    for (size_t i = 0; i < n; ++i) {
        state = wg_choose(a[i], b[i], state, y);
    }
    return state;
}

void wg_wipe(volatile uint32_t *p, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        p[i] = 0u;
    }
}
