/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Handwritten reference implementation for arithmetic model tests.
   The compiler and harness are trusted for execution. The Lean proof
   does not certify compiler output equivalence, hardware constant-time
   behavior or physical memory erasure. */
#include <stdint.h>

/* a is the previous code, b the target, c and d the rise and fall permits.
   Each strict comparison makes its selected arithmetic safe at both rails. */
uint32_t copull_word(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    return a < b ? (c != 0u ? a + 1u : a)
         : b < a ? (d != 0u ? a - 1u : a)
         : a;
}
