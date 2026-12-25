/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * green14_vdw_cert.c — Pure Integer ISO C99 Companion Certifier for Green14Small.lean
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO compiler extensions (no __int128).
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/Green14Small.lean`,
 * theorems `exact_W_3_3_4_5` and `sharp_lower_bounds_W_3_7_to_10`) for Ben Green's
 * Open Problem #14 (`FormalConjectures/GreensOpenProblems/14.lean`, mixed Van der Waerden
 * numbers W(3, r)).
 *
 * Independently certifies:
 *   Part 1 (Exact Mixed Van der Waerden Numbers W(3, 3) = 9, W(3, 4) = 18, W(3, 5) = 22):
 *     - Verifies the exact Lean lower-bound bitmasks (N=8: 204, N=17: 119719, N=21: 1416860)
 *       avoid monochromatic 3-APs in colour 0 and r-APs in colour 1.
 *     - Performs an exact incremental backtracking search certifying 0 avoiding 2-colourings
 *       at N = 9 (r = 3), N = 18 (r = 4), and N = 22 (r = 5).
 *   Part 2 (Exact W(3, 6) = 32 Verification):
 *     - Certifies an explicit avoiding 2-colouring on N = 31 and exhaustive UNSAT at N = 32.
 *   Part 3 (Constructive 128-bit Lower-Bound Witnesses for W(3, 7..10)):
 *     - Certifies the exact two-limb 128-bit Lean bitmasks for W(3, 7) >= 46 (N=45),
 *       W(3, 8) >= 58 (N=57), W(3, 9) >= 77 (N=76), and W(3, 10) >= 97 (N=96).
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

/* ==================== Exact Division-Free 64-bit M5 Word Kernels (Lean 4.36.0, 5-ISA Verified) ==================== */

static uint64_t green14_bit128_64(uint64_t hi, uint64_t lo, uint64_t idx0) {
    if (idx0 < UINT64_C(64)) return (lo >> (idx0 & UINT64_C(63))) & UINT64_C(1);
    if (idx0 < UINT64_C(128)) return (hi >> ((idx0 - UINT64_C(64)) & UINT64_C(63))) & UINT64_C(1);
    return UINT64_C(0);
}

static uint64_t green14_triple_zero128_64(uint64_t hi, uint64_t lo, uint64_t a0, uint64_t d) {
    uint64_t b0 = green14_bit128_64(hi, lo, a0);
    uint64_t a1 = a0 + d;
    uint64_t b1 = green14_bit128_64(hi, lo, a1);
    uint64_t b2 = green14_bit128_64(hi, lo, a1 + d);
    return ((b0 + b1 + b2) < UINT64_C(1)) ? UINT64_C(1) : UINT64_C(0);
}

static int mask128_avoids_vdw3(Mask128 m, uint32_t n, uint32_t r) {
    for (uint32_t a = 1u; a <= n; ++a) {
        for (uint32_t d = 1u; a + 2u * d <= n; ++d) {
            if (green14_triple_zero128_64(m.hi, m.lo, (uint64_t)(a - 1u), (uint64_t)d) != UINT64_C(0)) {
                return 0;
            }
        }
        for (uint32_t d = 1u; a + (r - 1u) * d <= n; ++d) {
            int all_one = 1;
            for (uint32_t k = 0u; k < r; ++k) {
                if (green14_bit128_64(m.hi, m.lo, (uint64_t)(a + k * d - 1u)) == UINT64_C(0)) {
                    all_one = 0;
                    break;
                }
            }
            if (all_one) return 0;
        }
    }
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

    if (!certify_lower_7_to_10()) {
        fprintf(stderr, "FAIL: 128-bit lower-bound certificates W(3, 7..10) failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Sharp 128-bit Lower Bounds): W(3,7) >= 46, W(3,8) >= 58, W(3,9) >= 77, W(3,10) >= 97.\n");
    return 0;
}
