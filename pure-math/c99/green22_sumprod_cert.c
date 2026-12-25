/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * green22_sumprod_cert.c — Pure Integer ISO C99 Companion Certifier for Green22Two & Green22Three
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries.
 *
 * Companion to the zero-axiom Lean 4.36.0 proofs (`pure-math/proof/Green22Two.lean`,
 * `pure-math/proof/Green22Three.lean`, and `pure-math/proof/Green22Formal.lean`) for
 * Ben Green's Open Problem #22 (`FormalConjectures/GreensOpenProblems/22.lean`):
 * monochromatic {x + y, x * y} thresholds N_0(r) over integers x, y >= 3.
 *
 * Independently certifies:
 *   Part 1 (One Colour: N_0(1) = 9):
 *     - No admissible pair x, y >= 3 has x * y <= 8; witness (3, 3) forces N = 9.
 *   Part 2 (Two Colours: N_0(2) = 54):
 *     - Exact 64-bit Lean bitmask `0x1f359b5b200380ULL` 2-colours {1..53} with 0 monochromatic
 *       (x + y, x * y) pairs (x, y >= 3, x * y <= 53).
 *     - At N = 54, the 9 admissible pairs (3,7), (4,6), (3,8), (5,6), (3,10), (4,9), (3,12),
 *       (6,9), (3,18) form the 9-vertex odd cycle 21-10-24-11-30-13-36-15-54-21; exhaustive
 *       check of all 2^9 = 512 2-colourings confirms 0 avoiding colourings.
 *   Part 3 (Three Colours: N_0(3) >= 774):
 *     - Decodes the exact 9-limb base-4 Lean witness for {1..773} (539 of colour 0,
 *       177 of colour 1, 57 of colour 2) and verifies 0 monochromatic (x + y, x * y) pairs
 *       across all x, y >= 3 with x * y <= 773.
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

/* ==================== Exact Division-Free 64-bit M5 Word Kernels (Lean 4.36.0, 5-ISA Verified) ==================== */

static uint8_t green22_u64_ne(uint64_t a, uint64_t b) {
    return (a < b) ? 1u : (uint8_t)(b < a);
}

static uint64_t green22_avoids_pair53_64(uint64_t mask53, uint64_t x, uint64_t y) {
    uint64_t cs = (mask53 >> ((x + y) & UINT64_C(63))) & UINT64_C(1);
    uint64_t cp = (mask53 >> ((x * y) & UINT64_C(63))) & UINT64_C(1);
    return green22_u64_ne(cs, cp) ? UINT64_C(1) : UINT64_C(0);
}

static uint64_t green22_decode_base4_mod3_64(uint64_t limb_val, uint64_t shift_bits) {
    uint64_t d = (limb_val >> (shift_bits & UINT64_C(63))) & UINT64_C(3);
    return (d < UINT64_C(3)) ? d : UINT64_C(0);
}

static int certify_n0_two_lower53(uint32_t *pairs_checked_out) {
    static const uint64_t MASK53 = UINT64_C(0x001f359b5b200380);
    uint32_t checked = 0u;
    for (uint32_t x = 3u; x * 3u <= 53u; ++x) {
        for (uint32_t y = 3u; x * y <= 53u; ++y) {
            checked++;
            if (green22_avoids_pair53_64(MASK53, (uint64_t)x, (uint64_t)y) == UINT64_C(0)) return 0;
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
    for (uint32_t mask = 0u; mask < 512u; ++mask) {
        int avoids = 1;
        for (size_t e = 0u; e < 9u; ++e) {
            uint32_t cu = (mask >> EDGE_ENDPOINTS[e][0]) & 1u;
            uint32_t cv = (mask >> EDGE_ENDPOINTS[e][1]) & 1u;
            if (cu == cv) {
                avoids = 0;
                break;
            }
        }
        if (avoids) return 0;
    }
    return 1;
}

static uint32_t colour773_lean(uint32_t i) {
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
    if (word_idx >= 9u) return 0u;
    return (uint32_t)green22_decode_base4_mod3_64(LIMBS[word_idx], (uint64_t)shift);
}

static int certify_n0_three_lower773(uint32_t counts_out[3], uint32_t *pairs_checked_out) {
    uint32_t checked = 0u;
    counts_out[0] = 0u;
    counts_out[1] = 0u;
    counts_out[2] = 0u;

    for (uint32_t i = 1u; i <= 773u; ++i) {
        uint32_t c = colour773_lean(i);
        if (c >= 3u) return 0;
        counts_out[c]++;
    }
    if (counts_out[0] != 539u || counts_out[1] != 177u || counts_out[2] != 57u) return 0;

    for (uint32_t x = 3u; x * 3u <= 773u; ++x) {
        for (uint32_t y = 3u; x * y <= 773u; ++y) {
            checked++;
            if (colour773_lean(x + y) == colour773_lean(x * y)) return 0;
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
    printf("[PASS] Part 2 (2 Colours): N_0(2) = 54 certified (N=53 mask 0x1f359b5b200380 avoids %u pairs; N=54 9-cycle forces 512/512).\n",
           pairs53);

    if (!certify_n0_three_lower773(counts773, &pairs773)) {
        fprintf(stderr, "FAIL: N_0(3) >= 774 verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (3 Colours): N_0(3) >= 774 certified (N=773 witness colours=[%u,%u,%u] avoids all %u pairs).\n",
           counts773[0], counts773[1], counts773[2], pairs773);
    return 0;
}
