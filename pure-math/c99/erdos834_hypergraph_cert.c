/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * erdos834_hypergraph_cert.c — Pure Integer ISO C99 Companion Certifier for E834.lean
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries.
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/E834.lean`,
 * theorem `CriticalTriples.erdos_834_ii`) for Erdos Problem #834(ii)
 * (`FormalConjectures/ErdosProblems/834.lean`, R. Li arXiv:2512.24850 Appendix A).
 *
 * Independently certifies on the explicit 9-vertex, 22-edge 3-uniform hypergraph H:
 *   1. Pairwise distinctness of all 22 hyperedges and exact 3-uniformity on {0..8}.
 *   2. Minimum vertex degree >= 7 across all 9 vertices.
 *   3. Proper 3-colourability via the exact Lean witness masks (a = 1, b = 30).
 *   4. Non-2-colourability via exhaustive sweep of all 2^9 = 512 vertex 2-colourings.
 *   5. Full edge-criticality: deleting any single edge e in {0..21} admits a proper 2-colouring.
 *   6. Full vertex-criticality: deleting any single vertex v in {0..8} admits a proper 2-colouring.
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror erdos834_hypergraph_cert.c -o erdos834_hypergraph_cert
 *   ./erdos834_hypergraph_cert
 */

#include <stdint.h>
#include <stdio.h>

#define E834_NV 9u
#define E834_NE 22u
#define EDGE3(i, j, k) ((uint32_t)((1u << ((i) - 1u)) | (1u << ((j) - 1u)) | (1u << ((k) - 1u))))

static const uint32_t E834_EDGES[E834_NE] = {
    EDGE3(1u, 2u, 3u), EDGE3(1u, 2u, 9u), EDGE3(1u, 3u, 8u), EDGE3(1u, 4u, 6u),
    EDGE3(1u, 4u, 8u), EDGE3(1u, 4u, 9u), EDGE3(1u, 5u, 7u), EDGE3(1u, 5u, 8u),
    EDGE3(1u, 5u, 9u), EDGE3(1u, 6u, 7u), EDGE3(2u, 3u, 6u), EDGE3(2u, 3u, 7u),
    EDGE3(2u, 4u, 9u), EDGE3(2u, 5u, 9u), EDGE3(2u, 6u, 7u), EDGE3(3u, 4u, 8u),
    EDGE3(3u, 5u, 8u), EDGE3(3u, 6u, 7u), EDGE3(4u, 6u, 8u), EDGE3(4u, 6u, 9u),
    EDGE3(5u, 7u, 8u), EDGE3(5u, 7u, 9u)
};

static uint32_t popcount9(uint32_t x) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < E834_NV; ++i) {
        c += (x >> i) & 1u;
    }
    return c;
}

static int certify_structure_and_degrees(uint32_t *min_deg_out) {
    uint32_t min_deg = E834_NE;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if (E834_EDGES[i] >= (1u << E834_NV) || popcount9(E834_EDGES[i]) != 3u) return 0;
        for (uint32_t j = i + 1u; j < E834_NE; ++j) {
            if (E834_EDGES[i] == E834_EDGES[j]) return 0;
        }
    }
    for (uint32_t v = 0u; v < E834_NV; ++v) {
        uint32_t deg = 0u;
        for (uint32_t i = 0u; i < E834_NE; ++i) {
            if ((E834_EDGES[i] & (1u << v)) != 0u) deg++;
        }
        if (deg < min_deg) min_deg = deg;
    }
    *min_deg_out = min_deg;
    return (min_deg >= 7u) ? 1 : 0;
}

/* ==================== Exact Division-Free 64-bit M5 Word Kernels (Lean 4.36.0, 5-ISA Verified) ==================== */

static uint8_t e834_u64_ne(uint64_t a, uint64_t b) {
    return (a < b) ? 1u : (uint8_t)(b < a);
}

static uint64_t e834_proper_two_edge64(uint64_t edge_mask, uint64_t blue_mask) {
    uint64_t inter = edge_mask & blue_mask;
    if (!e834_u64_ne(inter, UINT64_C(0))) return UINT64_C(0);
    return e834_u64_ne(inter, edge_mask) ? UINT64_C(1) : UINT64_C(0);
}

static uint64_t e834_proper_three_edge64(uint64_t edge_mask, uint64_t a_mask, uint64_t b_mask) {
    uint64_t ab = a_mask | b_mask;
    if (!e834_u64_ne(edge_mask & a_mask, edge_mask)) return UINT64_C(0);
    if (!e834_u64_ne(edge_mask & b_mask, edge_mask)) return UINT64_C(0);
    return e834_u64_ne(edge_mask & ab, UINT64_C(0)) ? UINT64_C(1) : UINT64_C(0);
}

static int is_proper_two_sub(uint32_t active_edge_mask, uint32_t blue) {
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if ((active_edge_mask & (1u << i)) != 0u) {
            if (e834_proper_two_edge64((uint64_t)E834_EDGES[i], (uint64_t)blue) == UINT64_C(0)) {
                return 0;
            }
        }
    }
    return 1;
}

static int find_two_colouring(uint32_t active_edge_mask, uint32_t *witness_out) {
    for (uint32_t blue = 0u; blue < (1u << E834_NV); ++blue) {
        if (is_proper_two_sub(active_edge_mask, blue)) {
            if (witness_out) *witness_out = blue;
            return 1;
        }
    }
    return 0;
}

static int certify_proper_three_witness(uint32_t a, uint32_t b) {
    if ((a & b) != 0u || a >= (1u << E834_NV) || b >= (1u << E834_NV)) return 0;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if (e834_proper_three_edge64((uint64_t)E834_EDGES[i], (uint64_t)a, (uint64_t)b) == UINT64_C(0)) {
            return 0;
        }
    }
    return 1;
}

static int certify_edge_and_vertex_criticality(void) {
    uint32_t all_edges = (1u << E834_NE) - 1u;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t sub = all_edges & ~(1u << i);
        if (!find_two_colouring(sub, NULL)) return 0;
    }
    for (uint32_t v = 0u; v < E834_NV; ++v) {
        uint32_t sub = 0u;
        for (uint32_t i = 0u; i < E834_NE; ++i) {
            if ((E834_EDGES[i] & (1u << v)) == 0u) sub |= (1u << i);
        }
        if (!find_two_colouring(sub, NULL)) return 0;
    }
    return 1;
}

int main(void) {
    uint32_t min_deg = 0u;
    uint32_t all_edges = (1u << E834_NE) - 1u;

    printf("=== Pure-Integer ISO C99 Certifier: Erdos Problem #834(ii) 3-Critical Hypergraph ===\n");
    if (!certify_structure_and_degrees(&min_deg)) {
        fprintf(stderr, "FAIL: 3-uniformity, distinctness, or min-degree >= 7 check failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (3-Uniformity & Minimum Degree): V=9, E=22 distinct triples, min_degree=%u (>= 7).\n",
           min_deg);

    if (!certify_proper_three_witness(1u, 30u)) {
        fprintf(stderr, "FAIL: 3-colouring witness (a=1, b=30) failed!\n");
        return 1;
    }
    if (find_two_colouring(all_edges, NULL)) {
        fprintf(stderr, "FAIL: hypergraph unexpectedly admits a 2-colouring!\n");
        return 1;
    }
    printf("[PASS] Part 2 (Chromatic Number chi(H) = 3): witness (a=1, b=30) valid; 0 / 512 proper 2-colourings.\n");

    if (!certify_edge_and_vertex_criticality()) {
        fprintf(stderr, "FAIL: edge- or vertex-criticality failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Full Criticality): all 22 single-edge deletions and all 9 single-vertex deletions are 2-colourable.\n");
    return 0;
}
