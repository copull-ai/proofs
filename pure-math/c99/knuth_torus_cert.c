/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * knuth_torus_cert.c — Pure Integer ISO C99 Companion Certifier for Knuth.lean
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries, ZERO division
 * or modulo operators inside the 64-bit router kernel mirroring Lean 4.36.0.
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/Knuth.lean`,
 * theorem `directed_torus_three_hamiltonian_cycles_iff`) resolving Donald E. Knuth's
 * 2026 problem on decomposing all 3*m^3 directed edges of the 3D directed torus
 * (Z / mZ)^3 into three arc-disjoint directed Hamiltonian cycles of length m^3:
 *
 *   HasThreeHamiltonianCycles(m)  <==>  m >= 3   (for all integers m >= 2).
 *
 * Independently certifies:
 *   Part 1 (Exhaustive m = 2 Impossibility):
 *     - Sweeps all (3!)^8 = 1,679,616 local arc-colour permutations on (Z / 2Z)^3
 *       with zero symmetry reductions and confirms 0 valid decompositions.
 *   Part 2 (Division-Free Lean 4.36.0 Router across Odd AND Even m >= 3):
 *     - Executes the division-free 64-bit scalar router `knuth_torus_step64`
 *       mirroring Lean 4.36.0 (`torusStep64` in `Knuth.lean`) across odd moduli (m = 3, 5, 7, 9, 11) and
 *       previously-open even moduli (m = 4, 6, 8, 10, 12, 16, 24, 32), verifying:
 *         (a) Bijective local dispatch of {+e_0, +e_1, +e_2} at all m^3 vertices
 *             (exact partition of all 3*m^3 directed torus arcs);
 *         (b) Single-orbit period-m^3 Hamiltonian cycle for each colour c in {0,1,2}.
 *   Part 3 (Interactive CLI):
 *     - Run `./knuth_torus_cert [m1 m2 ...]` to certify any custom modulus m >= 3.
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror knuth_torus_cert.c -o knuth_torus_cert
 *   ./knuth_torus_cert
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* ==================== Division-Free 64-bit Router (Mirrors Lean 4.36.0 M5 Core) ==================== */

static uint8_t knuth_u64_eq(uint64_t a, uint64_t b) {
    if (a < b) return 0u;
    if (b < a) return 0u;
    return 1u;
}

static uint8_t knuth_u64_is_odd(uint64_t m) {
    return (uint8_t)(0ULL < (m << 63u));
}

static uint64_t knuth_inc_mod64(uint64_t m, uint64_t x) {
    uint64_t x1 = x + 1ULL;
    return knuth_u64_eq(x1, m) ? 0ULL : x1;
}

static uint64_t knuth_add_mod64(uint64_t m, uint64_t a, uint64_t b) {
    uint64_t ab = a + b;
    return (ab < m) ? ab : (ab - m);
}

static uint64_t knuth_pick3(uint64_t c, uint64_t d0, uint64_t d1, uint64_t d2) {
    if (c < 1ULL) return d0;
    if (c < 2ULL) return d1;
    return d2;
}

static uint64_t knuth_perm_dir64(uint64_t p, uint64_t c) {
    if (p < 1ULL) return knuth_pick3(c, 0ULL, 1ULL, 2ULL);
    if (p < 2ULL) return knuth_pick3(c, 0ULL, 2ULL, 1ULL);
    if (p < 3ULL) return knuth_pick3(c, 1ULL, 0ULL, 2ULL);
    if (p < 4ULL) return knuth_pick3(c, 1ULL, 2ULL, 0ULL);
    if (p < 5ULL) return knuth_pick3(c, 2ULL, 0ULL, 1ULL);
    return knuth_pick3(c, 2ULL, 1ULL, 0ULL);
}

static uint64_t knuth_l_star_perm64(uint64_t m, uint64_t i, uint64_t j) {
    uint64_t m1 = m - 1ULL;
    if (!knuth_u64_eq(i, m1)) {
        uint64_t m2 = m - 2ULL;
        if (!knuth_u64_eq(j, m1)) {
            if (!knuth_u64_eq(i + j, m2)) return 0ULL;
            return knuth_u64_eq(i, m2) ? 3ULL : 2ULL;
        }
        if (knuth_u64_eq(i, 0ULL)) return 3ULL;
        return knuth_u64_eq(i, m2) ? 4ULL : 5ULL;
    }
    if (knuth_u64_eq(j, 0ULL)) return 4ULL;
    return knuth_u64_eq(j, m1) ? 5ULL : 1ULL;
}

static uint64_t knuth_route_perm64(uint64_t m, uint64_t i, uint64_t j, uint64_t k) {
    uint64_t s = knuth_add_mod64(m, knuth_add_mod64(m, i, j), k);
    uint64_t m1 = m - 1ULL;
    if (!knuth_u64_is_odd(m)) {
        if (!knuth_u64_eq(m, 4ULL)) {
            uint64_t m2 = m - 2ULL;
            if (knuth_u64_eq(s, 0ULL)) return knuth_l_star_perm64(m, i, j);
            if (knuth_u64_eq(s, 1ULL)) return knuth_u64_eq(k, 2ULL) ? 1ULL : 3ULL;
            if (knuth_u64_eq(s, 2ULL)) return knuth_u64_eq(i, m2) ? 1ULL : 0ULL;
            if (knuth_u64_eq(s, 3ULL)) return knuth_u64_eq(j, m2) ? 5ULL : 0ULL;
            if (knuth_u64_eq(s, 4ULL)) return knuth_u64_eq(i, 0ULL) ? 1ULL : 0ULL;
            return 0ULL;
        }
        if (knuth_u64_eq(s, 0ULL)) return knuth_l_star_perm64(m, i, j);
        return knuth_u64_eq(s, 1ULL) ? 3ULL : 4ULL;
    }
    if (knuth_u64_eq(s, 0ULL)) return 0ULL;
    if (knuth_u64_eq(s, m1)) return knuth_u64_eq(i, 0ULL) ? 3ULL : 5ULL;
    return knuth_u64_eq(i, m1) ? 2ULL : 4ULL;
}

static uint64_t knuth_torus_step64(uint64_t m, uint64_t c, uint64_t i, uint64_t j, uint64_t k) {
    uint64_t p = knuth_route_perm64(m, i, j, k);
    uint64_t a = knuth_perm_dir64(p, c);
    uint64_t ni = (a < 1ULL) ? knuth_inc_mod64(m, i) : i;
    uint64_t nj = knuth_u64_eq(a, 1ULL) ? knuth_inc_mod64(m, j) : j;
    uint64_t nk = knuth_u64_eq(a, 2ULL) ? knuth_inc_mod64(m, k) : k;
    return (ni << 40u) + (nj << 20u) + nk;
}

/* ==================== Part 1: Exhaustive m = 2 Refutation ((3!)^8 = 1,679,616) ==================== */

static int m2_colour_is_8cycle(const uint8_t perm_at[8], uint32_t c) {
    static const uint8_t PERM_TABLE[6][3] = {
        {0u, 1u, 2u}, {0u, 2u, 1u}, {1u, 0u, 2u},
        {1u, 2u, 0u}, {2u, 0u, 1u}, {2u, 1u, 0u}
    };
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
        for (uint64_t j = 0ULL; j < m; ++j) {
            for (uint64_t k = 0ULL; k < m; ++k) {
                uint64_t exp_i = ((knuth_inc_mod64(m, i)) << 40u) + (j << 20u) + k;
                uint64_t exp_j = (i << 40u) + ((knuth_inc_mod64(m, j)) << 20u) + k;
                uint64_t exp_k = (i << 40u) + (j << 20u) + knuth_inc_mod64(m, k);
                uint32_t axis_mask = 0u;
                for (uint64_t c = 0ULL; c < 3ULL; ++c) {
                    uint64_t nxt = knuth_torus_step64(m, c, i, j, k);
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
            packed = knuth_torus_step64(m, c, ci, cj, ck);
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

int main(int argc, char **argv) {
    static const uint64_t DEFAULT_MODULI[13] = {
        3ULL, 4ULL, 5ULL, 6ULL, 7ULL, 8ULL, 9ULL, 10ULL, 11ULL, 12ULL, 16ULL, 24ULL, 32ULL
    };
    uint32_t m2_tested = 0u;
    uint64_t total_arcs = 0ULL;

    printf("=== Pure-Integer ISO C99 Certifier: Knuth Directed 3D Torus Cycles ===\n");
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
        unsigned long raw = strtoul(argv[a], NULL, 10);
        uint64_t m = (uint64_t)raw;
        if (m < 3ULL || m > 512ULL || !certify_modulus(m)) {
            fprintf(stderr, "FAIL: CLI modulus m = %lu invalid or failed (supported: 3..512)\n", raw);
            return 1;
        }
        printf("[PASS] CLI Custom Modulus m = %llu (%s): 3 x %llu-vertex directed Hamiltonian cycles verified.\n",
               (unsigned long long)m, (m & 1ULL) ? "odd" : "even", (unsigned long long)(m * m * m));
    }
    return 0;
}
