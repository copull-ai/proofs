/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai
 * https://github.com/copull-ai/proofs
 * Reference comparison and negative-domain tests for the compiled Plates scalar slice.
 */
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

extern uint64_t l_QldpcCongruentProof_Grid_squared(uint64_t x, uint64_t y, uint64_t form);
extern uint64_t l_QldpcCongruentProof_Pulse_step(uint64_t word, uint64_t increment);
extern uint64_t l_QldpcCongruentProof_Pulse_bitStep(uint64_t word, uint64_t increment);

static uint64_t evolve(uint64_t *a)
{
    uint64_t x = *a;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *a = x;
    return x;
}

static int verify_step(uint64_t word, uint64_t increment)
{
    uint64_t expected = word ^ (increment ? UINT64_MAX : UINT64_C(0));
    uint64_t result = l_QldpcCongruentProof_Pulse_step(word, increment);
    uint64_t bit = l_QldpcCongruentProof_Pulse_bitStep(word, increment);
    if (expected != result || l_QldpcCongruentProof_Pulse_step(result, increment) != word) return 1;
    if (bit != (increment ? (uint64_t)(word == 0u) : word)) return 2;
    if (word <= 1u && l_QldpcCongruentProof_Pulse_bitStep(bit, increment) != word) return 3;
    return 0;
}

static uint64_t oracle(uint64_t x, uint64_t y, uint64_t form)
{
    uint64_t total = 0u, i;
    if (x >= 15u || y >= 9u) return UINT64_C(50000000);
    for (i = 0u; i < x; ++i) total += form ? (x * 501u) * 501u : x;
    for (i = 0u; i < y; ++i) total += form ? (y * 868u) * 868u : (y + y + y);
    return total;
}

int main(void)
{
    static const uint64_t seeds[12] = {
        0u, 1u, 2u, 7u, 8u, 9u, 14u, 15u, 16u, UINT64_MAX, UINT64_MAX - 1u, UINT64_C(1) << 63
    };
    uint64_t state = UINT64_C(0xacc17e0178023248), peak = 0u, cases = 0u, pulses = 0u;
    uint64_t x, y;
    size_t i, j, t;
    for (i = 0u; i < 12u; ++i) {
        for (j = 0u; j < 12u; ++j) {
            if (verify_step(seeds[i], seeds[j])) return 1;
            ++pulses;
        }
    }
    for (x = 0u; x < 19u; ++x) {
        for (y = 0u; y < 13u; ++y) {
            for (t = 0u; t < 12u; ++t) {
                uint64_t b = seeds[t];
                uint64_t z = l_QldpcCongruentProof_Grid_squared(x, y, b);
                if (oracle(x, y, b) != z) return 2;
                if (z > peak) peak = z;
                ++cases;
            }
        }
    }
    for (i = 0u; i < 65536u; ++i) {
        uint64_t a = evolve(&state);
        uint64_t inc = (i & 1u) ? evolve(&state) : 0u;
        uint64_t qx = (i & 3u) ? (a % 17u) : a;
        uint64_t qy = (i % 5u) ? ((a >> 16) % 11u) : UINT64_MAX;
        if (verify_step(a, inc)) return 3;
        if (l_QldpcCongruentProof_Grid_squared(qx, qy, inc) != oracle(qx, qy, inc)) return 4;
        ++pulses;
        ++cases;
    }
    if (l_QldpcCongruentProof_Pulse_bitStep(l_QldpcCongruentProof_Pulse_bitStep(2u, 1u), 1u) == 2u) return 5;
    if (l_QldpcCongruentProof_Grid_squared(15u, 0u, 0u) == 225u) return 6;
    if (peak != UINT64_C(251001) * 196u + UINT64_C(753424) * 64u) return 7;
    printf("ok  plates scalar slice: %" PRIu64 " grid checks, %" PRIu64 " pulse checks\n", cases, pulses);
    return 0;
}
