/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai
 * https://github.com/copull-ai/proofs
 * Exhaustive boundary and pseudorandom tests for the compiled Ribbon scalar slice.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

extern uint64_t l_QldpcCongruentProof_Ribbon_reverseCost(uint64_t b);
extern uint64_t l_QldpcCongruentProof_Ribbon_accept(uint64_t a, uint64_t b);
extern uint64_t l_QldpcCongruentProof_Ribbon_select(uint8_t mode, uint64_t b);

static int check_pair(uint64_t a, uint64_t b)
{
    uint64_t x = b > 2u ? 2u : b;
    uint64_t q = (a >= 80u || x >= 80u - a) ? 80u : (a + x);
    uint64_t u = l_QldpcCongruentProof_Ribbon_accept(a, b);
    uint64_t v = l_QldpcCongruentProof_Ribbon_reverseCost(b);
    uint64_t w = l_QldpcCongruentProof_Ribbon_select(0u, b);
    uint64_t t = l_QldpcCongruentProof_Ribbon_select(1u, b);
    return u == q && v == (2u - x) && w == v && t == b;
}

int main(void)
{
    unsigned i, j;
    uint64_t count = 0u, x = UINT64_C(0x9356bf990911452a);
    for (i = 0u; i < 256u; ++i) {
        for (j = 0u; j < 256u; ++j) {
            if (!check_pair(i, j) || !check_pair(UINT64_MAX - i, j) || !check_pair(i, UINT64_MAX - j)) {
                return 1;
            }
            count += 3u;
        }
    }
    for (i = 0u; i < 100000u; ++i) {
        uint64_t a = x;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        if (!check_pair(a, x) || !check_pair(a % 81u, x) || !check_pair(a, x % 3u)) {
            return 2;
        }
        count += 3u;
    }
    printf("ok  ribbon scalar slice: %" PRIu64 " pairs verified\n", count);
    return 0;
}
