/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Independent packed-index oracle. Exit 0 iff every entry agrees.
 */
#include "decoder.h"
#include <stddef.h>

int main(void)
{
    unsigned x, j;
    uint64_t words[4];
    if (epfl_dec_all(0, NULL) != 1) return 1;
    for (x = 0u; x < 256u; ++x) {
        if (epfl_dec_all((uint8_t)x, words)) return 2;
        for (j = 0u; j < 256u; ++j) {
            const unsigned expected = (x == (j ^ 128u)) ? 1u : 0u;
            if (epfl_dec_query((uint8_t)x, (uint8_t)j) != expected) return 3;
            if (((words[j / 64u] >> (j & 63u)) & UINT64_C(1)) != expected) return 4;
        }
    }
    return 0;
}
