/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "corner.h"

static unsigned helper_formula(unsigned branch, unsigned x)
{
    unsigned a = x & 1u, b = (x >> 1) & 1u, c = ((x >> 2) & 1u) ^ branch;
    unsigned d = (x >> 3) & 1u, e = (x >> 4) & 1u, f = x >> 5;
    if (c != e) return e;
    return (d ^ f) ^ ((a ^ f) & (b ^ d));
}

int main(void)
{
    unsigned i, j;
    for (i = 0; i < 256; ++i) {
        for (j = 0; j < 256; ++j) {
            unsigned h = i < 2 && j < 64 ? helper_formula(i,j) : UINT8_MAX;
            if (epfl_helper((uint8_t)i, (uint8_t)j) != h) return 1;
            if (epfl_corner((uint8_t)i, (uint8_t)j) != (i == (j ^ 128u))) return 2;
        }
    }
    return 0;
}
