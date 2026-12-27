/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "cavlc.h"
#include "cavlc_slice.c"

static uint64_t cavlc_bit(uint16_t input, unsigned index)
{
    return ((uint64_t)input >> (index & 15u)) & UINT64_C(1);
}

uint16_t epfl_cavlc(uint16_t input)
{
    if (input > 1023u) return UINT16_MAX;
    return (uint16_t)l_Cavlc_encode(
        cavlc_bit(input, 0), cavlc_bit(input, 1), cavlc_bit(input, 2),
        cavlc_bit(input, 3), cavlc_bit(input, 4), cavlc_bit(input, 5),
        cavlc_bit(input, 6), cavlc_bit(input, 7), cavlc_bit(input, 8),
        cavlc_bit(input, 9));
}
