/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "corner.h"
#include "corner_slice.c"

static uint64_t bit_at(uint8_t word, unsigned i)
{
    return ((uint64_t)word >> (i & 7u)) & UINT64_C(1);
}

uint8_t epfl_corner(uint8_t input, uint8_t output)
{
    return (uint8_t)l_Corner_selectPin(
        bit_at(output,0), bit_at(output,1), bit_at(output,2), bit_at(output,3),
        bit_at(output,4), bit_at(output,5), bit_at(output,6), bit_at(output,7),
        bit_at(input,0), bit_at(input,1), bit_at(input,2), bit_at(input,3),
        bit_at(input,4), bit_at(input,5), bit_at(input,6), bit_at(input,7));
}

uint8_t epfl_helper(uint8_t which, uint8_t local)
{
    if (which > 1u || local > 63u) return UINT8_MAX;
    if (!which) {
        return (uint8_t)l_Corner_leftPort(
            bit_at(local,0), bit_at(local,1), bit_at(local,2),
            bit_at(local,3), bit_at(local,4), bit_at(local,5));
    }
    return (uint8_t)l_Corner_rightPort(
        bit_at(local,0), bit_at(local,1), bit_at(local,2),
        bit_at(local,3), bit_at(local,4), bit_at(local,5));
}
