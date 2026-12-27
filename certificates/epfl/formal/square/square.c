/* SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull, https://copull.ai, https://github.com/copull-ai/proofs
 */
#include "square.h"
#include "square_slice.c"

static uint64_t bit_value(uint8_t word, unsigned index)
{
    return ((uint64_t)word >> (index & 7u)) & UINT64_C(1);
}

uint8_t square_patch(uint8_t site, uint8_t boundary)
{
    return (uint8_t)l_SquarePatch_query(
        bit_value(site, 0), bit_value(site, 1), bit_value(site, 2),
        bit_value(boundary, 0), bit_value(boundary, 1), bit_value(boundary, 2),
        bit_value(boundary, 3), bit_value(boundary, 4), bit_value(boundary, 5),
        bit_value(boundary, 6));
}
