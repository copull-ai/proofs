/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Compile this translation unit alone. The generated definitions have
 * internal linkage. Only the two packed byte interfaces are exported.
 */
#include <stddef.h>
#include "decoder.h"
#include "decoder_slice.c"

static uint64_t dec_pin(uint8_t b, unsigned index)
{
    return ((uint64_t)b >> (index & 7u)) & UINT64_C(1);
}

uint8_t epfl_dec_query(uint8_t input, uint8_t output)
{
    return (uint8_t)l_Decoder_query(
        dec_pin(input, 0), dec_pin(input, 1), dec_pin(input, 2), dec_pin(input, 3),
        dec_pin(input, 4), dec_pin(input, 5), dec_pin(input, 6), dec_pin(input, 7),
        dec_pin(output, 0), dec_pin(output, 1), dec_pin(output, 2), dec_pin(output, 3),
        dec_pin(output, 4), dec_pin(output, 5), dec_pin(output, 6), dec_pin(output, 7));
}

int epfl_dec_all(uint8_t input, uint64_t words[4])
{
    unsigned word_index, bit;
    if (words == NULL) return 1;
    for (word_index = 0u; word_index < 4u; ++word_index) {
        uint64_t value = 0;
        for (bit = 0u; bit < 64u; ++bit) {
            uint8_t index = (uint8_t)(64u * word_index + bit);
            value |= (uint64_t)epfl_dec_query(input, index) << (bit & 63u);
        }
        words[word_index] = value;
    }
    return 0;
}
