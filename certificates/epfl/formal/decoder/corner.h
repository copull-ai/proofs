/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef ONE_HOT_CORNER_H
#define ONE_HOT_CORNER_H
#include <stdint.h>

/* Input and output numbers follow the two BLIF declarations, bit 0 first. */
uint8_t epfl_corner(uint8_t input, uint8_t output);

/* Six-bit local address in the exact order of the helper's input pins.
 * The two helper indices are 0 and 1. Invalid fields return 255. */
uint8_t epfl_helper(uint8_t which, uint8_t local);

#endif
