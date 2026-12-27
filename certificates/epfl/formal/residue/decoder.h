/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef EPFL_DECODER_H
#define EPFL_DECODER_H
#include <stdint.h>

/* Bit 0 corresponds to count[0]. Outputs 0..127 are selectp1. */
uint8_t epfl_dec_query(uint8_t input, uint8_t output);

/* Write all 256 outputs, bit j%64 of words[j/64] holding PO j.
 * words must address four writable words. A null pointer returns 1. */
int epfl_dec_all(uint8_t input, uint64_t words[4]);

#endif
