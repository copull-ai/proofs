/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef EPFL_CAVLC_H
#define EPFL_CAVLC_H

#include <stdint.h>

/* Bits 0..4, 5..7 and 8..9 are totalcoeffs, ctable and trailingones.
 * Every 10-bit pattern is a valid benchmark input. If any higher bit
 * is set, return UINT16_MAX. Otherwise return coeff_token in bits 0..5
 * and ctoken_len in bits 6..10, with all higher bits clear. */
uint16_t epfl_cavlc(uint16_t input);

#endif
