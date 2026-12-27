/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef VOTE_H_INCLUDED
#define VOTE_H_INCLUDED
#include <stdint.h>
enum { VOTE_PI = 1001, VOTE_CELLS = 2964 };

/* Each of the 1001 words is true precisely when it is nonzero.
 * A null pointer returns 255. A valid input returns zero or one. */
uint8_t epfl_voter(const uint64_t *words);

/* Pin codes store twice the source index plus the complement bit.
 * Invalid indices return 65535. */
uint16_t epfl_voter_pin(unsigned cell, unsigned pin);
uint64_t epfl_majority(uint64_t a, uint64_t b, uint64_t c);
#endif
