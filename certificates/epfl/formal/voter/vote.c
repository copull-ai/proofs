/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "vote.h"
#include "vote_slice.c"

static const uint16_t wires[VOTE_CELLS][3] = {
#include "wires.inc"
};

uint16_t epfl_voter_pin(unsigned cell, unsigned pin)
{
    if (cell >= VOTE_CELLS || pin >= 3u) return UINT16_MAX;
    return wires[cell][pin];
}

uint64_t epfl_majority(uint64_t a, uint64_t b, uint64_t c)
{
    return l_Vote_gate(a,b,c);
}

static uint64_t read_bit(const uint8_t *values, unsigned code)
{
    return values[code >> 1] ^ (code & 1u);
}

uint8_t epfl_voter(const uint64_t *words)
{
    uint8_t values[VOTE_PI + VOTE_CELLS];
    unsigned i;
    if (!words) return UINT8_MAX;
    for (i = 0; i < VOTE_PI; ++i) values[i] = l_Vote_sense(words[i]);
    for (i = 0; i < VOTE_CELLS; ++i) {
        const uint16_t *pins = wires[i];
        if ((pins[0] >> 1) >= VOTE_PI + i || (pins[1] >> 1) >= VOTE_PI + i ||
            (pins[2] >> 1) >= VOTE_PI + i) return UINT8_MAX;
        values[VOTE_PI + i] = (uint8_t)l_Vote_gate(
            read_bit(values,pins[0]),read_bit(values,pins[1]),read_bit(values,pins[2]));
    }
    return values[VOTE_PI + VOTE_CELLS - 1];
}
