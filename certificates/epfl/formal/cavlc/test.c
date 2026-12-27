/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Independent reference evaluator. Each original two-input cube has
 * exactly one row. The three off-set cubes invert the match result.
 */
#include "cavlc.h"

struct cube {
    uint16_t left, right;
    uint8_t expected_left, expected_right, phase;
};
#include "original.h"

static uint16_t reference(uint16_t input)
{
    uint8_t wire[703];
    uint16_t word = 0;
    unsigned i;
    for (i = 0; i < 10u; ++i) {
        wire[i] = (uint8_t)(((uint32_t)input >> (i & 15u)) & 1u);
    }
    for (i = 0; i < 693u; ++i) {
        const struct cube *g = &original[i];
        int match = wire[g->left] == g->expected_left &&
                    wire[g->right] == g->expected_right;
        wire[10u + i] = (uint8_t)(match == g->phase);
    }
    for (i = 0; i < 11u; ++i) {
        word |= (uint16_t)((uint32_t)wire[ports[i]] << (i & 15u));
    }
    return word;
}

int main(void)
{
    uint32_t i;
    for (i = 0; i < 1024u; ++i) {
        uint16_t x = (uint16_t)i;
        if (epfl_cavlc(x) != reference(x)) return 1;
    }
    for (; i <= UINT16_MAX; ++i) {
        if (epfl_cavlc((uint16_t)i) != UINT16_MAX) return 2;
    }
    return 0;
}
