/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "vote.h"

static uint32_t step(uint32_t *x)
{
    *x = *x * UINT32_C(1664525) + UINT32_C(1013904223);
    return *x;
}

static int truth(void)
{
    unsigned x, i, j;
    for (x = 0; x < 8u; ++x) {
        uint64_t a = x & 1u, b = x & 2u, c = x & 4u;
        uint64_t want = (uint64_t)(a + (b >> 1) + (c >> 2) >= 2u);
        if (epfl_majority(a,b,c) != want || epfl_majority(a << 63,b << 62,c << 61) != want)
            return 1;
    }
    for (i = 0; i < VOTE_CELLS; ++i)
        for (j = 0; j < 3; ++j)
            if ((epfl_voter_pin(i,j) >> 1) >= VOTE_PI + i) return 2;
    if (epfl_voter_pin(VOTE_CELLS,0) != UINT16_MAX ||
        epfl_voter_pin(0,3) != UINT16_MAX || epfl_voter(0) != UINT8_MAX) return 3;
    return 0;
}

static int weights(void)
{
    uint64_t x[VOTE_PI] = {0};
    unsigned k;
    for (k = 0; k <= VOTE_PI; ++k) {
        if (epfl_voter(x) != (k >= 501u)) return 4;
        if (k < VOTE_PI) x[(k * 73u) % VOTE_PI] = UINT64_C(1) << (k & 63u);
    }
    return 0;
}

static int vectors(void)
{
    uint64_t x[VOTE_PI];
    uint32_t seed = UINT32_C(41221);
    unsigned i, j;
    for (j = 0; j < 65536u; ++j) {
        unsigned count = 0;
        for (i = 0; i < VOTE_PI; ++i) {
            uint32_t v = step(&seed);
            x[i] = (v >> 31) ? UINT64_MAX - v : UINT64_C(0);
            count += (v >> 31);
        }
        if (epfl_voter(x) != (count >= 501u)) return 5;
    }
    return 0;
}

int main(void)
{
    int r = truth();
    if (!r) r = weights();
    if (!r) r = vectors();
    return r;
}
