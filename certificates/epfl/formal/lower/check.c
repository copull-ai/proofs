/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Finite evidence check. The lower-bound reasoning is in LowerBounds.lean.
 * The word sizes below cover all 147 input positions in the witness table.
 */
#include <stdint.h>
#include "limits_slice.c"

struct witness {
    unsigned output, pin;
    uint64_t word[3];
};

#include "witnesses.h"

static unsigned check_edges(void)
{
    unsigned i, j;
    unsigned hits[30];
    unsigned last[30];
    uint8_t x[192];
    for (i = 0u; i < 30u; ++i) {
        hits[i] = 0u;
        last[i] = 0u;
    }
    for (i = 0u; i < sizeof tests / sizeof tests[0]; ++i) {
        const struct witness *w = tests + i;
        uint8_t a, b;
        if (w->pin >= 192u || w->output >= 30u) return 1u;
        if (w->pin < last[w->output]) return 2u;
        last[w->output] = w->pin + 1u;
        for (j = 0u; j < 192u; ++j) {
            x[j] = (uint8_t)((w->word[j / 64u] >> (j & 63u)) & UINT64_C(1));
        }
        a = column(w->output, x);
        x[w->pin] ^= 1u;
        b = column(w->output, x);
        if (a > 1u || b > 1u || a == b) return 3u;
        hits[w->output]++;
    }
    if (hits[21] != 7u || hits[25] != 8u || hits[26] != 8u ||
        hits[27] != 9u || hits[28] != 7u || hits[29] != 60u) return 4u;
    return 0u;
}

static unsigned check_control(void)
{
    uint8_t x[7];
    uint8_t origin[25];
    uint8_t different[25][33];
    unsigned i, j, row;
    for (i = 0u; i < 25u; ++i) {
        for (j = 0u; j < 8u + i; ++j) different[i][j] = 0u;
    }
    for (row = 0u; row < 128u; ++row) {
        for (i = 0u; i < 7u; ++i) x[i] = (uint8_t)((row >> (i & 7u)) & 1u);
        for (i = 0u; i < 25u; ++i) {
            uint8_t val = column(i, x);
            uint8_t normalized;
            if (val > 1u) return 5u;
            if (row == 0u) origin[i] = val;
            normalized = val ^ origin[i];
            different[i][0] |= normalized;
            for (j = 0u; j < 7u; ++j) different[i][1u + j] |= normalized ^ x[j];
            for (j = 0u; j < i; ++j) {
                different[i][8u + j] |= normalized ^ column(j, x) ^ origin[j];
            }
        }
    }
    for (i = 0u; i < 25u; ++i) {
        for (j = 0u; j < 8u + i; ++j) {
            if (different[i][j] == 0u) return 6u;
        }
    }
    return 0u;
}

static void ripple(const uint8_t x[256], uint8_t y[129])
{
    unsigned i;
    uint8_t carry = 0;
    for (i = 0u; i < 128u; ++i) {
        uint8_t a = x[i], b = x[i + 128u];
        y[i] = l_Limits_differs(l_Limits_differs(a, b), carry);
        carry = l_Limits_majority(a, b, carry);
    }
    y[128] = carry;
}

static unsigned check_adder(void)
{
    unsigned i, j;
    uint8_t x[256], y[129];
    for (i = 0u; i < 256u; ++i) {
        for (j = 0u; j < 256u; ++j) x[j] = (uint8_t)(i == j);
        ripple(x, y);
        for (j = 0u; j < 129u; ++j) {
            if (y[j] != (uint8_t)((i & 127u) == j)) return 7u;
        }
        for (j = 0u; j < 256u; ++j) x[j] = (uint8_t)((i < 128u) != (j < 128u));
        ripple(x, y);
        if (y[128] != 0u) return 8u;
        x[i] = 1u;
        ripple(x, y);
        if (y[128] != 1u) return 9u;
    }
    return 0u;
}

int main(void)
{
    unsigned r = check_edges();
    if (r == 0u) r = check_control();
    if (r == 0u) r = check_adder();
    return (int)r;
}
