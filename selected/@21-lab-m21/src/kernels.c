/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint16_t lesson_l20_sample16(uint16_t x, uint16_t y, uint16_t z) {
    if (x>34u || y>57u || z>57u) return 33501u;
    uint32_t m=UINT32_C(14)*x*x+UINT32_C(5)*((uint32_t)y*y+(uint32_t)z*z);
    return (uint16_t)(m>16750u ? 33501u : m+m);
}

uint16_t lesson_l20_upperSample16(uint16_t x, uint16_t y, uint16_t z) {
    if (x>=34u || y>=57u || z>=57u) return 33501u;
    return lesson_l20_sample16((uint16_t)(x+1u),(uint16_t)(y+1u),(uint16_t)(z+1u));
}
