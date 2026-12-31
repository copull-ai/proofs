/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Two products for cofactor minors. Choose signs in the external radix lanes. */
uint32_t copull_mhd_minor(uint8_t a, uint8_t b, uint8_t x, uint8_t y) {
    return (uint32_t)a * x + (uint32_t)b * y;
}
/* Third contribution to the Cartesian contraction. */
uint16_t copull_mhd_axial(uint8_t z, uint8_t w) {
    return (uint16_t)((uint16_t)z * w);
}
