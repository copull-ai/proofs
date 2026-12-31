/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint8_t copull_vortex_maximum(uint8_t x, uint8_t y) {
    return x < y ? y : x;
}

uint32_t copull_vortex_growth(uint8_t omega, uint8_t step, uint16_t scale_minus_one) {
    return ((uint32_t)step * omega + scale_minus_one + 1U) * omega;
}

uint16_t copull_vortex_observe(uint16_t peak, uint8_t omega, uint8_t step) {
    const uint16_t load = (uint16_t)((uint32_t)omega * step);
    return peak > load ? peak : load;
}

uint8_t copull_vortex_safe(uint16_t peak, uint16_t scale_minus_one) {
    return (uint8_t)(peak == 0U || (uint16_t)(peak - 1U) <= scale_minus_one);
}
