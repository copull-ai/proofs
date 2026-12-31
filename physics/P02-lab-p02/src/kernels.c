/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint32_t copull_kelvin_period(uint8_t forward, uint8_t back) {
    return (uint16_t)forward + back;
}

uint8_t copull_kelvin_check(uint8_t old, uint8_t p, uint8_t proposal, uint8_t q) {
    return (uint8_t)((uint16_t)old + p == (uint16_t)proposal + q);
}

uint32_t copull_kelvin_helicity(uint8_t x, uint8_t y, uint8_t z) {
    const uint32_t alpha = (uint32_t)x + z;
    const uint32_t beta = (uint32_t)y + z;
    return (alpha + alpha) * beta;
}
