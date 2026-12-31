/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Homogeneous central differences. Positive d is the local denominator. */
uint16_t copull_kepler_carry(uint8_t d, uint8_t x) {
    return (uint16_t)((uint16_t)d * x);
}
uint32_t copull_kepler_force(uint8_t d, uint8_t k, uint8_t a, uint8_t b) {
    return (uint32_t)d * a + (uint32_t)k * b;
}
/* Compare the result with d times the scaled gravitational parameter. */
uint32_t copull_kepler_radial(uint8_t k, uint8_t radius) {
    return (uint32_t)k * radius * radius * radius;
}
