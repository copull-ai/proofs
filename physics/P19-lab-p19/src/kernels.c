/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Orthogonal projection onto a*x + b*y = c, with common denominator a*a+b*b. */
uint32_t copull_guide_blend(uint8_t a, uint8_t b, uint8_t x, uint8_t c) {
    return (uint32_t)a * a * x + (uint32_t)b * c;
}
uint32_t copull_guide_mixed(uint8_t a, uint8_t b, uint8_t y) {
    return (uint32_t)a * b * y;
}
uint32_t copull_guide_weight(uint8_t a, uint8_t b, uint8_t c) {
    return ((uint32_t)a * a + (uint32_t)b * b) * c;
}
