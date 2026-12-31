/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* A and B are the slow and fast Riemann invariants multiplied by t. */
uint16_t copull_fan_scale(uint8_t t, uint8_t invariant) {
    return (uint16_t)t * invariant;
}
uint16_t copull_fan_lower(uint16_t lower, uint16_t x) {
    return x < lower ? lower : x;
}
uint16_t copull_fan_upper(uint16_t upper, uint16_t x) {
    return x > upper ? upper : x;
}
uint8_t copull_fan_slope(uint16_t a, uint16_t b) {
    return a < b;
}
uint16_t copull_fan_density(uint16_t a, uint16_t b) {
    return b > a ? (uint16_t)(b - a) : 0;
}
uint32_t copull_fan_velocity(uint16_t a, uint16_t b) {
    return (uint32_t)a + b;
}
