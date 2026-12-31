/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Homogeneous oscillator update for v = 2*s*p. Each digit is unsigned. */
uint32_t copull_verlet_scale(uint8_t s, uint8_t x) {
    return ((uint32_t)s + s) * s * x;
}
uint16_t copull_verlet_kick(uint8_t t, uint8_t x) {
    return (uint16_t)((uint16_t)t * x);
}
/* Positive definite shadow form. A zero time step still needs s > 0. */
uint8_t copull_verlet_stable(uint8_t s, uint8_t t) {
    return (uint8_t)(t < s+s);
}
