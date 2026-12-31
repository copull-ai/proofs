/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Shock rest frame, gamma = 2. P is four times pressure. */
uint16_t copull_shock_mass(uint8_t rho, uint8_t u) {
    return (uint16_t)rho * u;
}

uint32_t copull_shock_weight(uint8_t P, uint8_t u) {
    uint16_t square = (uint16_t)u * u;
    return (uint32_t)square * P;
}

uint32_t copull_shock_energy(uint8_t rho, uint8_t u, uint8_t P) {
    uint16_t square = (uint16_t)u * u;
    return ((uint32_t)square * rho + P) * u;
}

uint32_t copull_shock_momentum(uint8_t rho, uint8_t u, uint8_t P) {
    uint16_t square = (uint16_t)u * u;
    return ((uint32_t)square * rho << 2) + P;
}

uint8_t copull_shock_entropy(uint8_t r, uint8_t P, uint8_t s, uint8_t Q) {
    uint16_t left = (uint16_t)r * r;
    uint16_t right = (uint16_t)s * s;
    return (uint32_t)P * right <= (uint32_t)Q * left;
}
