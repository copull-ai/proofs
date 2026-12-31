/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Gamma = 3. Each contribution has denominator 2*a.
   Physical domain for each ray: v <= a, a+v <= 255. */
uint16_t copull_flux_east_mass(uint8_t a, uint8_t r, uint8_t v) {
    return (uint16_t)(uint8_t)(a + v) * r;
}
uint16_t copull_flux_west_mass(uint8_t a, uint8_t r, uint8_t v) {
    return (uint16_t)(uint8_t)(a - v) * r;
}
uint32_t copull_flux_east_momentum(uint8_t a, uint8_t r, uint8_t v) {
    uint16_t weight = (uint16_t)(uint8_t)(a + v) * r;
    return (uint32_t)weight * v;
}
uint32_t copull_flux_west_momentum(uint8_t a, uint8_t r, uint8_t v) {
    uint16_t weight = (uint16_t)(uint8_t)(a - v) * r;
    return (uint32_t)weight * v;
}
uint32_t copull_flux_east_energy(uint8_t a, uint8_t r, uint8_t v) {
    uint16_t weight = (uint16_t)(uint8_t)(a + v) * r;
    uint16_t square = (uint16_t)v * v;
    return (uint32_t)weight * square;
}
uint32_t copull_flux_west_energy(uint8_t a, uint8_t r, uint8_t v) {
    uint16_t weight = (uint16_t)(uint8_t)(a - v) * r;
    uint16_t square = (uint16_t)v * v;
    return (uint32_t)weight * square;
}
