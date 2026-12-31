/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Homogeneous two-site Schrodinger update, one unsigned digit at a time.
   The caller supplies the signs of both Hamiltonian coefficients. */
uint32_t copull_dimer_square(uint8_t a, uint8_t x) {
    return (uint32_t)a * a * x;
}
uint32_t copull_dimer_transfer(uint8_t d, uint8_t b, uint8_t x) {
    return ((uint32_t)d + d) * b * x;
}
uint32_t copull_dimer_radius(uint8_t d, uint8_t a, uint8_t b) {
    return (uint32_t)d * d + (uint32_t)a * a + (uint32_t)b * b;
}
