/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Opposite lattice populations. A collision uses one particle from each donor. */
uint16_t copull_lattice_pair(uint8_t x, uint8_t y) {
    return (uint16_t)x*y;
}
uint8_t copull_lattice_debit(uint8_t x) {
    return x ? (uint8_t)(x-1) : 0;
}
uint8_t copull_lattice_credit(uint8_t x) {
    return x<255 ? (uint8_t)(x+1) : x;
}
uint16_t copull_lattice_mass(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    return (uint16_t)(a+b+c+d);
}
/* Transfer exactly when there is room and the post-collision product test passes. */
uint8_t copull_lattice_gate(uint8_t a, uint8_t b, uint8_t c, uint8_t d) {
    if (a<2 || b<2 || c==255 || d==255) return 0;
    return (uint8_t)((a-1U)*(b-1U) >= (c+1U)*(d+1U));
}
