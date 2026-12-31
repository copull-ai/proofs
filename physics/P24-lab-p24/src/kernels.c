/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Select the current digit at the matching terminal label. */
uint8_t copull_circuit_route(uint8_t p, uint8_t q, uint8_t i) {
    return p == q ? i : 0U;
}
/* Subtract branch(0,0,i) on the signed accumulator to remove the bias. */
uint32_t copull_circuit_branch(uint8_t a, uint8_t b, uint8_t i) {
    return ((uint32_t)a + (255U - b)) * i;
}
uint16_t copull_circuit_node(uint8_t v, uint8_t i) {
    return (uint16_t)((uint16_t)v * i);
}
