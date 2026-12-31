/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Two free axial nodes. End bonds k, central bond c.
   Combine signed base-256 digits externally. Require k > 0 to normalize. */
uint32_t copull_bar_diagonal(uint8_t k, uint8_t c, uint8_t x) {
    return ((uint32_t)k + c) * x;
}
uint32_t copull_bar_bond(uint8_t c, uint8_t x) {
    return (uint32_t)c * x;
}
uint32_t copull_bar_determinant(uint8_t k, uint8_t c) {
    return (uint32_t)k * ((uint32_t)k + c + c);
}
