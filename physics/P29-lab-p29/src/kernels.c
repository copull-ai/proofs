/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Open three-site discrete Toda. Apply the bilinear pivot to every pair of
   left and right digits with the corresponding signed power of 256. */
uint32_t copull_toda_pivot(uint8_t x, uint8_t u, uint8_t y, uint8_t v) {
    return (uint32_t)x * y + ((uint32_t)x + u) * v;
}
uint32_t copull_toda_edge(uint8_t x, uint8_t u, uint8_t y) {
    return ((uint32_t)x + u) * y;
}
uint32_t copull_toda_bond(uint8_t x, uint8_t y) {
    return (uint32_t)x * y;
}
