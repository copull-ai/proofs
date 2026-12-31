/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* One normal fluid velocity coupled to two structural nodes.
   The caller handles signs and all base-256 digits. Use a+b>0 for contact. */
uint32_t copull_fsi_spring(uint8_t x, uint8_t y) {
    return (uint32_t)x + x + y;
}
uint32_t copull_fsi_load(uint8_t a, uint8_t x) {
    return (uint32_t)a * x;
}
uint32_t copull_fsi_resultant(uint8_t a, uint8_t b, uint8_t x) {
    return ((uint32_t)a + b) * x;
}
uint32_t copull_fsi_inertia(uint8_t a, uint8_t b, uint8_t x) {
    uint32_t d = (uint32_t)a + b;
    return (d*d + (uint32_t)a*a + (uint32_t)b*b) * x;
}
