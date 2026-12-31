/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Contributions to twice the rotating potential and to the squared speed. */
uint32_t copull_jacobi_spin(uint8_t w, uint8_t x) {
    return (uint32_t)w * w * x * x;
}
uint32_t copull_jacobi_speed(uint16_t v) {
    return (uint32_t)v * v;
}
/* Sum k*t*r and k*t*t at the current endpoint, where t is the next distance. */
uint32_t copull_jacobi_source(uint16_t k, uint8_t r, uint8_t s) {
    return (uint32_t)k * r * s;
}
