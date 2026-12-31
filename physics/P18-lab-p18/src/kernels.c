/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Cayley update for the body angular momentum of a free symmetric top. */
uint32_t copull_top_diagonal(uint8_t u, uint8_t x) {
    return (uint32_t)u * u * x;
}
uint32_t copull_top_coupling(uint8_t u, uint8_t v, uint8_t x) {
    return ((uint32_t)u + u) * v * x;
}
uint32_t copull_top_axis(uint8_t u, uint8_t v, uint8_t x) {
    return ((uint32_t)u * u + (uint32_t)v * v) * x;
}
