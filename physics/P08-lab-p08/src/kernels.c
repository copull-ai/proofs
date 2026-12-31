/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint8_t copull_cfl_guard(uint8_t active, uint8_t q, uint8_t k) {
    return k <= q ? active : 0;
}
uint16_t copull_cfl_center(uint8_t q, uint8_t k, uint8_t same, uint8_t opposite) {
    if (k <= q) return (uint16_t)(q - k) * same;
    return (uint16_t)(k - q) * opposite;
}
uint32_t copull_cfl_sum(uint16_t center, uint8_t k, uint8_t upstream) {
    uint16_t incoming = (uint16_t)k * upstream;
    return (uint32_t)center + incoming;
}
