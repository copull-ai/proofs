/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Equal cell heat capacities. Divide the numerator by the positive weight. */
uint32_t copull_thermal_cell(uint8_t k, uint8_t c, uint8_t left, uint8_t center, uint8_t right) {
    return (uint32_t)k * ((uint32_t)left + right) + (uint32_t)c * center;
}
uint16_t copull_thermal_weight(uint8_t k, uint8_t c) {
    return (uint16_t)(k + k + c);
}
/* Nonnegative center coefficient only. Require q > 0 before normalization. */
uint8_t copull_thermal_bound(uint16_t q, uint8_t k) {
    return (uint8_t)(q >= k + k);
}
