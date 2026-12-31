/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint32_t copull_hodge_project(uint8_t x, uint8_t y, uint8_t z) {
    return (uint32_t)x + (uint32_t)y + (uint32_t)z;
}

uint32_t copull_hodge_pressure(uint8_t repeated, uint8_t other) {
    return (uint32_t)repeated + (uint32_t)repeated + (uint32_t)other;
}

uint8_t copull_hodge_pick(uint8_t control, uint8_t at_zero, uint8_t otherwise) {
    return control == 0U ? at_zero : otherwise;
}
