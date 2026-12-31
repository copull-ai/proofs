/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint16_t copull_lake_level(uint8_t bottom, uint8_t depth) {
    return (uint16_t)bottom + depth;
}
uint8_t copull_lake_crest(uint8_t b, uint8_t c) {
    return b > c ? b : c;
}
uint8_t copull_lake_depth(uint8_t h, uint8_t b, uint8_t c) {
    uint8_t rise = c > b ? (uint8_t)(c - b) : 0;
    return h > rise ? (uint8_t)(h - rise) : 0;
}
uint16_t copull_lake_flux(uint8_t speed, uint8_t depth) {
    return (uint16_t)speed * depth;
}
uint16_t copull_lake_source(uint8_t h, uint8_t d) {
    if (h <= d) return 0;
    return (uint16_t)((uint32_t)h * (uint32_t)h - (uint32_t)d * (uint32_t)d);
}
uint32_t copull_lake_force(uint8_t h, uint8_t d, uint8_t e) {
    uint16_t left = (uint16_t)d * d;
    uint16_t right = (uint16_t)e * e;
    uint16_t square = (uint16_t)h * h;
    uint16_t source = h > d ? (uint16_t)(square - left) : 0;
    return (uint32_t)left + right + ((uint32_t)source << 1);
}
