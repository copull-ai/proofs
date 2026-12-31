/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Pressure or voltage numerator for incoming amplitudes x and y. */
uint32_t copull_line_junction(uint8_t l, uint8_t r, uint8_t x, uint8_t y) {
    uint32_t p = (uint32_t)r * x + (uint32_t)l * y;
    return p + p;
}
uint32_t copull_line_span(uint8_t l, uint8_t r, uint8_t x) {
    return ((uint32_t)l + r) * x;
}
uint8_t copull_line_match(uint8_t l, uint8_t r) {
    return (uint8_t)(l == r);
}
uint8_t copull_line_passive(uint8_t d, uint8_t m) {
    return (uint8_t)(m <= d);
}
