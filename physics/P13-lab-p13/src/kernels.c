/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* c is the absolute cold temperature. d is hot minus cold.
   x is work delivered. y is heat rejected. Both baths use the same units. */
uint16_t copull_engine_input(uint8_t x, uint8_t y) {
    return (uint16_t)(x + y);
}
uint16_t copull_engine_product(uint8_t a, uint8_t b) {
    return (uint16_t)a * b;
}
uint32_t copull_engine_weight(uint8_t a, uint8_t b, uint8_t t) {
    return ((uint32_t)a + b) * t;
}
/* Cross product test. Efficiency additionally requires c > 0 and x + y > 0. */
uint8_t copull_engine_bound(uint8_t c, uint8_t d, uint8_t x, uint8_t y) {
    return (uint8_t)((uint16_t)c*x <= (uint16_t)d*y);
}
