/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Unsigned radix-256 lanes. Route signed inputs to positive and negative lanes. */
uint32_t copull_yee_drive(uint8_t d, uint8_t h, uint8_t e, uint8_t j) {
    return (uint32_t)d * e + (uint32_t)h * j;
}
uint32_t copull_yee_curl(uint8_t h, uint8_t a, uint8_t b) {
    return (uint32_t)h * ((uint32_t)a + b);
}
