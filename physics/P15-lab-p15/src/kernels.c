/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* p and r are stationary weights. a and b are transition numerators.
   x is one base-256 digit of the relative density numerator. */
uint16_t copull_markov_term(uint8_t a, uint8_t x) {
    return (uint16_t)a*x;
}
uint32_t copull_markov_flow(uint8_t p, uint8_t a, uint8_t x) {
    return (uint32_t)((uint16_t)p*a)*x;
}
uint8_t copull_markov_balance(uint8_t p, uint8_t a, uint8_t r, uint8_t b) {
    return (uint8_t)((uint16_t)p*a == (uint16_t)r*b);
}
