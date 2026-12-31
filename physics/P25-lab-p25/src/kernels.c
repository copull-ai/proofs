/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* n and m use a common refractive-index scale. p/d is the incident sine squared. */
uint32_t copull_optics_square(uint8_t n, uint8_t p) {
    return (uint32_t)n * n * p;
}
/* Codes are 0 for transmission, 1 for grazing and 2 for total reflection. */
uint8_t copull_optics_mode(uint8_t n, uint8_t p, uint8_t m, uint8_t d) {
    uint32_t a = (uint32_t)n * n * p;
    uint32_t b = (uint32_t)m * m * d;
    return a < b ? 0U : (b < a ? 2U : 1U);
}
uint32_t copull_optics_gap(uint8_t n, uint8_t p, uint8_t m, uint8_t d) {
    uint32_t a = (uint32_t)n * n * p;
    uint32_t b = (uint32_t)m * m * d;
    return a < b ? b - a : a - b;
}
uint8_t copull_optics_domain(uint8_t n, uint8_t p, uint8_t m, uint8_t d) {
    return (uint8_t)(n != 0U && m != 0U && d != 0U && p <= d);
}
