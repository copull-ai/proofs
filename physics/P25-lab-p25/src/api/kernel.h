/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P25_H
#define COPULL_P25_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_optics_square(uint8_t n, uint8_t p);
uint8_t copull_optics_domain(uint8_t n, uint8_t p, uint8_t m, uint8_t d);
uint32_t copull_optics_gap(uint8_t n, uint8_t p, uint8_t m, uint8_t d);
uint8_t copull_optics_mode(uint8_t n, uint8_t p, uint8_t m, uint8_t d);
#ifdef __cplusplus
}
#endif
#endif
