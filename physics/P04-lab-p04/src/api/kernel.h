/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P04_H
#define COPULL_P04_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_vortex_growth(uint8_t omega, uint8_t step, uint16_t scale_minus_one);
uint8_t copull_vortex_maximum(uint8_t x, uint8_t y);
uint16_t copull_vortex_observe(uint16_t peak, uint8_t omega, uint8_t step);
uint8_t copull_vortex_safe(uint16_t peak, uint16_t scale_minus_one);
#ifdef __cplusplus
}
#endif
#endif
