/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P02_H
#define COPULL_P02_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t copull_kelvin_check(uint8_t old, uint8_t p, uint8_t proposal, uint8_t q);
uint32_t copull_kelvin_helicity(uint8_t x, uint8_t y, uint8_t z);
uint32_t copull_kelvin_period(uint8_t forward, uint8_t back);
#ifdef __cplusplus
}
#endif
#endif
