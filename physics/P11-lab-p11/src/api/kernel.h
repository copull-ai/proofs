/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P11_H
#define COPULL_P11_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_thermal_cell(uint8_t k, uint8_t c, uint8_t left, uint8_t center, uint8_t right);
uint8_t copull_thermal_bound(uint16_t q, uint8_t k);
uint16_t copull_thermal_weight(uint8_t k, uint8_t c);
#ifdef __cplusplus
}
#endif
#endif
