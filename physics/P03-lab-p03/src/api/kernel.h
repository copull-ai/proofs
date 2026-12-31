/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P03_H
#define COPULL_P03_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t copull_hodge_pick(uint8_t control, uint8_t at_zero, uint8_t otherwise);
uint32_t copull_hodge_pressure(uint8_t repeated, uint8_t other);
uint32_t copull_hodge_project(uint8_t x, uint8_t y, uint8_t z);
#ifdef __cplusplus
}
#endif
#endif
