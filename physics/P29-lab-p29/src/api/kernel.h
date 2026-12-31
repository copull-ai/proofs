/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P29_H
#define COPULL_P29_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_toda_bond(uint8_t x, uint8_t y);
uint32_t copull_toda_edge(uint8_t x, uint8_t u, uint8_t y);
uint32_t copull_toda_pivot(uint8_t x, uint8_t u, uint8_t y, uint8_t v);
#ifdef __cplusplus
}
#endif
#endif
