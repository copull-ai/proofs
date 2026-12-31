/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P16_H
#define COPULL_P16_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint16_t copull_verlet_kick(uint8_t t, uint8_t x);
uint32_t copull_verlet_scale(uint8_t s, uint8_t x);
uint8_t copull_verlet_stable(uint8_t s, uint8_t t);
#ifdef __cplusplus
}
#endif
#endif
