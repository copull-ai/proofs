/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P20_H
#define COPULL_P20_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_jacobi_source(uint16_t k, uint8_t r, uint8_t s);
uint32_t copull_jacobi_speed(uint16_t v);
uint32_t copull_jacobi_spin(uint8_t w, uint8_t x);
#ifdef __cplusplus
}
#endif
#endif
