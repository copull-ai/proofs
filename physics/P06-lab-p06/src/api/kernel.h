/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P06_H
#define COPULL_P06_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t copull_shock_entropy(uint8_t r, uint8_t P, uint8_t s, uint8_t Q);
uint32_t copull_shock_weight(uint8_t P, uint8_t u);
uint16_t copull_shock_mass(uint8_t rho, uint8_t u);
uint32_t copull_shock_energy(uint8_t rho, uint8_t u, uint8_t P);
uint32_t copull_shock_momentum(uint8_t rho, uint8_t u, uint8_t P);
#ifdef __cplusplus
}
#endif
#endif
