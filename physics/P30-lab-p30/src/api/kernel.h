/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P30_H
#define TRISM_P30_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_fsi_inertia(uint8_t a, uint8_t b, uint8_t x);
uint32_t trism_fsi_load(uint8_t a, uint8_t x);
uint32_t trism_fsi_resultant(uint8_t a, uint8_t b, uint8_t x);
uint32_t trism_fsi_spring(uint8_t x, uint8_t y);
#ifdef __cplusplus
}
#endif
#endif
