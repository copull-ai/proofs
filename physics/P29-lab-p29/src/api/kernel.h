/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P29_H
#define TRISM_P29_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_toda_bond(uint8_t x, uint8_t y);
uint32_t trism_toda_edge(uint8_t x, uint8_t u, uint8_t y);
uint32_t trism_toda_pivot(uint8_t x, uint8_t u, uint8_t y, uint8_t v);
#ifdef __cplusplus
}
#endif
#endif
