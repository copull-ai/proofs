/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P13_H
#define TRISM_P13_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_engine_bound(uint8_t c, uint8_t d, uint8_t x, uint8_t y);
uint16_t trism_engine_input(uint8_t x, uint8_t y);
uint16_t trism_engine_product(uint8_t a, uint8_t b);
uint32_t trism_engine_weight(uint8_t a, uint8_t b, uint8_t t);
#ifdef __cplusplus
}
#endif
#endif
