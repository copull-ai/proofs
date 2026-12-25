/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P17_H
#define TRISM_P17_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint16_t trism_kepler_carry(uint8_t d, uint8_t x);
uint32_t trism_kepler_force(uint8_t d, uint8_t k, uint8_t a, uint8_t b);
uint32_t trism_kepler_radial(uint8_t k, uint8_t radius);
#ifdef __cplusplus
}
#endif
#endif
