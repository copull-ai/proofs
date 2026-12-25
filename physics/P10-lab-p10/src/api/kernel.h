/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P10_H
#define TRISM_P10_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint16_t trism_fan_density(uint16_t a, uint16_t b);
uint16_t trism_fan_lower(uint16_t lower, uint16_t x);
uint16_t trism_fan_scale(uint8_t t, uint8_t invariant);
uint8_t trism_fan_slope(uint16_t a, uint16_t b);
uint16_t trism_fan_upper(uint16_t upper, uint16_t x);
uint32_t trism_fan_velocity(uint16_t a, uint16_t b);
#ifdef __cplusplus
}
#endif
#endif
