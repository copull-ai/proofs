/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P10_H
#define COPULL_P10_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
/* For t > 0, scale the two endpoint pairs by t and clip x to each
 * interval with lower (maximum) and upper (minimum). For the resulting
 * a <= b, density and velocity return b - a and a + b, respectively.
 * Both are numerators with denominator 2t. An 8-bit pair scales to at
 * most 65025. The sum of two arbitrary 16-bit inputs can reach 131070.
 * For reversed inputs the density routine returns zero. */
uint16_t copull_fan_density(uint16_t a, uint16_t b);
uint16_t copull_fan_lower(uint16_t lower, uint16_t x);
uint16_t copull_fan_scale(uint8_t t, uint8_t invariant);
uint8_t copull_fan_slope(uint16_t a, uint16_t b);
uint16_t copull_fan_upper(uint16_t upper, uint16_t x);
uint32_t copull_fan_velocity(uint16_t a, uint16_t b);
#ifdef __cplusplus
}
#endif
#endif
