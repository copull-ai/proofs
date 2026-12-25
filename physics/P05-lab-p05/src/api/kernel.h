/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P05_H
#define TRISM_P05_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_bernoulli_crest(uint8_t old, uint8_t potential);
uint32_t trism_bernoulli_flux(uint8_t area, uint8_t speed);
uint32_t trism_bernoulli_head(uint16_t pressure, uint8_t speed);
#ifdef __cplusplus
}
#endif
#endif
