/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P15_H
#define TRISM_P15_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_markov_flow(uint8_t p, uint8_t a, uint8_t x);
uint16_t trism_markov_term(uint8_t a, uint8_t x);
uint8_t trism_markov_balance(uint8_t p, uint8_t a, uint8_t r, uint8_t b);
#ifdef __cplusplus
}
#endif
#endif
