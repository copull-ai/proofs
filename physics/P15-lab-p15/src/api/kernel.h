/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P15_H
#define COPULL_P15_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_markov_flow(uint8_t p, uint8_t a, uint8_t x);
uint16_t copull_markov_term(uint8_t a, uint8_t x);
uint8_t copull_markov_balance(uint8_t p, uint8_t a, uint8_t r, uint8_t b);
#ifdef __cplusplus
}
#endif
#endif
