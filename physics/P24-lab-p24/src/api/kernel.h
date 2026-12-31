/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P24_H
#define COPULL_P24_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t copull_circuit_branch(uint8_t a, uint8_t b, uint8_t i);
uint16_t copull_circuit_node(uint8_t v, uint8_t i);
uint8_t copull_circuit_route(uint8_t p, uint8_t q, uint8_t i);
#ifdef __cplusplus
}
#endif
#endif
