/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P24_H
#define TRISM_P24_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_circuit_branch(uint8_t a, uint8_t b, uint8_t i);
uint16_t trism_circuit_node(uint8_t v, uint8_t i);
uint8_t trism_circuit_route(uint8_t p, uint8_t q, uint8_t i);
#ifdef __cplusplus
}
#endif
#endif
