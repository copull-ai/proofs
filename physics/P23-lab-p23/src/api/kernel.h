/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P23_H
#define TRISM_P23_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_line_match(uint8_t l, uint8_t r);
uint32_t trism_line_junction(uint8_t l, uint8_t r, uint8_t x, uint8_t y);
uint8_t trism_line_passive(uint8_t d, uint8_t m);
uint32_t trism_line_span(uint8_t l, uint8_t r, uint8_t x);
#ifdef __cplusplus
}
#endif
#endif
