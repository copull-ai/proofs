/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P25_H
#define TRISM_P25_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_optics_square(uint8_t n, uint8_t p);
uint8_t trism_optics_domain(uint8_t n, uint8_t p, uint8_t m, uint8_t d);
uint32_t trism_optics_gap(uint8_t n, uint8_t p, uint8_t m, uint8_t d);
uint8_t trism_optics_mode(uint8_t n, uint8_t p, uint8_t m, uint8_t d);
#ifdef __cplusplus
}
#endif
#endif
