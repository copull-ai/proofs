/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P08_H
#define TRISM_P08_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint16_t trism_cfl_center(uint8_t q, uint8_t k, uint8_t same, uint8_t opposite);
uint8_t trism_cfl_guard(uint8_t active, uint8_t q, uint8_t k);
uint32_t trism_cfl_sum(uint16_t center, uint8_t k, uint8_t upstream);
#ifdef __cplusplus
}
#endif
#endif
