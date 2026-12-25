/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_M08_H
#define TRISM_M08_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint64_t lesson_b58_spill64(uint64_t x, uint64_t y);
uint64_t lesson_b58_payload64(uint64_t x, uint64_t y, uint64_t carry);
uint64_t lesson_b59_payload64(uint64_t x, uint64_t y, uint64_t carry);
uint64_t lesson_b59_reverse64(uint64_t value, uint64_t x, uint64_t carry);
#ifdef __cplusplus
}
#endif
#endif
