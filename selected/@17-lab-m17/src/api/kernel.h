/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_M17_H
#define TRISM_M17_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint64_t lesson_s58_top(uint64_t x);
uint64_t lesson_s58_turn(uint64_t x);
uint64_t lesson_s58_tick(uint64_t j);
uint64_t lesson_s58_count(uint64_t length, uint64_t position);
uint64_t lesson_s58_undo(uint64_t newpos, uint64_t speed);
uint64_t lesson_s58_middle(uint64_t speed, uint64_t step);
#ifdef __cplusplus
}
#endif
#endif
