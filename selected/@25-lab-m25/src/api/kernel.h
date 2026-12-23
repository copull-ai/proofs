/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_M25_H
#define TRISM_M25_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint64_t lesson_c65_chainHitWord(uint64_t threshold, uint64_t score);
uint64_t lesson_c65_chainFreeWord(uint64_t threshold, uint64_t score);
uint64_t lesson_c65_chainJoinWord(uint64_t seen, uint64_t hit);
#ifdef __cplusplus
}
#endif
#endif
