/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_M02_H
#define TRISM_M02_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint64_t lesson_r71_clamp(uint64_t value, uint64_t limit);
uint64_t lesson_r71_direct(uint64_t n, uint64_t ceiling);
#ifdef __cplusplus
}
#endif
#endif
