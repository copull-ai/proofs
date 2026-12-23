/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_P26_H
#define TRISM_P26_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_bar_bond(uint8_t c, uint8_t x);
uint32_t trism_bar_diagonal(uint8_t k, uint8_t c, uint8_t x);
uint32_t trism_bar_determinant(uint8_t k, uint8_t c);
#ifdef __cplusplus
}
#endif
#endif
