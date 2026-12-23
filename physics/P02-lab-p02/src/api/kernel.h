/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_P02_H
#define TRISM_P02_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_kelvin_check(uint8_t old, uint8_t p, uint8_t proposal, uint8_t q);
uint32_t trism_kelvin_helicity(uint8_t x, uint8_t y, uint8_t z);
uint32_t trism_kelvin_period(uint8_t forward, uint8_t back);
#ifdef __cplusplus
}
#endif
#endif
