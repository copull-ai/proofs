/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_P03_H
#define TRISM_P03_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_hodge_pick(uint8_t control, uint8_t at_zero, uint8_t otherwise);
uint32_t trism_hodge_pressure(uint8_t repeated, uint8_t other);
uint32_t trism_hodge_project(uint8_t x, uint8_t y, uint8_t z);
#ifdef __cplusplus
}
#endif
#endif
