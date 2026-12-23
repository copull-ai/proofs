/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_P01_H
#define TRISM_P01_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_modal_cap(uint8_t amplitude, uint8_t cap);
uint32_t trism_modal_measure(uint8_t weight, uint8_t low, uint8_t high);
#ifdef __cplusplus
}
#endif
#endif
