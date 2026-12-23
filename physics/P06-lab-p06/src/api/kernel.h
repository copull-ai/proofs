/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#ifndef TRISM_P06_H
#define TRISM_P06_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t trism_shock_entropy(uint8_t r, uint8_t P, uint8_t s, uint8_t Q);
uint32_t trism_shock_weight(uint8_t P, uint8_t u);
uint16_t trism_shock_mass(uint8_t rho, uint8_t u);
uint32_t trism_shock_energy(uint8_t rho, uint8_t u, uint8_t P);
uint32_t trism_shock_momentum(uint8_t rho, uint8_t u, uint8_t P);
#ifdef __cplusplus
}
#endif
#endif
