/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef TRISM_P07_H
#define TRISM_P07_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint32_t trism_flux_west_energy(uint8_t a, uint8_t r, uint8_t v);
uint16_t trism_flux_west_mass(uint8_t a, uint8_t r, uint8_t v);
uint32_t trism_flux_west_momentum(uint8_t a, uint8_t r, uint8_t v);
uint32_t trism_flux_east_energy(uint8_t a, uint8_t r, uint8_t v);
uint16_t trism_flux_east_mass(uint8_t a, uint8_t r, uint8_t v);
uint32_t trism_flux_east_momentum(uint8_t a, uint8_t r, uint8_t v);
#ifdef __cplusplus
}
#endif
#endif
