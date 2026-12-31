/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P12_H
#define COPULL_P12_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t copull_lattice_credit(uint8_t x);
uint8_t copull_lattice_debit(uint8_t x);
uint8_t copull_lattice_gate(uint8_t a, uint8_t b, uint8_t c, uint8_t d);
uint16_t copull_lattice_mass(uint8_t a, uint8_t b, uint8_t c, uint8_t d);
uint16_t copull_lattice_pair(uint8_t x, uint8_t y);
#ifdef __cplusplus
}
#endif
#endif
