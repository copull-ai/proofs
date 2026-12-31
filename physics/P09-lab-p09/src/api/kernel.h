/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P09_H
#define COPULL_P09_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t copull_lake_crest(uint8_t b, uint8_t c);
uint8_t copull_lake_depth(uint8_t h, uint8_t b, uint8_t c);
uint16_t copull_lake_flux(uint8_t speed, uint8_t depth);
uint32_t copull_lake_force(uint8_t h, uint8_t d, uint8_t e);
uint16_t copull_lake_level(uint8_t bottom, uint8_t depth);
uint16_t copull_lake_source(uint8_t h, uint8_t d);
#ifdef __cplusplus
}
#endif
#endif
