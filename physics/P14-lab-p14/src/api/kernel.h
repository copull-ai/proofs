/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#ifndef COPULL_P14_H
#define COPULL_P14_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
uint8_t copull_transport_mode(uint8_t q, uint8_t d, uint8_t v);
uint8_t copull_transport_monotone(uint8_t q, uint8_t d, uint8_t v);
uint32_t copull_transport_sum(uint8_t q, uint8_t d, uint8_t v, uint8_t x, uint8_t y, uint8_t z);
#ifdef __cplusplus
}
#endif
#endif
