/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Two Kraus operators of a two-level amplitude damping channel.
   Apply twice as specified for the density matrix and keep upper digits. */
uint32_t copull_relax_arm(uint8_t u, uint8_t x) {
    return (uint32_t)u * u * x;
}
uint32_t copull_relax_decay(uint8_t u, uint8_t v, uint8_t x) {
    return ((uint32_t)u + u) * v * x;
}
uint32_t copull_relax_scale(uint8_t u, uint8_t v, uint8_t x) {
    return ((uint32_t)u * u + (uint32_t)v * v) * x;
}
