/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#include <stdint.h>

/* Cayley update for the body angular momentum of a free symmetric top. */
uint32_t trism_top_diagonal(uint8_t u, uint8_t x) {
    return (uint32_t)u * u * x;
}
uint32_t trism_top_coupling(uint8_t u, uint8_t v, uint8_t x) {
    return ((uint32_t)u + u) * v * x;
}
uint32_t trism_top_axis(uint8_t u, uint8_t v, uint8_t x) {
    return ((uint32_t)u * u + (uint32_t)v * v) * x;
}
