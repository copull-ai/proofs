/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#include <stdint.h>

uint32_t trism_hodge_project(uint8_t x, uint8_t y, uint8_t z) {
    return (uint16_t)x + y + z;
}

uint32_t trism_hodge_pressure(uint8_t repeated, uint8_t other) {
    return (uint16_t)repeated + repeated + other;
}

uint8_t trism_hodge_pick(uint8_t control, uint8_t at_zero, uint8_t otherwise) {
    return control == 0U ? at_zero : otherwise;
}
