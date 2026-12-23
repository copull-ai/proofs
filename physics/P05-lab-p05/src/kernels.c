/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#include <stdint.h>

uint32_t trism_bernoulli_head(uint16_t pressure, uint8_t speed) {
    return (uint32_t)pressure + pressure + (uint32_t)speed * speed;
}

uint32_t trism_bernoulli_flux(uint8_t area, uint8_t speed) {
    return (uint32_t)area * speed;
}

uint8_t trism_bernoulli_crest(uint8_t old, uint8_t potential) {
    return potential > old ? potential : old;
}
