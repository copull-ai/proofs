/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint32_t copull_bernoulli_head(uint16_t pressure, uint8_t speed) {
    return (uint32_t)pressure + pressure + (uint32_t)speed * speed;
}

uint32_t copull_bernoulli_flux(uint8_t area, uint8_t speed) {
    return (uint32_t)area * speed;
}

uint8_t copull_bernoulli_crest(uint8_t old, uint8_t potential) {
    return potential > old ? potential : old;
}
