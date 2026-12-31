/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

/* Positive and negative numerators are sum(q,d,v,x,y,z) and sum(v,d,d,y,z,0). */
uint32_t copull_transport_sum(uint8_t q, uint8_t d, uint8_t v,
                             uint8_t x, uint8_t y, uint8_t z) {
    return ((uint32_t)d+v)*x + (uint32_t)q*y + (uint32_t)d*z;
}
uint8_t copull_transport_monotone(uint8_t q, uint8_t d, uint8_t v) {
    return (uint8_t)(d+d<=q && v<=d);
}
uint8_t copull_transport_mode(uint8_t q, uint8_t d, uint8_t v) {
    return (uint8_t)(d+d<=q && (uint32_t)v*v*2U <= (uint32_t)d*q);
}
