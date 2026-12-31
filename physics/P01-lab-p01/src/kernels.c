/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>

uint8_t copull_modal_cap(uint8_t amplitude, uint8_t cap) {
    return amplitude > cap ? cap : amplitude;
}

uint32_t copull_modal_measure(uint8_t weight, uint8_t low, uint8_t high) {
    return (uint32_t)low * low + (uint32_t)high * high * weight;
}
