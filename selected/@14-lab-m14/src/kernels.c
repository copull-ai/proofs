/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b51_bit64(uint64_t a, uint64_t b) {
    return a<b;
}

uint64_t lesson_b51_aim64(uint64_t a, uint64_t b, uint64_t direction) {
    return direction==0u?(a<b?b-a:0u):(a>b?a-b:0u);
}

uint64_t lesson_b51_emit64(uint64_t a, uint64_t b, uint64_t step) {
    return a<b ? (b-a<step || step<b-a-step) : (a-b>=step && a-b-step<step);
}
