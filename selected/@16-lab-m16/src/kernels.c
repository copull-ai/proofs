/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_s58_top(uint64_t x) {
    return x>>63u;
}

uint64_t lesson_s58_turn(uint64_t x) {
    return x+x;
}

uint64_t lesson_s58_tick(uint64_t j) {
    return j+1u;
}

uint64_t lesson_s58_count(uint64_t length, uint64_t position) {
    return position<length;
}

uint64_t lesson_s58_undo(uint64_t newpos, uint64_t speed) {
    return newpos<speed;
}

uint64_t lesson_s58_middle(uint64_t speed, uint64_t step) {
    return step<speed && step<speed-step;
}
