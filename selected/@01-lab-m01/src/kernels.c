/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_r70_changes(uint64_t before, uint64_t after) {
    return before!=after;
}

uint64_t lesson_r70_ready(uint64_t position) {
    return position<(UINT64_C(1)<<63u);
}

uint64_t lesson_r70_gap(uint64_t x, uint64_t y) {
    return x>y?x-y:y-x;
}

uint64_t lesson_r70_spend(uint64_t x, uint64_t y) {
    return x<y?x+(y-x):x-(x-y);
}
