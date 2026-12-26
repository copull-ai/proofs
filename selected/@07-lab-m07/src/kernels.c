/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b57_received64(uint64_t initial, uint64_t final) {
    return final>=initial?final-initial:0u;
}

uint64_t lesson_b57_surpass64(uint64_t initial, uint64_t final, uint64_t limit) {
    return initial<final && limit<final-initial;
}
