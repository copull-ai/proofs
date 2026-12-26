/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_r71_clamp(uint64_t value, uint64_t limit) {
    return value<limit?value:limit;
}

uint64_t lesson_r71_direct(uint64_t n, uint64_t ceiling) {
    return n<ceiling && ceiling-n>1u;
}
