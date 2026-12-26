/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b56_rise64(uint64_t before, uint64_t after) {
    return before<after?after-before:0u;
}

uint64_t lesson_b56_triple64(uint64_t a, uint64_t b, uint64_t c) {
    return a!=0u && b!=0u && c!=0u;
}
