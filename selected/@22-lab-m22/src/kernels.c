/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_s61_flip(uint64_t bit) {
    return !bit;
}

uint64_t lesson_s61_sum(uint64_t left, uint64_t right) {
    return left+right;
}

uint64_t lesson_s61_same(uint64_t left, uint64_t right) {
    return left==right;
}

uint64_t lesson_s62_trit(uint64_t x) {
    return x<=2u;
}

uint64_t lesson_s62_opp(uint64_t x) {
    return x==0u?0u:3u-x;
}

uint64_t lesson_s62_equal(uint64_t a, uint64_t b) {
    return a==b;
}
