/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_s60_digit(uint64_t x) {
    return x<7u;
}

uint64_t lesson_s60_disjoint(uint64_t distance) {
    return 2u<=distance && distance<6u;
}

uint64_t lesson_s60_encode(uint64_t x, uint64_t digit) {
    return 7u*x+digit;
}
