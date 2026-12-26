/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c61_vietaFirstWord(uint64_t phase, uint64_t scale, uint64_t a, uint64_t b) {
    return phase==2u?scale*a-b:a;
}

uint64_t lesson_c61_vietaSecondWord(uint64_t phase, uint64_t a, uint64_t b) {
    return phase==2u?a:b;
}

uint64_t lesson_c61_vietaReverseWord(uint64_t scale, uint64_t a, uint64_t b) {
    return scale*b-a;
}
