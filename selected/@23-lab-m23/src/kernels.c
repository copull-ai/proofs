/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c62_areaTipWord(uint64_t radius) {
    return radius+radius+1u;
}

uint64_t lesson_c62_areaRowWord(uint64_t r, uint64_t m) {
    return m<=r?r*r+(m-1u):m*(m-1u)+r;
}
