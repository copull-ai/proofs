/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c64_duoMinusWord(uint64_t y, uint64_t value) {
    return y-value;
}

uint64_t lesson_c64_duoPlusWord(uint64_t y, uint64_t value) {
    return y+value;
}

uint64_t lesson_c64_duoUpperWord(uint64_t low, uint64_t second) {
    return second>=low?(second-low==UINT64_MAX?0u:second-low):UINT64_MAX-(low-second);
}
