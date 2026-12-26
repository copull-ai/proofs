/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_s56_validQuot(uint64_t total, uint64_t divisor) {
    return divisor<=UINT64_C(4294967296) && total<(divisor<<16u);
}

uint64_t lesson_s56_fitProduct(uint64_t factor, uint64_t digit) {
    return factor*digit;
}
