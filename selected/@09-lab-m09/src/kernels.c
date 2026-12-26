/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c66_lcmEvenWord(uint64_t value) {
    return (value&1u)==0u;
}

uint64_t lesson_c66_lcmBothWord(uint64_t old, uint64_t flag) {
    return old==1u && flag==1u;
}

uint64_t lesson_c66_lcmUpperWord(uint64_t left, uint64_t right) {
    return left<right?right:left;
}
