/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c58_pellScaleWord(uint64_t x, uint64_t factor) {
    return x*factor;
}

uint64_t lesson_c58_pellStepWord(uint64_t x, uint64_t prior, uint64_t increment) {
    return ((prior+increment)<<32u)<=x?prior+increment:prior;
}
