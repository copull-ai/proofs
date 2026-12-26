/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b49_order64(uint64_t first, uint64_t second, uint64_t t) {
    return t<first?0u:t-first<second?1u:2u;
}

uint64_t lesson_b49_requested64(uint64_t first, uint64_t second, uint64_t slot) {
    return slot==0u?first:slot==1u?second:0u;
}

uint64_t lesson_b50_count64(uint64_t endpoint, uint64_t count) {
    return count!=0u && count<=endpoint && endpoint-count==count-1u;
}

uint64_t lesson_b50_mirror64(uint64_t endpoint, uint64_t position) {
    return endpoint>position?endpoint-position:0u;
}
