/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b52_key64(uint64_t x) {
    uint64_t r=0;
    for (unsigned i=64u; i>0u; --i) {
        r=r+r+((x>>(i-1u))&1u);
        if (r>=7u) r-=7u;
    }
    return r;
}

uint64_t lesson_b52_op64(uint64_t y, uint64_t x) {
    uint64_t r=(lesson_b52_key64(y)<<2u)+lesson_b52_key64(x);
    if (r>=28u) r-=28u;
    if (r>=14u) r-=14u;
    if (r>=7u) r-=7u;
    return r;
}

uint64_t lesson_b52_pull64(uint64_t y, uint64_t x) {
    return lesson_b52_op64(x,lesson_b52_op64(lesson_b52_op64(y,x),y));
}
