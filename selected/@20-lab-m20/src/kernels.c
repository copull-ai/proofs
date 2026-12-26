/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_r65_cut(uint64_t x, uint64_t step) {
    return x<step?x:x-step;
}

uint64_t lesson_r65_recover(uint64_t x) {
    uint64_t q=0;
    uint16_t rem=0;
    for (unsigned i=71u; i>0u; --i) {
        unsigned bit=i<=7u?0u:(unsigned)((x>>(i-8u))&1u);
        rem=(uint16_t)(2u*rem+bit);
        q=(q<<1u)+(rem>=225u);
        if (rem>=225u) rem=(uint16_t)(rem-225u);
    }
    return q+(rem!=0u);
}
