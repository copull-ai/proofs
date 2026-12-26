/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c68_arcBaseWord(uint64_t k) {
    return k<2u || k>31u?0u:(UINT64_C(1)<<k)-1u;
}

uint64_t lesson_c68_arcGoalWord(uint64_t k) {
    if (k<2u || k>31u) return 0u;
    uint64_t base=UINT64_C(1)<<k;
    return ((base-k-1u)<<(k+1u))+k+1u;
}

uint64_t lesson_c68_arcLeftWord(uint64_t k) {
    if (k<2u || k>31u) return 0u;
    uint64_t base=UINT64_C(1)<<k;
    return ((base-k-1u)<<(k+1u))+k+k;
}

uint64_t lesson_c68_arcRightWord(uint64_t k) {
    return k<2u || k>31u?0u:UINT64_C(2)<<k;
}

uint64_t lesson_c69_pairKeyWord(uint64_t index, uint64_t side) {
    return index==0u || index>31u || side>1u?0u:index+31u*side;
}

uint64_t lesson_c69_pairSwapWord(uint64_t code) {
    return code>=32u && code<=62u;
}

uint64_t lesson_c69_pairIndexWord(uint64_t code) {
    return code>62u?0u:code>31u?code-31u:code;
}
