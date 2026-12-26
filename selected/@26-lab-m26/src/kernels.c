/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c59_wilsonAdvanceWord(uint64_t carry) {
    return carry<<8u;
}

uint64_t lesson_c59_wilsonCursorWord(uint64_t bound, uint64_t cursor) {
    return bound>=2u && cursor<bound-1u?cursor+1u:cursor;
}

uint64_t lesson_c60_rootSpanWord(uint64_t bound, uint64_t radius) {
    return bound>1u && radius<bound && (radius>=UINT64_C(4294967295) || bound<(radius+1u)*(radius+1u));
}
