/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_s57_group(uint64_t index) {
    return index<3u?0u:index<6u?1u:2u;
}

uint64_t lesson_s57_label(uint64_t index) {
    return 2u*(index<3u?0u:index<6u?1u:2u)+(index==0u || index==5u || index==8u);
}

uint64_t lesson_s57_lift(uint64_t s, uint64_t r) {
    return s+r>=5u;
}
