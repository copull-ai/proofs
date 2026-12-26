/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_r72_nonzero(uint64_t value) {
    return value!=0u;
}

uint64_t lesson_r72_addAlarm(uint64_t x, uint64_t y) {
    return UINT64_MAX-x<y;
}
