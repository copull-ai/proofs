/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c65_chainHitWord(uint64_t threshold, uint64_t score) {
    return score>=threshold;
}

uint64_t lesson_c65_chainFreeWord(uint64_t threshold, uint64_t score) {
    return score<threshold?threshold-score:0u;
}

uint64_t lesson_c65_chainJoinWord(uint64_t seen, uint64_t hit) {
    return seen?1u:hit;
}
