/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_r71_clamp(uint64_t value, uint64_t limit) {
    return value<limit?value:limit;
}

uint64_t lesson_r71_direct(uint64_t n, uint64_t ceiling) {
    return n<ceiling && ceiling-n>1u;
}
