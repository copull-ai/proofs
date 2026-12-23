/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b58_spill64(uint64_t x, uint64_t y) {
    return x>UINT64_MAX-y;
}

uint64_t lesson_b58_payload64(uint64_t x, uint64_t y, uint64_t carry) {
    return x+y+carry;
}

uint64_t lesson_b59_payload64(uint64_t x, uint64_t y, uint64_t carry) {
    return x+y+carry;
}

uint64_t lesson_b59_reverse64(uint64_t value, uint64_t x, uint64_t carry) {
    return value-carry-x;
}
