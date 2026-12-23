/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_c63_echoReadWord(uint64_t hi, uint64_t lo) {
    return hi==0u?0u:lo==0u?1u:2u;
}

uint64_t lesson_c63_echoShareWord(uint64_t left, uint64_t right) {
    return left*right;
}
