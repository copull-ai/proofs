/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_b55_critical64(uint64_t before, uint64_t after) {
    return !before && after;
}

uint64_t lesson_b55_permit64(uint64_t edge, uint64_t shut_a, uint64_t shut_b) {
    return edge && !shut_a && !shut_b;
}
