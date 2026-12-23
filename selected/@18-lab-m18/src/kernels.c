/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi */
/* Integer observations. All widths are part of the interface. */
#include <stdint.h>

uint64_t lesson_s59_contact(uint64_t code) {
    return code==1u;
}

uint64_t lesson_s59_radius(uint64_t s, uint64_t z) {
    return s!=0u && s==z;
}

uint64_t lesson_s59_area(uint64_t a, uint64_t b) {
    return a*b;
}
