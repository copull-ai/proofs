/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition dispatch entry; shared replay runner lives in ../../scripts/trism_test_harness.h */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "api/kernel.h"

static uint64_t call_kernel(const char *entry, const uint64_t *a, size_t nargs) {
    if (strcmp(entry, "lesson_b53_fits64") == 0 && nargs == 3u) {
        return (uint64_t)lesson_b53_fits64((uint64_t)a[0], (uint64_t)a[1], (uint64_t)a[2]);
    }
    if (strcmp(entry, "lesson_b53_insert64") == 0 && nargs == 3u) {
        return (uint64_t)lesson_b53_insert64((uint64_t)a[0], (uint64_t)a[1], (uint64_t)a[2]);
    }
    if (strcmp(entry, "lesson_b53_level64") == 0 && nargs == 3u) {
        return (uint64_t)lesson_b53_level64((uint64_t)a[0], (uint64_t)a[1], (uint64_t)a[2]);
    }
    if (strcmp(entry, "lesson_b54_cost64") == 0 && nargs == 2u) {
        return (uint64_t)lesson_b54_cost64((uint64_t)a[0], (uint64_t)a[1]);
    }
    if (strcmp(entry, "lesson_b54_flag64") == 0 && nargs == 2u) {
        return (uint64_t)lesson_b54_flag64((uint64_t)a[0], (uint64_t)a[1]);
    }
    fprintf(stderr, "unknown kernel entry: %s\n", entry);
    exit(2);
    return 0u;
}

#include "trism_test_harness.h"
