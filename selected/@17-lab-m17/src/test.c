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
    if (strcmp(entry, "lesson_s58_count") == 0 && nargs == 2u) {
        return (uint64_t)lesson_s58_count((uint64_t)a[0], (uint64_t)a[1]);
    }
    if (strcmp(entry, "lesson_s58_middle") == 0 && nargs == 2u) {
        return (uint64_t)lesson_s58_middle((uint64_t)a[0], (uint64_t)a[1]);
    }
    if (strcmp(entry, "lesson_s58_tick") == 0 && nargs == 1u) {
        return (uint64_t)lesson_s58_tick((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_s58_top") == 0 && nargs == 1u) {
        return (uint64_t)lesson_s58_top((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_s58_turn") == 0 && nargs == 1u) {
        return (uint64_t)lesson_s58_turn((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_s58_undo") == 0 && nargs == 2u) {
        return (uint64_t)lesson_s58_undo((uint64_t)a[0], (uint64_t)a[1]);
    }
    fprintf(stderr, "unknown kernel entry: %s\n", entry);
    exit(2);
    return 0u;
}

#include "trism_test_harness.h"
