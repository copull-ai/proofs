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
    if (strcmp(entry, "lesson_c68_arcBaseWord") == 0 && nargs == 1u) {
        return (uint64_t)lesson_c68_arcBaseWord((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_c68_arcGoalWord") == 0 && nargs == 1u) {
        return (uint64_t)lesson_c68_arcGoalWord((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_c68_arcLeftWord") == 0 && nargs == 1u) {
        return (uint64_t)lesson_c68_arcLeftWord((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_c68_arcRightWord") == 0 && nargs == 1u) {
        return (uint64_t)lesson_c68_arcRightWord((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_c69_pairIndexWord") == 0 && nargs == 1u) {
        return (uint64_t)lesson_c69_pairIndexWord((uint64_t)a[0]);
    }
    if (strcmp(entry, "lesson_c69_pairKeyWord") == 0 && nargs == 2u) {
        return (uint64_t)lesson_c69_pairKeyWord((uint64_t)a[0], (uint64_t)a[1]);
    }
    if (strcmp(entry, "lesson_c69_pairSwapWord") == 0 && nargs == 1u) {
        return (uint64_t)lesson_c69_pairSwapWord((uint64_t)a[0]);
    }
    fprintf(stderr, "unknown kernel entry: %s\n", entry);
    exit(2);
    return 0u;
}

#include "trism_test_harness.h"
