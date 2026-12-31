/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition dispatch entry; shared replay runner lives in ../../../scripts/copull_test_harness.h */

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
    if (strcmp(entry, "copull_bernoulli_crest") == 0 && nargs == 2u) {
        return (uint64_t)copull_bernoulli_crest((uint8_t)a[0], (uint8_t)a[1]);
    }
    if (strcmp(entry, "copull_bernoulli_flux") == 0 && nargs == 2u) {
        return (uint64_t)copull_bernoulli_flux((uint8_t)a[0], (uint8_t)a[1]);
    }
    if (strcmp(entry, "copull_bernoulli_head") == 0 && nargs == 2u) {
        return (uint64_t)copull_bernoulli_head((uint16_t)a[0], (uint8_t)a[1]);
    }
    fprintf(stderr, "unknown kernel entry: %s\n", entry);
    exit(2);
    return 0u;
}

#include "../../../scripts/copull_test_harness.h"
