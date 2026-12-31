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
    if (strcmp(entry, "copull_shock_entropy") == 0 && nargs == 4u) {
        return (uint64_t)copull_shock_entropy((uint8_t)a[0], (uint8_t)a[1], (uint8_t)a[2], (uint8_t)a[3]);
    }
    if (strcmp(entry, "copull_shock_weight") == 0 && nargs == 2u) {
        return (uint64_t)copull_shock_weight((uint8_t)a[0], (uint8_t)a[1]);
    }
    if (strcmp(entry, "copull_shock_mass") == 0 && nargs == 2u) {
        return (uint64_t)copull_shock_mass((uint8_t)a[0], (uint8_t)a[1]);
    }
    if (strcmp(entry, "copull_shock_energy") == 0 && nargs == 3u) {
        return (uint64_t)copull_shock_energy((uint8_t)a[0], (uint8_t)a[1], (uint8_t)a[2]);
    }
    if (strcmp(entry, "copull_shock_momentum") == 0 && nargs == 3u) {
        return (uint64_t)copull_shock_momentum((uint8_t)a[0], (uint8_t)a[1], (uint8_t)a[2]);
    }
    fprintf(stderr, "unknown kernel entry: %s\n", entry);
    exit(2);
    return 0u;
}

#include "../../../scripts/copull_test_harness.h"
