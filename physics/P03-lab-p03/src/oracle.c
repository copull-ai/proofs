/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "projectWord") == 0 && nargs == 3u) {
        return args[0] + args[1] + args[2];
    }
    if (strcmp(name, "pressureWord") == 0 && nargs == 2u) {
        return 2u * args[0] + args[1];
    }
    if (strcmp(name, "pickWord") == 0 && nargs == 3u) {
        return args[0] > 0u ? args[2] : args[1];
    }
    oracle_abort(name);
    return 0u;
}
