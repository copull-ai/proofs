/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "B56_rise64") == 0 && nargs == 2u) {
        return u64_monus(args[1], args[0]);
    }
    if (strcmp(name, "B56_triple64") == 0 && nargs == 3u) {
        return u64_min(args[0], u64_min(args[1], args[2])) > 0u ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
