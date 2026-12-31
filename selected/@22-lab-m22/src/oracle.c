/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "S61_flip") == 0 && nargs == 1u) {
        return 1u - u64_min(args[0], 1u);
    }
    if (strcmp(name, "S61_sum") == 0 && nargs == 2u) {
        return args[0] + args[1];
    }
    if (strcmp(name, "S61_same") == 0 && nargs == 2u) {
        return args[0] == args[1] ? 1u : 0u;
    }
    if (strcmp(name, "S62_trit") == 0 && nargs == 1u) {
        return args[0] <= 2u ? 1u : 0u;
    }
    if (strcmp(name, "S62_opp") == 0 && nargs == 1u) {
        return args[0] != 0u ? (UINT64_C(3) - args[0]) : 0u;
    }
    if (strcmp(name, "S62_equal") == 0 && nargs == 2u) {
        return args[0] == args[1] ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
