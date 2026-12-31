/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "S58_top") == 0 && nargs == 1u) {
        return args[0] >= (UINT64_C(1) << 63u) ? 1u : 0u;
    }
    if (strcmp(name, "S58_turn") == 0 && nargs == 1u) {
        return args[0] * 2u;
    }
    if (strcmp(name, "S58_tick") == 0 && nargs == 1u) {
        return args[0] + 1u;
    }
    if (strcmp(name, "S58_count") == 0 && nargs == 2u) {
        return args[0] > args[1] ? 1u : 0u;
    }
    if (strcmp(name, "S58_undo") == 0 && nargs == 2u) {
        return args[0] < args[1] ? 1u : 0u;
    }
    if (strcmp(name, "S58_middle") == 0 && nargs == 2u) {
        return u128_cmp(u128_mul64(2u, args[1]), u128_from64(args[0])) < 0 ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
