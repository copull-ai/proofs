/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C63_echoReadWord") == 0 && nargs == 2u) {
        return u64_min(1u, args[0]) * (1u + u64_min(1u, args[1]));
    }
    if (strcmp(name, "C63_echoShareWord") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    oracle_abort(name);
    return 0u;
}
