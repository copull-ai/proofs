/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "guardWord") == 0 && nargs == 3u) {
        return args[1] >= args[2] ? args[0] : 0u;
    }
    if (strcmp(name, "centerWord") == 0 && nargs == 4u) {
        uint64_t q = args[0], k = args[1], x = args[2], y = args[3];
        return u64_monus(q, k) * x + u64_monus(k, q) * y;
    }
    if (strcmp(name, "sumWord") == 0 && nargs == 3u) {
        return args[0] + args[1] * args[2];
    }
    oracle_abort(name);
    return 0u;
}
