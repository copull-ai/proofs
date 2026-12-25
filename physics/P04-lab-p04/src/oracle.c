/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "maximumWord") == 0 && nargs == 2u) {
        return u64_max(args[0], args[1]);
    }
    if (strcmp(name, "growthWord") == 0 && nargs == 3u) {
        uint64_t w = args[0], h = args[1], r = args[2];
        return (r + 1u) * w + h * w * w;
    }
    if (strcmp(name, "observeWord") == 0 && nargs == 3u) {
        return u64_max(args[0], args[1] * args[2]);
    }
    if (strcmp(name, "safeWord") == 0 && nargs == 2u) {
        return args[0] <= args[1] + 1u ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
