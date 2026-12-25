/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "capWord") == 0 && nargs == 2u) {
        return u64_min(args[0], args[1]);
    }
    if (strcmp(name, "measureWord") == 0 && nargs == 3u) {
        uint64_t k = args[0], x = args[1], y = args[2];
        return x * x + k * y * y;
    }
    oracle_abort(name);
    return 0u;
}
