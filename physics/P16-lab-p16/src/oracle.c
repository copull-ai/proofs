/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (nargs == 2u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1];
        if (strcmp(name, "scaleWord") == 0) return (uint64_t)(2 * b * a * a);
        if (strcmp(name, "kickWord") == 0) return (uint64_t)(((a + b) * (a + b) - (a - b) * (a - b)) / 4);
        if (strcmp(name, "stableWord") == 0) return (4 * a * a - b * b > 0) ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
