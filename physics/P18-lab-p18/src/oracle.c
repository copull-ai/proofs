/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "diagonalWord") == 0 && nargs == 2u) {
        return args[0] * args[0] * args[1];
    }
    if (strcmp(name, "couplingWord") == 0 && nargs == 3u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1], z = (int64_t)args[2];
        return (uint64_t)((((a + b) * (a + b) - (a - b) * (a - b)) * z) / 2);
    }
    if (strcmp(name, "axisWord") == 0 && nargs == 3u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1], z = (int64_t)args[2];
        return (uint64_t)((((a + b) * (a + b) + (a - b) * (a - b)) * z) / 2);
    }
    oracle_abort(name);
    return 0u;
}
