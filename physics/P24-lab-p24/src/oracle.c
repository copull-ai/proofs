/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "pointWord") == 0 && nargs == 2u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1];
        return (uint64_t)(((a + b) * (a + b) - (a - b) * (a - b)) / 4);
    }
    if (strcmp(name, "branchWord") == 0 && nargs == 3u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1], i = (int64_t)args[2];
        return (uint64_t)(i * 255 + a * i - b * i);
    }
    if (strcmp(name, "routeWord") == 0 && nargs == 3u) {
        int64_t d = (int64_t)args[0] - (int64_t)args[1];
        return (d * d > 0) ? 0u : args[2];
    }
    oracle_abort(name);
    return 0u;
}
