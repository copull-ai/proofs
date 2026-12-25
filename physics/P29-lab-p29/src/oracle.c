/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "pivotWord") == 0 && nargs == 4u) {
        uint64_t x = args[0], u = args[1], y = args[2], v = args[3];
        return (x + u) * (y + v) - u * y;
    }
    if (strcmp(name, "edgeWord") == 0 && nargs == 3u) {
        return args[0] * args[2] + args[1] * args[2];
    }
    if (strcmp(name, "bondWord") == 0 && nargs == 2u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1];
        return (uint64_t)(((a + b) * (a + b) - (a - b) * (a - b)) / 4);
    }
    oracle_abort(name);
    return 0u;
}
