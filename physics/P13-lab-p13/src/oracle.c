/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "heatWord") == 0 && nargs == 2u) {
        return args[0] + args[1];
    }
    if (strcmp(name, "pairWord") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    if (strcmp(name, "scaleWord") == 0 && nargs == 3u) {
        return args[2] * (args[0] + args[1]);
    }
    if (strcmp(name, "checkWord") == 0 && nargs == 4u) {
        int64_t c = (int64_t)args[0], d = (int64_t)args[1], x = (int64_t)args[2], y = (int64_t)args[3];
        return (c + d) * y - c * (x + y) >= 0 ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
