/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "nodeWord") == 0 && nargs == 4u) {
        int64_t l = (int64_t)args[0], r = (int64_t)args[1], x = (int64_t)args[2], y = (int64_t)args[3];
        int64_t left = (r - l) * x + 2 * l * y;
        int64_t right = (l - r) * y + 2 * r * x;
        if (left + (l + r) * x != right + (l + r) * y) exit(2);
        return (uint64_t)(left + (l + r) * x);
    }
    if (strcmp(name, "spanWord") == 0 && nargs == 3u) {
        return args[0] * args[2] + args[1] * args[2];
    }
    if (strcmp(name, "matchWord") == 0 && nargs == 2u) {
        int64_t d = (int64_t)args[1] - (int64_t)args[0];
        return d * d == 0 ? 1u : 0u;
    }
    if (strcmp(name, "passiveWord") == 0 && nargs == 2u) {
        int64_t d = (int64_t)args[0], m = (int64_t)args[1];
        return d * d - m * m >= 0 ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
