/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "capacityWord") == 0 && nargs == 2u) {
        return args[1] * args[0] * args[0];
    }
    if (nargs == 4u) {
        int64_t n = (int64_t)args[0], p = (int64_t)args[1], m = (int64_t)args[2], d = (int64_t)args[3];
        int64_t delta = d * m * m - p * n * n;
        if (strcmp(name, "modeWord") == 0) return (uint64_t)((delta <= 0) + (delta < 0));
        if (strcmp(name, "marginWord") == 0) return (uint64_t)(delta < 0 ? -delta : delta);
        if (strcmp(name, "domainWord") == 0) return (n * m * d != 0 && d - p >= 0) ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
