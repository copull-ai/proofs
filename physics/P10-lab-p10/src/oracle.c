/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (nargs == 2u) {
        uint64_t a = args[0], b = args[1];
        if (strcmp(name, "scaleWord") == 0) return a * b;
        if (strcmp(name, "lowerWord") == 0) return u64_max(a, b);
        if (strcmp(name, "upperWord") == 0) return u64_min(a, b);
        if (strcmp(name, "slopeWord") == 0) return a < b ? 1u : 0u;
        if (strcmp(name, "densityWord") == 0) return u64_monus(b, a);
        if (strcmp(name, "velocityWord") == 0) return a + b;
    }
    oracle_abort(name);
    return 0u;
}
