/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

static uint64_t p22_prod(int64_t a, int64_t b) {
    return (uint64_t)(((a + b) * (a + b) - (a - b) * (a - b)) / 4);
}

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "minorWord") == 0 && nargs == 4u) {
        return p22_prod((int64_t)args[0], (int64_t)args[2]) +
               p22_prod((int64_t)args[1], (int64_t)args[3]);
    }
    if (strcmp(name, "axialWord") == 0 && nargs == 2u) {
        return p22_prod((int64_t)args[0], (int64_t)args[1]);
    }
    oracle_abort(name);
    return 0u;
}
