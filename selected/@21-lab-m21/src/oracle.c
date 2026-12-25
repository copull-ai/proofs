/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

static uint64_t l20_score(uint64_t x, uint64_t y, uint64_t z) {
    uint64_t v = 28u * x * x + 10u * y * y + 10u * z * z;
    return u64_min(33501u, v);
}

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "L20_sample16") == 0 && nargs == 3u) {
        return l20_score(args[0], args[1], args[2]);
    }
    if (strcmp(name, "L20_upperSample16") == 0 && nargs == 3u) {
        return l20_score(args[0] + 1u, args[1] + 1u, args[2] + 1u);
    }
    oracle_abort(name);
    return 0u;
}
