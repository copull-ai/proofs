/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "R71_clamp") == 0 && nargs == 2u) {
        return u64_min(args[1], args[0]);
    }
    if (strcmp(name, "R71_direct") == 0 && nargs == 2u) {
        return u128_cmp(u128_add64(args[0], 1u), u128_from64(args[1])) < 0 ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
