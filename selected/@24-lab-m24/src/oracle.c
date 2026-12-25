/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "B49_order64") == 0 && nargs == 3u) {
        uint64_t first = args[0], second = args[1], t = args[2];
        uint64_t a = (t >= first) ? 1u : 0u;
        uint64_t b = (u128_cmp(u128_from64(t), u128_add64(first, second)) >= 0) ? 1u : 0u;
        return a + b;
    }
    if (strcmp(name, "B49_requested64") == 0 && nargs == 3u) {
        uint64_t first = args[0], second = args[1], slot = args[2];
        if (slot == 0u) return first;
        if (slot == 1u) return second;
        return 0u;
    }
    if (strcmp(name, "B50_count64") == 0 && nargs == 2u) {
        U128 lhs = u128_add64(args[0], 1u);
        U128 rhs = u128_mul64(2u, args[1]);
        return u128_cmp(lhs, rhs) == 0 ? 1u : 0u;
    }
    if (strcmp(name, "B50_mirror64") == 0 && nargs == 2u) {
        return u64_monus(args[0], args[1]);
    }
    oracle_abort(name);
    return 0u;
}
