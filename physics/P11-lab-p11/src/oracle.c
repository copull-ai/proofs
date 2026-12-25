/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "guardWord") == 0 && nargs == 2u) {
        return args[0] >= 2u * args[1] ? 1u : 0u;
    }
    if (strcmp(name, "massWord") == 0 && nargs == 2u) {
        return 2u * args[0] + args[1];
    }
    if (strcmp(name, "cellWord") == 0 && nargs == 5u) {
        int64_t k = (int64_t)args[0], c = (int64_t)args[1];
        int64_t l = (int64_t)args[2], x = (int64_t)args[3], r = (int64_t)args[4];
        int64_t res = (2 * k + c) * x + k * ((l - x) + (r - x));
        return (uint64_t)res;
    }
    oracle_abort(name);
    return 0u;
}
