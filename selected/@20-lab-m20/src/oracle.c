/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "R65_cut") == 0 && nargs == 2u) {
        return args[0] >= args[1] ? (args[0] - args[1]) : args[0];
    }
    if (strcmp(name, "R65_recover") == 0 && nargs == 1u) {
        U128 num = u128_add(u128_mul64(128u, args[0]), u128_from64(224u));
        U128 q = u128_divmod64(num, 225u, NULL);
        return q.lo;
    }
    oracle_abort(name);
    return 0u;
}
