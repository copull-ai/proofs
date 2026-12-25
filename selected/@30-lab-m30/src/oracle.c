/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C64_duoMinusWord") == 0 && nargs == 2u) {
        return args[0] - args[1];
    }
    if (strcmp(name, "C64_duoPlusWord") == 0 && nargs == 2u) {
        return args[0] + args[1];
    }
    if (strcmp(name, "C64_duoUpperWord") == 0 && nargs == 2u) {
        uint64_t low = args[0], second = args[1];
        /* Euclidean (second - low) mod (2^64 - 1) */
        if (second >= low) {
            return (second - low) % UINT64_MAX;
        }
        return (UINT64_MAX - (low - second)) % UINT64_MAX;
    }
    oracle_abort(name);
    return 0u;
}
