/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "S60_digit") == 0 && nargs == 1u) {
        return args[0] < 7u ? 1u : 0u;
    }
    if (strcmp(name, "S60_disjoint") == 0 && nargs == 1u) {
        return (args[0] >= 2u && args[0] <= 5u) ? 1u : 0u;
    }
    if (strcmp(name, "S60_encode") == 0 && nargs == 2u) {
        return 7u * args[0] + args[1];
    }
    oracle_abort(name);
    return 0u;
}
