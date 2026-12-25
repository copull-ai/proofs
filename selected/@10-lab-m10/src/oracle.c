/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "B55_critical64") == 0 && nargs == 2u) {
        return (args[1] > 0u && args[0] == 0u) ? 1u : 0u;
    }
    if (strcmp(name, "B55_permit64") == 0 && nargs == 3u) {
        U128 s = u128_add64(args[1], args[2]);
        return (args[0] > 0u && s.hi == 0u && s.lo == 0u) ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
