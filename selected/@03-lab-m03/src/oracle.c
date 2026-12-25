/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "B53_insert64") == 0 && nargs == 3u) {
        return u64_max(args[0], u64_max(args[1], args[2])) == 0u ? 1u : 0u;
    }
    if (strcmp(name, "B53_level64") == 0 && nargs == 3u) {
        return args[0] != 0u ? args[2] : args[1];
    }
    if (strcmp(name, "B53_fits64") == 0 && nargs == 3u) {
        return u64_monus(args[0], args[1]) >= args[2] ? 1u : 0u;
    }
    if (strcmp(name, "B54_cost64") == 0 && nargs == 2u) {
        return (1u - u64_min(args[0], 1u)) * args[1];
    }
    if (strcmp(name, "B54_flag64") == 0 && nargs == 2u) {
        U128 s = u128_add64(args[0], args[1]);
        return (s.hi != 0u || s.lo >= 1u) ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
