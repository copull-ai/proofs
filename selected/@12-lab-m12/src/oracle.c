/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "S57_group") == 0 && nargs == 1u) {
        return u64_min(args[0] / 3u, 2u);
    }
    if (strcmp(name, "S57_label") == 0 && nargs == 1u) {
        uint64_t idx = args[0];
        uint64_t bonus = (idx == 0u || idx == 5u || idx == 8u) ? 1u : 0u;
        return 2u * u64_min(idx / 3u, 2u) + bonus;
    }
    if (strcmp(name, "S57_lift") == 0 && nargs == 2u) {
        return ((uint64_t)(args[0] + args[1])) >= 5u ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
