/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C58_pellScaleWord") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    if (strcmp(name, "C58_pellStepWord") == 0 && nargs == 3u) {
        uint64_t x = args[0], prior = args[1], increment = args[2];
        uint64_t next = prior + increment;
        return (next & UINT64_C(0xffffffff)) <= (x >> 32u) ? next : prior;
    }
    oracle_abort(name);
    return 0u;
}
