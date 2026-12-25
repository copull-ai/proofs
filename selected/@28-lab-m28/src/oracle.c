/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C61_vietaFirstWord") == 0 && nargs == 4u) {
        return args[0] == 2u ? (args[1] * args[2] - args[3]) : args[2];
    }
    if (strcmp(name, "C61_vietaSecondWord") == 0 && nargs == 3u) {
        return args[0] == 2u ? args[1] : args[2];
    }
    if (strcmp(name, "C61_vietaReverseWord") == 0 && nargs == 3u) {
        return args[0] * args[2] - args[1];
    }
    oracle_abort(name);
    return 0u;
}
