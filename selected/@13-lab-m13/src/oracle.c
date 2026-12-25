/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "S56_validQuot") == 0 && nargs == 2u) {
        uint64_t total = args[0], divisor = args[1];
        return (divisor <= (UINT64_C(1) << 32u) &&
                u128_cmp(u128_from64(total), u128_mul64(65536u, divisor)) < 0) ? 1u : 0u;
    }
    if (strcmp(name, "S56_fitProduct") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    oracle_abort(name);
    return 0u;
}
