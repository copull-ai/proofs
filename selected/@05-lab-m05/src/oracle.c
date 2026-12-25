/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C68_arcBaseWord") == 0 && nargs == 1u) {
        uint64_t k = args[0];
        return (k >= 2u && k <= 31u) ? ((UINT64_C(1) << k) - 1u) : 0u;
    }
    if (strcmp(name, "C68_arcGoalWord") == 0 && nargs == 1u) {
        uint64_t k = args[0];
        return (k >= 2u && k <= 31u)
            ? ((UINT64_C(1) << (k + 1u)) * ((UINT64_C(1) << k) - k - 1u) + k + 1u)
            : 0u;
    }
    if (strcmp(name, "C68_arcLeftWord") == 0 && nargs == 1u) {
        uint64_t k = args[0];
        return (k >= 2u && k <= 31u)
            ? ((UINT64_C(1) << (k + 1u)) * ((UINT64_C(1) << k) - k - 1u) + 2u * k)
            : 0u;
    }
    if (strcmp(name, "C68_arcRightWord") == 0 && nargs == 1u) {
        uint64_t k = args[0];
        return (k >= 2u && k <= 31u) ? (UINT64_C(1) << (k + 1u)) : 0u;
    }
    if (strcmp(name, "C69_pairKeyWord") == 0 && nargs == 2u) {
        uint64_t index = args[0], side = args[1];
        return (index >= 1u && index <= 31u && side < 2u) ? (index + 31u * side) : 0u;
    }
    if (strcmp(name, "C69_pairSwapWord") == 0 && nargs == 1u) {
        uint64_t code = args[0];
        return (code >= 32u && code <= 62u) ? 1u : 0u;
    }
    if (strcmp(name, "C69_pairIndexWord") == 0 && nargs == 1u) {
        uint64_t code = args[0];
        return (code >= 1u && code <= 62u) ? (1u + (code - 1u) % 31u) : 0u;
    }
    oracle_abort(name);
    return 0u;
}
