/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../../scripts/copull_u128.h */

#include "../../../scripts/copull_u128.h"

uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C62_areaTipWord") == 0 && nargs == 1u) {
        uint64_t r = args[0];
        /* ((r + 1)^2 - r^2) mod 2^64 = (2*r + 1) mod 2^64 */
        return 2u * r + 1u;
    }
    if (strcmp(name, "C62_areaRowWord") == 0 && nargs == 2u) {
        uint64_t r = args[0], m = args[1];
        return r >= m ? (r * r + m - 1u) : (m * m - m + r);
    }
    oracle_abort(name);
    return 0u;
}
