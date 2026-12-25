/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

static uint64_t b51_donate(uint64_t a, uint64_t b, uint64_t q) {
    return (a >= b && (a - b) >= q) ? q : 0u;
}

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "B51_bit64") == 0 && nargs == 2u) {
        return args[1] > args[0] ? 1u : 0u;
    }
    if (strcmp(name, "B51_aim64") == 0 && nargs == 3u) {
        return args[2] != 0u ? u64_monus(args[0], args[1]) : u64_monus(args[1], args[0]);
    }
    if (strcmp(name, "B51_emit64") == 0 && nargs == 3u) {
        uint64_t a = args[0], b = args[1], step = args[2];
        uint64_t dab = b51_donate(a, b, step);
        uint64_t dba = b51_donate(b, a, step);
        /* dab <= a - b <= a when dab > 0; dba <= b - a <= b when dba > 0. */
        U128 lhs = u128_add64(a - dab, dba);
        U128 rhs = u128_add64(b - dba, dab);
        return u128_cmp(lhs, rhs) < 0 ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
