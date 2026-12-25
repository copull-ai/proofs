/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

static int p14_power(int64_t q, int64_t d, int64_t v, int64_t p, int64_t t) {
    int64_t a = q * (p + t) - 4 * d * p;
    int64_t rhs = q * (p + t);
    return a * a + 16 * v * v * p * t <= rhs * rhs;
}

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "orderWord") == 0 && nargs == 3u) {
        int64_t q = (int64_t)args[0], d = (int64_t)args[1], v = (int64_t)args[2];
        return (q - 2 * d >= 0 && d - v >= 0 && d + v >= 0) ? 1u : 0u;
    }
    if (strcmp(name, "modeWord") == 0 && nargs == 3u) {
        int64_t q = (int64_t)args[0], d = (int64_t)args[1], v = (int64_t)args[2];
        return (p14_power(q, d, v, 1, 0) && p14_power(q, d, v, 1, d * q + 1)) ? 1u : 0u;
    }
    if (strcmp(name, "sumWord") == 0 && nargs == 6u) {
        int64_t q = (int64_t)args[0], d = (int64_t)args[1], v = (int64_t)args[2];
        int64_t x = (int64_t)args[3], y = (int64_t)args[4], z = (int64_t)args[5];
        int64_t signed_val = q * y + d * (x - 2 * y + z) + v * (x - z);
        return (uint64_t)(signed_val + 2 * d * y + v * z);
    }
    oracle_abort(name);
    return 0u;
}
