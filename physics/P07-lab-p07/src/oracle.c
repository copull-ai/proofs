/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (nargs == 3u) {
        uint64_t a = args[0], r = args[1], v = args[2];
        int west = (strncmp(name, "left", 4u) == 0);
        const char *suf;
        uint64_t base;
        if (west) {
            suf = name + 4;
            base = (a - v) & 255u;
        } else if (strncmp(name, "right", 5u) == 0) {
            suf = name + 5;
            base = (a + v) & 255u;
        } else {
            oracle_abort(name);
            return 0u;
        }
        if (strcmp(suf, "Mass") == 0) return base * r;
        if (strcmp(suf, "Momentum") == 0) return base * r * v;
        if (strcmp(suf, "Energy") == 0) return base * r * v * v;
    }
    oracle_abort(name);
    return 0u;
}
