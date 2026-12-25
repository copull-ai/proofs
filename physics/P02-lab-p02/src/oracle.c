/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "periodWord") == 0 && nargs == 2u) {
        return args[0] + args[1];
    }
    if (strcmp(name, "checkWord") == 0 && nargs == 4u) {
        int64_t a = (int64_t)args[0], p = (int64_t)args[1], b = (int64_t)args[2], q = (int64_t)args[3];
        return (a - b) == (q - p) ? 1u : 0u;
    }
    if (strcmp(name, "helicityWord") == 0 && nargs == 3u) {
        uint64_t x = args[0], y = args[1], z = args[2];
        return 2u * (x * y + x * z + y * z + z * z);
    }
    oracle_abort(name);
    return 0u;
}
