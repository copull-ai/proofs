/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "levelWord") == 0 && nargs == 2u) {
        return args[0] + args[1];
    }
    if (strcmp(name, "crestWord") == 0 && nargs == 2u) {
        return u64_max(args[0], args[1]);
    }
    if (strcmp(name, "depthWord") == 0 && nargs == 3u) {
        uint64_t x = args[0], y = args[1], z = args[2];
        return u64_monus(x + y, u64_max(y, z));
    }
    if (strcmp(name, "fluxWord") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    if (strcmp(name, "sourceWord") == 0 && nargs == 2u) {
        return u64_monus(args[0] * args[0], args[1] * args[1]);
    }
    if (strcmp(name, "forceWord") == 0 && nargs == 3u) {
        uint64_t x = args[0], y = args[1], z = args[2];
        return y * y + z * z + 2u * u64_monus(x * x, y * y);
    }
    oracle_abort(name);
    return 0u;
}
