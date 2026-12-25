/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "entropyWord") == 0 && nargs == 4u) {
        uint64_t r = args[0], p = args[1], s = args[2], q = args[3];
        return p * s * s <= q * r * r ? 1u : 0u;
    }
    if (strcmp(name, "massWord") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    if (strcmp(name, "heatWord") == 0 && nargs == 2u) {
        return args[0] * args[1] * args[1];
    }
    if (strcmp(name, "powerWord") == 0 && nargs == 3u) {
        uint64_t a = args[0], v = args[1], p0 = args[2];
        return a * v * v * v + p0 * v;
    }
    if (strcmp(name, "thrustWord") == 0 && nargs == 3u) {
        uint64_t a = args[0], v = args[1], p0 = args[2];
        return 4u * a * v * v + p0;
    }
    oracle_abort(name);
    return 0u;
}
