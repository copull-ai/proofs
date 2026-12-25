/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "C59_wilsonAdvanceWord") == 0 && nargs == 1u) {
        return args[0] * 256u;
    }
    if (strcmp(name, "C59_wilsonCursorWord") == 0 && nargs == 2u) {
        uint64_t bound = args[0], cursor = args[1];
        uint64_t step = (u128_cmp(u128_add64(cursor, 1u), u128_from64(bound)) < 0) ? 1u : 0u;
        return cursor + step;
    }
    if (strcmp(name, "C60_rootSpanWord") == 0 && nargs == 2u) {
        uint64_t bound = args[0], radius = args[1];
        if (bound <= 1u || radius >= bound) return 0u;
        /* radius < bound <= UINT64_MAX => radius + 1 <= UINT64_MAX */
        return u128_cmp(u128_mul64(radius + 1u, radius + 1u), u128_from64(bound)) > 0 ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
