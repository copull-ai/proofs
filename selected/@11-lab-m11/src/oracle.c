/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "B52_key64") == 0 && nargs == 1u) {
        return args[0] % 7u;
    }
    if (strcmp(name, "B52_op64") == 0 && nargs == 2u) {
        U128 sum = u128_add(u128_mul64(4u, args[0]), u128_from64(args[1]));
        uint64_t rem = 0u;
        (void)u128_divmod64(sum, 7u, &rem);
        return rem;
    }
    if (strcmp(name, "B52_pull64") == 0 && nargs == 2u) {
        /* 4*x + 4*(4*y + x) + y = 8*x + 17*y in exact unbounded integers */
        U128 t1 = u128_mul64(8u, args[1]);
        U128 t2 = u128_mul64(17u, args[0]);
        uint64_t rem = 0u;
        (void)u128_divmod64(u128_add(t1, t2), 7u, &rem);
        return rem;
    }
    oracle_abort(name);
    return 0u;
}
