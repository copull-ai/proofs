/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Edition oracle; shared exact-integer helpers live in ../../scripts/trism_u128.h */

#include "trism_u128.h"

/* Exact multi-limb integer check for the discrete Boltzmann H-theorem product prod(n^n). */
typedef struct {
    uint32_t d[300];
    size_t len;
} BigNat;

static void bn_mul_u32(BigNat *x, uint32_t m) {
    uint64_t carry = 0u;
    size_t i;
    for (i = 0u; i < x->len; ++i) {
        uint64_t p = (uint64_t)x->d[i] * (uint64_t)m + carry;
        x->d[i] = (uint32_t)(p & 0xffffffffu);
        carry = p >> 32u;
    }
    while (carry > 0u) {
        if (x->len >= 300u) exit(2);
        x->d[x->len++] = (uint32_t)(carry & 0xffffffffu);
        carry >>= 32u;
    }
}

static void bn_measure4(BigNat *out, uint32_t p0, uint32_t p1, uint32_t p2, uint32_t p3) {
    uint32_t ps[4];
    int i;
    ps[0] = p0; ps[1] = p1; ps[2] = p2; ps[3] = p3;
    out->d[0] = 1u;
    out->len = 1u;
    for (i = 0; i < 4; ++i) {
        uint32_t k;
        for (k = 0u; k < ps[i]; ++k) {
            bn_mul_u32(out, ps[i]);
        }
    }
}

static int bn_le(const BigNat *a, const BigNat *b) {
    size_t i;
    if (a->len != b->len) return a->len < b->len;
    for (i = a->len; i > 0u; --i) {
        if (a->d[i - 1u] != b->d[i - 1u]) return a->d[i - 1u] < b->d[i - 1u];
    }
    return 1;
}

uint64_t trism_oracle(const char *name, const uint64_t *args, size_t nargs) {
    (void)oracle_use_helpers;
    if (strcmp(name, "debitWord") == 0 && nargs == 1u) {
        return u64_monus(args[0], 1u);
    }
    if (strcmp(name, "creditWord") == 0 && nargs == 1u) {
        return u64_min(255u, args[0] + 1u);
    }
    if (strcmp(name, "pairWord") == 0 && nargs == 2u) {
        return args[0] * args[1];
    }
    if (strcmp(name, "massWord") == 0 && nargs == 4u) {
        return args[0] + args[1] + args[2] + args[3];
    }
    if (strcmp(name, "gateWord") == 0 && nargs == 4u) {
        int64_t a = (int64_t)args[0], b = (int64_t)args[1];
        int64_t c = (int64_t)args[2], d = (int64_t)args[3];
        int64_t a1 = a - 1, b1 = b - 1, c1 = c + 1, d1 = d + 1;
        int allowed = (a1 >= 0 && b1 >= 0 && c1 <= 255 && d1 <= 255 && (a1 * b1 >= c1 * d1));
        if (allowed) {
            BigNat before_m, after_m;
            bn_measure4(&before_m, (uint32_t)a, (uint32_t)b, (uint32_t)c, (uint32_t)d);
            bn_measure4(&after_m, (uint32_t)a1, (uint32_t)b1, (uint32_t)c1, (uint32_t)d1);
            if (!bn_le(&after_m, &before_m)) exit(2);
            if (a1 + b1 + c1 + d1 != a + b + c + d || a - b != a1 - b1 || c - d != c1 - d1) exit(2);
        }
        return allowed ? 1u : 0u;
    }
    oracle_abort(name);
    return 0u;
}
