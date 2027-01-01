/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Independent word specification using quotient, remainder and bit fields.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t U;
#define B UINT64_C(65536)
extern U l_Qae_stamp(U, U, U, U, U, U, U, U, U, U);

typedef struct { U a[10]; } Row;
typedef struct { U total, valid; } Count;

static U price(U m) { return 4u * m * (m + 1u) + 1u; }

static U oracle(const Row *r) {
    const U *a = r->a;
    U width, surplus, right, W;
    if (a[0] == 0 || a[0] > 1000 || a[6] > a[0] || a[7] > a[0]) return 0;
    if ((a[1] | a[2] | a[3] | a[4] | a[8] | a[9]) >= B) return 0;
    if (a[5] >= 1000u * B * B || a[8] == 0) return 0;
    width = a[0] * B;
    W = a[2] | (a[3] << 16);
    surplus = price(a[0]) * a[1];
    if (W > surplus / a[0]) return 0;
    surplus -= W * a[0];
    if (a[5] != surplus || a[4] != surplus / width) return 0;
    right = (a[6] * 2u + 1u) * a[8] - 1u;
    if (right % (a[7] * 2u + 1u) != 0 || a[9] != right / (a[7] * 2u + 1u)) return 0;
    return a[1] | (a[2] << 16) | (a[4] << 32) | (a[8] << 48);
}

static U probe(Count *c, Row r) {
    U *a = r.a;
    U actual = l_Qae_stamp(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
    U expected = oracle(&r);
    ++c->total;
    if (expected != actual) {
        size_t k;
        (void)fprintf(stderr, "mismatch expected=%" PRIu64 " got=%" PRIu64 " input",
                      expected, actual);
        for (k = 0; k < 10; ++k) (void)fprintf(stderr, " %" PRIu64, a[k]);
        (void)fputc('\n', stderr);
        exit(EXIT_FAILURE);
    }
    if (actual != 0) ++c->valid;
    return actual;
}

static Row build(U m, U q, U w, U i, U j, U u, U v) {
    U allowance = q * price(m);
    U gap = m * w <= allowance ? allowance - m * w : 0;
    Row r = {{m, q, w % B, w / B, gap / (m * B), gap, i, j, u, v}};
    return r;
}

static void small_box(Count *c) {
    U m, q, w, i, j, u, v;
    for (m = 1; m <= 3; ++m)
        for (q = 0; q <= 9; ++q)
            for (w = 0; w <= q * price(m) / m + 1u; ++w)
                for (i = 0; i <= m; ++i)
                    for (j = 0; j <= m; ++j)
                        for (u = 0; u <= 2u * m + 1u; ++u)
                            for (v = 0; v <= 2u * m + 1u; ++v)
                                (void)probe(c, build(m, q, w, i, j, u, v));
}

/* The sequence is deterministic. Its sole role is to spread test points. */
static U draw(U *x) {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    return *x;
}

static void all_bills(Count *c) {
    U seed = UINT64_C(314159265358979);
    U q;
    for (q = 0; q < B; ++q) {
        U m = draw(&seed) % 1000u + 1u;
        U i = draw(&seed) % m + 1u;
        U high = price(m) * q / m;
        U w = draw(&seed) % (high + 1u);
        U u = draw(&seed) % (B - 1u) + 1u;
        Row s = build(m, q, w, i, i - 1u, i, i + 1u);
        Row t = build(m, q, high, 0, 0, u, u - 1u);
        Row noise = {{0}};
        size_t k;
        if (probe(c, s) == 0 || probe(c, t) == 0) exit(EXIT_FAILURE);
        for (k = 0; k < 10; ++k) {
            Row z = s;
            z.a[k] ^= UINT64_C(1) << (draw(&seed) & UINT64_C(63));
            (void)probe(c, z);
            z.a[k] = UINT64_MAX;
            (void)probe(c, z);
            z.a[k] = 0;
            (void)probe(c, z);
            noise.a[k] = draw(&seed);
        }
        (void)probe(c, noise);
    }
}

static void edges(Count *c) {
    static const U values[] = {
        0, 1, 2, 999, 1000, 1001, 65534, 65535, 65536,
        UINT64_C(4294967295999), UINT64_C(4294967296000),
        UINT64_C(1) << 63, UINT64_MAX - 1u, UINT64_MAX
    };
    U m;
    for (m = 1; m <= 1000; ++m) {
        U q = B - 1u;
        U maximum = price(m) * q / m;
        U width = m * B;
        U paid = price(m) * q;
        U aligned = (paid / width) * width;
        U cut = (paid - aligned) / m;
        Row r = build(m, q, cut, 0, 0, q, q - 1u);
        size_t j, k;
        (void)probe(c, r);
        (void)probe(c, build(m, q, cut + 1u, 0, 0, q, q - 1u));
        (void)probe(c, build(m, q, maximum, 0, 0, q, q - 1u));
        (void)probe(c, build(m, q, maximum + 1u, 0, 0, q, q - 1u));
        for (j = 0; j < 10; ++j) {
            for (k = 0; k < sizeof values / sizeof values[0]; ++k) {
                Row z = r;
                z.a[j] = values[k];
                (void)probe(c, z);
            }
        }
    }
}

int main(void) {
    Count c = {0, 0};
    small_box(&c);
    edges(&c);
    all_bills(&c);
    (void)printf("PASS %" PRIu64 " scalar tests, %" PRIu64 " valid, %" PRIu64 " rejected\n",
                 c.total, c.valid, c.total - c.valid);
    return EXIT_SUCCESS;
}
