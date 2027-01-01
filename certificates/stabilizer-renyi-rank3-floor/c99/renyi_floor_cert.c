/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Fourth Pauli moments on spans of three stabilizer states.
 * The proof uses four rational inequalities. A separate exact test checks
 * the measurement conventions on Gaussian integer superpositions.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { max_dim = 2048 };
typedef struct { int32_t re, im; } Gaussian;
typedef struct { Gaussian pauli, bell; } Pair;

static uint64_t fourth(uint64_t a)
{
    uint64_t square = a * a;
    return square * square;
}

/* If z is a denominator, the bound is at least 1/z. The largest product
 * here, for z <= 256, is below 2^33. This is a sufficient test. */
static int inequalities(uint64_t z)
{
    if (z == 0 || z > 256) return 0;
    return 32u * 5u * 5u >= 28u * 28u &&
           2u * z >= 257u &&
           z * fourth(9) * 16u * 16u >= 3u * fourth(14) * 51u * 51u &&
           2u * z >= 17u * fourth(2) &&
           z * fourth(9) >= fourth(28);
}

static unsigned weight(unsigned x)
{
    unsigned w = 0;
    while (x != 0u) {
        x &= x - 1u;
        ++w;
    }
    return w;
}

static uint64_t square_norm(Gaussian x)
{
    int64_t a = x.re, b = x.im;
    return (uint64_t)(a * a + b * b);
}

/* No normalization needed. Four families in order:
 *   i^wt(x) alone,
 *   |0>, uniform, i^wt(x),
 *   |0>, uniform on the low four bits, i^wt(x),
 *   as above with the last term restricted to high bit one.
 * The last family has incompatible signs on a common Pauli label. */
static Gaussian entry(unsigned j, unsigned dim, unsigned family)
{
    const Gaussian powers[4] = { {1,0}, {0,1}, {-1,0}, {0,-1} };
    Gaussian x = powers[weight(j) % 4u];
    if (family == 0u) return x;
    if (family == 3u && j < dim / 2u) x = (Gaussian){0,0};
    if (family == 1u) x.re += 1;
    else if (j < 16u) { x.re -= 4; x.im += 3; }
    if (j == 0u) { x.re += 13; x.im -= 8; }
    return x;
}

/* Integer Walsh transform, with a fixed packed X mask and all Z masks.
 * Each intermediate component is a signed sum over a subset of j.
 * Its modulus is bounded by the squared state norm via Cauchy-Schwarz. */
static void butterfly(Gaussian *x, Gaussian *y)
{
    Gaussian a = *x, b = *y;
    *x = (Gaussian){a.re + b.re, a.im + b.im};
    *y = (Gaussian){a.re - b.re, a.im - b.im};
}

static void row(const Gaussian *v, Pair *w, unsigned dim, unsigned a)
{
    unsigned j, step, block;
    for (j = 0; j < dim; ++j) {
        Gaussian x = v[j], y = v[j ^ a];
        int32_t rr = x.re * y.re, ii = x.im * y.im;
        int32_t ri = x.re * y.im, ir = x.im * y.re;
        w[j].pauli = (Gaussian){rr + ii, ri - ir};
        w[j].bell = (Gaussian){rr - ii, ri + ir};
    }
    for (step = 1u; step < dim; step *= 2u) {
        for (block = 0; block < dim; block += 2u * step) {
            for (j = block; j < block + step; ++j) {
                butterfly(&w[j].pauli, &w[j + step].pauli);
                butterfly(&w[j].bell, &w[j + step].bell);
            }
        }
    }
}

/* Verify both Parseval identities and the equality of the fourth sums.
 * Each fourth sum is <= dim * norm^4 < 2^63, since norm < 2^13. */
static int sample(unsigned n, unsigned family, int report)
{
    Gaussian v[max_dim];
    Pair w[max_dim];
    uint64_t norm = 0, p2 = 0, p4 = 0, b2 = 0, b4 = 0, denominator;
    unsigned dim = 1u << n;
    unsigned a, b;
    for (a = 0; a < dim; ++a) {
        v[a] = entry(a, dim, family);
        norm += square_norm(v[a]);
    }
    if (norm == 0 || norm >= 8192u) return 0;
    for (a = 0; a < dim; ++a) {
        row(v, w, dim, a);
        for (b = 0; b < dim; ++b) {
            uint64_t x = square_norm(w[b].pauli), y = square_norm(w[b].bell);
            if (weight(a & b) % 2u != 0u) {
                if (y != 0 || w[b].pauli.re != 0) return 0;
            } else if (w[b].pauli.im != 0) return 0;
            if (x > norm * norm || y > norm * norm) return 0;
            p2 += x;
            b2 += y;
            if (p2 > dim * norm * norm || b2 > dim * norm * norm) return 0;
            p4 += x * x;
            b4 += y * y;
        }
    }
    if (p2 != dim * norm * norm || b2 != p2 || p4 != b4) return 0;
    denominator = dim * fourth(norm);
    if (p4 < (denominator + 179u) / 180u) return 0;
    if (family == 0u && p4 != denominator) return 0;
    if (report)
        printf("n=%u family=%u norm2=%" PRIu64 " moment=%" PRIu64 "/%" PRIu64 "\n",
               n, family, norm, p4, denominator);
    return 1;
}

/* Each pair has squared overlap 0 or 2^(-d), 0 <= d <= n.
 * These triples overestimate realizability. Only their maximum matters.
 * The sign-compatible bound for the third line includes zero as well. */
static int residual(unsigned n, int report)
{
    unsigned i, j, k, row_count[3] = {0,0,0};
    uint32_t largest, full = UINT32_C(1) << n;
    for (i = 0; i <= n + 1u; ++i)
        for (j = 0; j <= n + 1u; ++j)
            for (k = 0; k <= n + 1u; ++k) {
                unsigned d = i < j ? i : j;
                d = d < k ? d : k;
                largest = d > n ? 0u : (full >> d);
                if (n <= 8u) {
                    if (full + 1u > 360u) return 0;
                    ++row_count[0];
                } else if (32u * largest <= full) {
                    if (16u * (3u * full + 6u * largest) > 51u * full) return 0;
                    ++row_count[1];
                } else {
                    unsigned pair_dim = 1u << d;
                    if (pair_dim > 16u || 32u * pair_dim > full) return 0;
                    ++row_count[2];
                }
            }
    if (report)
        printf("n=%u full=%u frame=%u pair=%u\n", n,
               row_count[0], row_count[1], row_count[2]);
    return row_count[0] + row_count[1] + row_count[2] == (n+2u)*(n+2u)*(n+2u);
}

/* Compare the linked scalar object with a separate integer division
 * oracle. No tolerance, floating point, or list runtime is involved. */
#ifdef CHECK_SCALAR
extern uint64_t l_Three_step(uint64_t, uint64_t, uint64_t, uint64_t);

static uint64_t oracle(uint64_t n, uint64_t d, uint64_t flag)
{
    uint64_t a, b;
    if (n <= 8u) {
        a = 257u;
        b = 2u;
    } else if (d >= 5u) {
        a = 693889u;
        b = 3888u;
    } else if (flag == 0) {
        a = 614656u;
        b = 6561u;
    } else {
        a = 272u;
        b = 2u;
    }
    return (a + b - 1u) / b;
}

static int scalar(int report)
{
    const uint64_t values[] = {0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 63,
                               64, UINT64_MAX / 2u, UINT64_MAX - 1u, UINT64_MAX};
    const size_t count = sizeof values / sizeof values[0];
    size_t i, j, k;
    uint64_t trials = 0, stream = 0, expected = 0, ix;
    for (i = 0; i < count; ++i)
        for (j = 0; j < count; ++j)
            for (k = 0; k < count; ++k) {
                uint64_t n = values[i], d = values[j], flag = values[k];
                uint64_t h = oracle(n, d, flag);
                if (h > expected) expected = h;
                stream = l_Three_step(stream, n, d, flag);
                if (stream != expected) return 0;
                for (ix = 0; ix <= 259u; ++ix) {
                    uint64_t s = ix <= 256u ? ix : UINT64_MAX - (259u - ix);
                    uint64_t got = l_Three_step(s, n, d, flag);
                    if (got != (s > h ? s : h)) return 0;
                    ++trials;
                }
            }
    if (report) printf("Scalar checks=%" PRIu64 " final=%" PRIu64 "\n", trials, stream);
    return stream == 179u;
}
#endif

int main(int argc, char **argv)
{
    unsigned n, family;
    int report = argc == 2 && strcmp(argv[1], "--report") == 0;
    if (argc != 1 && !report) return 2;
    if (!inequalities(180) || !inequalities(179) || inequalities(178)) return 1;
#ifdef CHECK_SCALAR
    if (!scalar(report)) return 1;
#endif
    for (n = 8; n <= 11; ++n) {
        if (!residual(n, report)) return 1;
        for (family = 0; family < 4; ++family)
            if (!sample(n, family, report)) return 1;
    }
    if (report) puts("PASS 4 rational bounds, 16 exact Pauli and Bell sums");
    return 0;
}
