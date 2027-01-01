/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Finite checks for the split at squared norm two.
 * All transforms are unnormalized. Each input has l1 norm at most six.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { max_order = 16 };
typedef struct {
    uint32_t visited, feasible;
    int bad;
} Counts;

static int character(unsigned a, unsigned b)
{
    unsigned v = a & b;
    int sign = 1;
    while (v != 0u) {
        v &= v - 1u;
        sign = -sign;
    }
    return sign;
}

static unsigned size(uint32_t x)
{
    unsigned n = 0;
    while (x != 0) {
        ++n;
        x &= x - 1u;
    }
    return n;
}

/* Return 1 precisely for the diagonal data in the endpoint proof.
 * Cross-check the Walsh butterflies by summing the characters. */
static int diagonal(const int *w, unsigned d)
{
    int a[max_order] = {0};
    unsigned i, j, block, step;
    int sum = 0, sq = 0, norm = 0, accepted = 1;
    const int level = (int)d / 8;
    for (i = 0; i < d; ++i) {
        a[i] = w[i];
        sum += w[i];
        sq += w[i]*w[i];
    }
    if (sum != 3 * level) return -1;
    for (step = 1u; step < d; step *= 2u)
        for (block = 0; block < d; block += 2u*step)
            for (j = block; j < block + step; ++j) {
                int lo = a[j], hi = a[j + step];
                a[j] = lo + hi;
                a[j + step] = lo - hi;
            }
    for (i = 0; i < d; ++i) {
        int direct = 0;
        for (j = 0; j < d; ++j) direct += character(i,j) * w[j];
        if (direct != a[i]) return -1;
        if (i != 0u && a[i] * a[i] != level * level) accepted = 0;
        norm += a[i]*a[i];
    }
    if (norm != (int)d * sq) return -1;
    if (accepted && sq != (int)(d * (d+8u) / 64u)) return -1;
    if (accepted && (d != 16u || sq != sum)) return -1;
    return accepted;
}

static void generate(int *w, unsigned d, unsigned i, int left, Counts *record)
{
    int value;
    if (i + 1u == d) {
        int status;
        w[i] = left;
        status = diagonal(w, d);
        ++record->visited;
        if (status < 0) record->bad = 1;
        if (status > 0) ++record->feasible;
        return;
    }
    for (value = 0; value <= left; ++value) {
        w[i] = value;
        generate(w, d, i+1u, left-value, record);
    }
}

/* Each mask selects rows. After choosing their signs, a column can
 * participate exactly when the absolute signed sum equals k. */
static int rectangles(unsigned k, uint32_t expected, unsigned target, int report)
{
    uint32_t mask, trials = 0;
    unsigned maximum = 0;
    for (mask = 0; mask < UINT32_C(65536); ++mask) {
        uint32_t row[6] = {0};
        unsigned x, z, s, ix = 0;
        if (size(mask) != k) continue;
        for (x = 0; x < 16u; ++x) {
            uint32_t neg = 0;
            if ((mask & (UINT32_C(1) << x)) == 0) continue;
            for (z = 0; z < 16u; ++z)
                if (character(x,z) < 0) neg |= UINT32_C(1) << z;
            row[ix++] = neg;
        }
        if (ix != k) return 0;
        for (s = 0; s < (1u << k); ++s) {
            uint32_t every = UINT32_C(65535), some = 0;
            unsigned hits;
            for (x = 0; x < k; ++x) {
                uint32_t signs = row[x];
                if ((s & (1u << x)) != 0u) signs ^= UINT32_C(65535);
                every &= signs;
                some |= signs;
            }
            hits = size(every | (some ^ UINT32_C(65535)));
            if (k * hits > 16u) return 0;
            if (hits > maximum) maximum = hits;
            ++trials;
        }
    }
    if (report) printf("Rows=%u signed choices=%" PRIu32 " maximum columns=%u\n",
                       k, trials, maximum);
    return trials == expected && maximum == target;
}

static int histograms(unsigned d, uint32_t trials, uint32_t accepted, int report)
{
    int w[max_order] = {0};
    Counts c = {0, 0, 0};
    generate(w, d, 0, (int)(3u*d/8u), &c);
    if (report) printf("D=%u histograms=%" PRIu32 " feasible=%" PRIu32 "\n",
                       d, c.visited, c.feasible);
    return !c.bad && c.visited == trials && c.feasible == accepted;
}

/* Positive control with a non-dyadic coordinate count, followed by
 * a bounded stress test of the cleared short-vector identity. */
static int spectral(int report)
{
    unsigned i, j, k;
    uint32_t checks = 0;
    for (i = 1u; i <= 12u; ++i) {
        uint64_t r = UINT64_C(1) << i;
        uint64_t b = 2u*r*r;
        uint64_t e = 4u*r*(r+1u);
        uint64_t x = 8u*r*r*(r+1u);
        /* Cancel x*b before comparing. Both remaining products fit in 53 bits. */
        if ((x & (x-1u)) == 0 || x*r != b*e) return 0;
        for (j = 0; j <= 30u; ++j) {
            uint64_t length = UINT64_C(1) << j;
            if (length < b) continue;
            for (k = 0; k <= 30u; ++k) {
                uint64_t d = UINT64_C(1) << k;
                if (d*(b+r) == length*(d+e)) return 0;
                ++checks;
            }
        }
    }
    if (report) printf("Cleared identities excluded=%" PRIu32 " controls=12\n", checks);
    return checks == 6324u;
}

#ifdef CHECK_SCALAR
extern uint64_t l_Shell_step(uint64_t, uint64_t);

static uint64_t budget(uint64_t r)
{
    return r == 0 ? 16u : 16u / r;
}

static int scalar(int report)
{
    const uint64_t high[] = {UINT64_MAX, UINT64_MAX-1u, UINT64_MAX/2u,
                             UINT64_MAX/2u + 1u};
    uint64_t s = 16, tests = 0;
    unsigned i, j;
    for (i = 0; i < 261u; ++i) {
        uint64_t r = i < 257u ? i : high[i-257u];
        uint64_t best = budget(r);
        s = l_Shell_step(s, r);
        if (s != best) return 0;
        for (j = 0; j < 261u; ++j) {
            uint64_t p = j < 257u ? j : high[j-257u];
            uint64_t z = l_Shell_step(p, r);
            if (z != (best < p ? best : p)) return 0;
            ++tests;
        }
    }
    if (report) printf("Scalar checks=%" PRIu64 " cap at six=%" PRIu64 "\n",
                       tests, l_Shell_step(16u,6u));
    return tests == 68121u && s == 0 && l_Shell_step(16u,6u) == 2u;
}
#endif

int main(int argc, char **argv)
{
    int report = argc == 2 && strcmp(argv[1], "--report") == 0;
    if (argc != 1 && !report) return 2;
#ifdef CHECK_SCALAR
    if (!scalar(report)) return 1;
#endif
    if (!spectral(report)) return 1;
    if (!histograms(8u, 120u, 0u, report)) return 1;
    if (!histograms(16u, 54264u, 448u, report)) return 1;
    if (!rectangles(4u, 29120u, 4u, report)) return 1;
    if (!rectangles(6u, 512512u, 2u, report)) return 1;
    if (report) puts("PASS endpoint obstruction and positive control");
    return 0;
}
