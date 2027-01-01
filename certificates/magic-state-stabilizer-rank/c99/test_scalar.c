/* Natsuki Yamaguchi (Copull) | https://copull.ai
 * https://github.com/copull-ai/proofs
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * No patent license is granted.
 *
 * Independent check. The reference uses division, including exact
 * treatment of ties. The exported scalar itself has no division.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

uint64_t l_MagicRank_rowStatus(uint64_t d, uint64_t k, uint64_t b);

static uint64_t reference(uint64_t d, uint64_t k, uint64_t b)
{
    if ((d | k | b) > UINT64_C(65535)) return 2;
    if (!d) return 0;
    if (!k) return 1;
    return (d * d - 1) / (k * k) >= b;
}

static void test(uint64_t *totals, uint64_t d, uint64_t k, uint64_t b)
{
    uint64_t got = l_MagicRank_rowStatus(d, k, b);
    if (got != reference(d, k, b)) {
        fprintf(stderr, "Mismatch at %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", d, k, b);
        exit(EXIT_FAILURE);
    }
    ++totals[got];
}

int main(void)
{
    const uint64_t values[] = {
        0, 1, 2, 6, 8, 15, 16, 96, 212, 224, 256, 324, 441, 65534, 65535, 65536,
        65537, UINT32_MAX, UINT64_C(1) << 32, UINT64_C(1) << 63, UINT64_MAX
    };
    const size_t n = sizeof(values) / sizeof(values[0]);
    uint64_t count[3] = {0, 0, 0};
    for (size_t i = 0; i < n; ++i) for (size_t j = 0; j < n; ++j)
        for (size_t k = 0; k < n; ++k) test(count, values[i], values[j], values[k]);
    for (uint64_t d = 0; d < 128; ++d) for (uint64_t k = 0; k < 128; ++k)
        for (uint64_t b = 0; b < 128; ++b) test(count, d, k, b);
    for (uint64_t d = 0; d < 65536; ++d) {
        test(count, d, d, 1);
        test(count, d + 1, d, 1);
        test(count, d, d + 1, 1);
        test(count, d, 65535, 65535);
        test(count, 65535, d, 65535);
        test(count, 65535, 65535, d);
        uint64_t k = d / 17 + 1, b = d * d / (k * k);
        test(count, d, k, b);
        test(count, d, k, b + 1);
        if (b) test(count, d, k, b - 1);
    }
    printf("Scalar checks passed: %" PRIu64 " rows (%" PRIu64 " non-strict, "
           "%" PRIu64 " strict, %" PRIu64 " outside range)\n",
           count[0] + count[1] + count[2], count[0], count[1], count[2]);
    return EXIT_SUCCESS;
}
