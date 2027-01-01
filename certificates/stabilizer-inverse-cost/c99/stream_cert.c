/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 *
 * State counts for the binary price test on unrestricted strings.
 * Long blocks with at most one interior output are counted by the
 * argument in the accompanying note. Here we also verify the finite
 * arithmetic needed for that argument.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { top = 2321, initial = 945, letters = 8, levels = 12 };
static const uint32_t charge[letters] = {0,256,945,1120,1201,1376,2065,2321};

static uint32_t step(uint32_t x, uint32_t k)
{
    if (2u*x <= k) return 0;
    return 2u*x-k < top ? 2u*x-k : top;
}

/* Reversing the predicate x < h through a digit replaces the threshold
 * h by the ceiling of (h+k)/2. Both endpoints stay distinguishable.
 */
static uint32_t closure(int reverse)
{
    uint32_t q[top+1], seen[top+1] = {0}, head = 0, tail = 1;
    q[0] = initial;
    seen[initial] = 1;
    while (head < tail) {
        uint32_t x = q[head++], j;
        for (j = 0; j < letters; ++j) {
            uint32_t k = charge[j];
            uint32_t y = reverse != 0 ? (x+k+1u)/2u : step(x,k);
            if (y > top || (reverse != 0 && y == 0u)) return 0;
            if (seen[y] == 0u) {
                q[tail++] = y;
                seen[y] = 1;
            }
        }
    }
    return tail;
}

/* For each residue r, choose a in [0,255] and an integer b of
 * absolute value at most 945 with 945a + 256b = r. The common
 * quotient in the length-22 construction leaves room on both sides.
 */
static int coverage(void)
{
    const uint64_t scale = UINT64_C(1) << 22;
    uint32_t r;
    if ((scale-top+1u)/top <= 945u || scale/top <= 946u) return 0;
    for (r = 0; r < top; ++r) {
        int a;
        for (a = 0; a <= 255; ++a) {
            int b = (int)r-945*a;
            if (b % 256 == 0 && b/256 >= -945 && b/256 <= 945) break;
        }
        if (a == 256) return 0;
    }
    return 1;
}

/* A block acts by clipping h*x-q. When at least two input states
 * give interior values, those values recover h and q uniquely.
 * The first two positive outputs before clipping are h-r and 2h-r
 * where r is q modulo h.
 */
static uint32_t varied(const unsigned char *a, uint32_t h)
{
    uint32_t q, n = 0;
    for (q = 0; q <= (h-1u)*top; ++q)
        if (a[q] != 0u && 2u*h-q%h < top) ++n;
    return n;
}

static int enumerate(uint32_t *counts)
{
    const size_t width = (2048u-1u)*top + 1u;
    unsigned char *mem = calloc(2u*width,1u);
    unsigned char *a, *b;
    uint32_t d, h = 1;
    if (mem == NULL) return 0;
    a = mem;
    b = mem+width;
    a[0] = 1;
    for (d = 0; d < levels; ++d) {
        uint32_t q;
        unsigned char *swap;
        counts[d] = varied(a,h);
        if (d+1u == levels) break;
        memset(b,0,(size_t)(2u*h-1u)*top+1u);
        for (q = 0; q <= (h-1u)*top; ++q) {
            uint32_t j;
            if (a[q] == 0u) continue;
            for (j = 0; j < letters; ++j) b[2u*q+charge[j]] = 1;
        }
        swap = a;
        a = b;
        b = swap;
        h *= 2u;
    }
    free(mem);
    return h == 2048u;
}

int main(int argc, char **argv)
{
    uint32_t counts[levels] = {0}, j;
    uint32_t forward, backward, blocks = top+(top-1u)*(top-1u);
    if (argc > 2 || (argc == 2 && strcmp(argv[1],"--report") != 0)) return 2;
    forward = closure(0);
    backward = closure(1);
    if (forward != top+1u || backward != top) return 1;
    if (!coverage() || !enumerate(counts)) return 1;
    for (j = 0; j < levels; ++j) blocks += counts[j];
    if (blocks != 10457134u) return 1;
    if (argc == 2) {
        printf("forward %" PRIu32 ", reverse %" PRIu32 ", blocks %" PRIu32 "\n",
               forward,backward,blocks);
        printf("multiple interior outputs by length");
        for (j = 0; j < levels; ++j) printf(" %" PRIu32,counts[j]);
        putchar('\n');
    }
    return 0;
}
