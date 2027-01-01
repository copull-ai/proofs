/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Exact arithmetic for four stabilizer lines. Distances below refer
 * to nonzero overlaps. The last class includes zero overlaps.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { levels = 5, edges = 6 };
static const uint32_t diagonal[levels] = {161,193,209,217,221};
static const uint32_t arm[levels] = {34,46,62,87,101};

typedef struct {
    uint32_t graphs, extremal, phases, minors, pairs;
    uint32_t least_det, least_margin;
    uint64_t scalar_checks;
} Counts;

static uint64_t fourth(uint32_t x)
{
    uint64_t q = (uint64_t)x * x;
    return q * q;
}

/* D is a dimension. Test 2 p^4 <= (D+1) / 1024 by contradiction
 * with p >= percent / 100. Here 2048 * 51^4 < 2^34.
 */
static int projections(void)
{
    const uint32_t dims[] = {1,8,16,128};
    const uint32_t percent[] = {18,26,31,51};
    unsigned i;
    for (i = 0; i < 4u; ++i) {
        if (2048u * fourth(percent[i]) <= (1u+dims[i]) * fourth(100u))
            return 0;
    }
    return 2048u > 1025u && 4u * (51u+18u) < 300u
        && 8u * 36u * 36u >= 10000u && 2u * 31u < 100u-36u
        && 32u * 18u * 18u >= 10000u && 26u+2u*18u < 100u-2u*18u;
}

/* Edges are 01, 02, 03, 12, 13, 23. Iterate all bipartitions,
 * using a binary color per vertex with the first fixed to zero.
 */
static int split_possible(unsigned mask)
{
    const unsigned pair[edges] = {3,5,9,6,10,12};
    unsigned color, k;
    for (color = 0; color < 16u; color += 2u) {
        for (k = 0; k < edges; ++k) {
            unsigned both = pair[k] & color;
            if ((mask & (1u << k)) != 0u && (both == 0u || both == pair[k]))
                break;
        }
        if (k == edges)
            return 1;
    }
    return 0;
}

static int graphs(Counts *count)
{
    const unsigned triangle[] = {11,21,38,56};
    unsigned mask;
    for (mask = 0; mask < 64u; ++mask) {
        unsigned j, bits = 0;
        for (j = 0; j < 4u; ++j) {
            if ((triangle[j] & mask) == triangle[j])
                break;
        }
        if (j < 4u)
            continue;
        ++count->graphs;
        for (j = 0; j < edges; ++j)
            bits += (mask >> j) & 1u;
        if (!split_possible(mask) || bits > 4u)
            return 0;
        if (bits == 4u)
            ++count->extremal;
    }
    return count->graphs == 41u && count->extremal == 3u;
}

/* The four leading constants are 34, 32 sqrt(2), 62, 61 sqrt(2).
 * The general triangle estimate handles any unit phases. Separately
 * enumerate all strings of Gaussian units of length up to 2^k-1.
 */
static int phases(Counts *count)
{
    unsigned k;
    for (k = 0; k < 4u; ++k) {
        uint32_t m = 1u << k, b = arm[k];
        uint32_t rad = 2u*(17u+15u*(m-1u));
        unsigned len;
        if (rad*rad > m*b*b || rad*rad <= m*(b-1u)*(b-1u))
            return 0;
        for (len = 0; len < m; ++len) {
            unsigned w;
            for (w = 0; w < (1u << (2u*len)); ++w) {
                unsigned i, q = w;
                int32_t x = -17, y = 0;
                for (i = 0; i < len; ++i) {
                    switch (q & 3u) {
                    case 0u: x += 15; break;
                    case 1u: y += 15; break;
                    case 2u: x -= 15; break;
                    default: y -= 15; break;
                    }
                    q >>= 2;
                }
                ++count->phases;
                if (4u * (uint32_t)(x*x+y*y) > m*b*b)
                    return 0;
            }
        }
    }
    return 32u*17u*17u > 96u*96u && 480u*17u == 85u*96u
        && arm[4] == 85u+16u && 89u == 85u+4u;
}

/* Rounding 85 + 64 / sqrt(2^k) up with integer squares for k >= 4
 * supplies an independent determinant test against tighter bounds.
 * The row proof itself uses only 101 and 89 in this range.
 */
static uint32_t mutual(unsigned k)
{
    uint32_t advance = 0;
    if (k < 4u)
        return arm[k];
    while (advance*advance*(1u << k) < 4096u)
        ++advance;
    return 85u+advance;
}

static int positive_minor(Counts *count, unsigned i, unsigned j)
{
    uint32_t a = diagonal[0], b = diagonal[i], c = diagonal[j];
    uint32_t u = arm[i], v = arm[j], w = mutual(i+j);
    uint32_t product = a*b*c;
    uint32_t charge = a*w*w+b*v*v+c*u*u+2u*u*v*w;
    if (a*b <= u*u || product <= charge)
        return 0;
    if (count->least_det > product-charge)
        count->least_det = product-charge;
    ++count->minors;
    return 1;
}

static int compare_rows(Counts *count, unsigned i, unsigned j)
{
    uint32_t far = i == 4u && j == 4u;
    uint32_t center = far != 0u ? 9u : 20u;
    uint32_t side = far != 0u ? 7u : 17u;
    uint32_t h = far != 0u ? 89u : 101u;
    uint32_t left = 161u * center, right = (arm[i]+arm[j])*side;
    uint32_t a = diagonal[i]*side, b = arm[i]*center + h*side;
    if (left <= right || a <= b || mutual(i+j) > h)
        return 0;
    if (count->least_margin > left-right)
        count->least_margin = left-right;
    if (count->least_margin > a-b)
        count->least_margin = a-b;
    ++count->pairs;
    return 1;
}

static int schur(Counts *count)
{
    unsigned i, j;
    for (i = 0; i < levels; ++i) {
        if (diagonal[i]+(64u >> i) != 225u)
            return 0;
        for (j = 0; j < levels; ++j) {
            if (!compare_rows(count,i,j))
                return 0;
            if (i <= j && !positive_minor(count,i,j))
                return 0;
        }
    }
    return count->minors == 15u && count->pairs == 25u
        && count->least_det == 263500u && count->least_margin == 15u;
}

/* Normalize the two frame estimates without dividing. For value
 * five the squared weight sum is at most 69/16 and the Gram floor
 * is 25/48. For the other case these constants are 9/2 and 17/32.
 */
static int frame(void)
{
    uint32_t first = 4u*32u+2u*(4u+1u);
    uint32_t two = 4u*32u+2u*(2u*2u+4u);
    uint32_t three = 4u*256u+2u*(3u*16u+3u);
    return first == 2u*69u && two == 16u*9u && three < 128u*9u
        && 96u-3u*12u-2u*(17u-12u) == 2u*25u
        && 32u-15u == 17u && 15u*15u == 225u
        && UINT32_C(16)*16u*25u*25u > UINT32_C(69)*48u*48u
        && 16u*2u*17u*17u > 9u*32u*32u;
}

#ifdef CHECK_SCALAR
extern uint64_t l_Spokes_step(uint64_t, uint64_t, uint64_t);

/* Use integer division on the raw inequality, independently of
 * the compiler's table. No expression here multiplies a word input.
 */
static uint64_t reference(uint64_t prior, uint64_t x, uint64_t y)
{
    unsigned i = x < 4u ? (unsigned)x : 4u;
    int far = i == 4u && y >= 4u;
    uint32_t c = far ? 9u : 20u;
    uint32_t s = far ? 7u : 17u;
    uint32_t cap = (diagonal[i]*s - arm[i]*c - 1u) / s;
    return prior < cap ? prior : cap;
}

static int scalar(Counts *count)
{
    const uint64_t values[] = {0,1,2,3,4,5,6,7,8,15,16,89,101,255,
        UINT32_MAX,UINT64_C(1)<<32,UINT64_C(1)<<63,UINT64_MAX-1u,UINT64_MAX};
    const size_t size = sizeof(values)/sizeof(values[0]);
    size_t i, j;
    unsigned s;
    for (i = 0; i < size; ++i) {
        for (j = 0; j < size; ++j) {
            uint64_t u = values[i], v = values[j];
            for (s = 0; s < 514u; ++s) {
                uint64_t prior = s < 257u ? s : UINT64_MAX - (s-257u);
                uint64_t held = l_Spokes_step(prior,u,v);
                uint64_t full = l_Spokes_step(held,v,u);
                if (held != reference(prior,u,v) || full != reference(held,v,u))
                    return 0;
                count->scalar_checks += 2u;
            }
        }
    }
    return count->scalar_checks == 371108u;
}
#endif

int main(int argc, char **argv)
{
    Counts count = {0,0,0,0,0,UINT32_MAX,UINT32_MAX,0};
    if (argc > 2 || (argc == 2 && strcmp(argv[1],"--report") != 0))
        return 2;
    if (!projections() || !graphs(&count) || !phases(&count)
        || !schur(&count) || !frame())
        return 1;
#ifdef CHECK_SCALAR
    if (!scalar(&count))
        return 1;
#endif
    if (argc == 2) {
        printf("triangle-free graphs %" PRIu32 " of 64, four edges %" PRIu32 "\n",
               count.graphs,count.extremal);
        printf("Gaussian phase strings %" PRIu32 "\n",count.phases);
        printf("ordered level pairs %" PRIu32 ", minimum row margin %" PRIu32 "\n",
               count.pairs,count.least_margin);
        printf("comparison matrices %" PRIu32 ", minimum determinant %" PRIu32 "\n",
               count.minors,count.least_det);
        puts("PASS projections, support, dominance and fourth moment");
#ifdef CHECK_SCALAR
        printf("PASS scalar comparisons %" PRIu64 "\n",count.scalar_checks);
#endif
    }
    return 0;
}
