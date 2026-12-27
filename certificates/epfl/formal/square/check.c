/* SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull, https://copull.ai, https://github.com/copull-ai/proofs
 * Host test. Emit the complete two-byte API response in row-major order.
 */
#include <stdio.h>
#include "square.c"

static int check_one(unsigned i, unsigned j)
{
    uint8_t u = (uint8_t)(i & 1u);
    uint8_t v = (uint8_t)((i >> 1) & 1u);
    uint8_t w = (uint8_t)((i >> 2) & 1u);
    uint8_t a = (uint8_t)(j & 1u);
    uint8_t b = (uint8_t)((j >> 1) & 1u);
    uint8_t c = (uint8_t)((j >> 2) & 1u);
    uint8_t d = (uint8_t)((j >> 3) & 1u);
    uint8_t e = (uint8_t)((j >> 4) & 1u);
    uint8_t h = (uint8_t)((j >> 5) & 1u);
    uint8_t k = (uint8_t)((j >> 6) & 1u);
    uint8_t expected = l_SquarePatch_old(u,v,w,a,b,c,d,e,h,k);
    uint8_t after = l_SquarePatch_new(u,v,w,a,b,c,d,e,h,k);
    uint8_t result = square_patch((uint8_t)i,(uint8_t)j);
    uint64_t hi = UINT64_C(1) << 63;
    uint64_t wide = l_SquarePatch_query(u*hi, v*hi, w*hi, a*UINT64_MAX, b*hi,
                                         c*hi, d*hi, e*hi, h*hi, k*UINT64_MAX);
    if (expected != after || result != after || wide != result || result > 1u)
        return 0;
    return putchar((int)result) != EOF;
}

int main(void)
{
    unsigned i, j;
    for (i=0; i<256u; ++i)
        for (j=0; j<256u; ++j)
            if (!check_one(i,j)) return 1;
    return fflush(stdout) == 0 ? 0 : 1;
}
