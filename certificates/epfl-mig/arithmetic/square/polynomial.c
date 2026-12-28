/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
/* Coefficients in Z/(2^128), using only defined unsigned operations.
 * Both the 128 output bits and the square of a 64-bit input denote
 * numbers in [0,2^128). Congruence therefore suffices for equality. */
#include "arithmetic.h"

static int nonzero(Word a)
{
    return a.lo != 0 || a.hi != 0;
}

void increase(Word *z, Word x)
{
    uint64_t saved = z->lo;
    z->lo += x.lo;
    z->hi += x.hi + (uint64_t)(z->lo < saved);
}

Word negate_word(Word x)
{
    Word y = {~x.lo,~x.hi};
    increase(&y,(Word){1,0});
    return y;
}

Word power_word(unsigned bit)
{
    uint64_t mask = UINT64_C(1) << (bit & 63u);
    require(bit < 128, "weight exponent");
    if (bit < 64) return (Word){mask,0};
    return (Word){0,mask};
}

static Word scale(Word x, int w)
{
    Word r = {0,0};
    if (w < 0) { x = negate_word(x); w = -w; }
    while (w > 0) {
        if (w & 1) increase(&r,x);
        increase(&x,x);
        w >>= 1;
    }
    return r;
}

static void accumulate(Audit *a, uint64_t bits, Word v)
{
    uint64_t mixed = bits ^ (bits >> 29);
    unsigned i = (unsigned)((mixed * UINT64_C(11400714819323198485)) >> 47);
    if (!bits) { increase(&a->term[0].coefficient,v); return; }
    if (!i) i = 1u;
    while (a->term[i].bits && a->term[i].bits != bits) {
        ++i;
        if (i == MONOMIALS) i = 1;
    }
    if (!a->term[i].bits) {
        require(++a->occupied < MONOMIALS-1u, "polynomial size");
        a->term[i].bits = bits;
    }
    increase(&a->term[i].coefficient,v);
}

/* On Boolean arguments the multilinear coefficient for a monomial
 * is the finite difference over its subset lattice. */
static void expand(Audit *a, unsigned id)
{
    int y[64];
    uint64_t masks[64] = {0};
    unsigned pins[6], k = 0, j, r;
    for (j = 0; j < 64; ++j) if ((a->gate[id].support >> j) & 1u) {
        require(k < 6, "residual support");
        pins[k++] = j+1u;
    }
    a->residual_rows += 1u << k;
    for (r = 0; r < (1u << k); ++r) {
        row_start(a,pins,k,r);
        y[r] = (int)read_lit(a,id*2u);
    }
    for (j = 0; j < k; ++j) {
        for (r = 0; r < (1u << k); ++r) if (r & (1u << j)) {
            y[r] -= y[r ^ (1u << j)];
            masks[r] |= UINT64_C(1) << (pins[j]-1u);
        }
    }
    for (r = 0; r < (1u << k); ++r)
        if (y[r]) accumulate(a,masks[r],scale(a->weight[id],y[r]));
}

void check_polynomial(Audit *a)
{
    unsigned v, i, j;
    accumulate(a,0,a->weight[0]);
    for (v = 1; v < LIMIT; ++v) if (nonzero(a->weight[v])) expand(a,v);
    /* Two residual terms from the separate high-column truth table. */
    accumulate(a,UINT64_C(1) << 63,power_word(126));
    accumulate(a,UINT64_C(3) << 62,power_word(126));
    require(a->residual_rows == 77360, "residual row coverage");
    /* Subtract all ordered products. Repeated Boolean factors collapse. */
    for (i = 0; i < 64; ++i)
        for (j = 0; j < 64; ++j) {
            uint64_t bits = (UINT64_C(1) << i) | (UINT64_C(1) << j);
            accumulate(a,bits,negate_word(power_word(i+j)));
        }
    for (i = 0; i < MONOMIALS; ++i)
        require(!nonzero(a->term[i].coefficient), "residual coefficient");
    (void)puts("PASS  77360 residual rows  2080 square monomials  all differences zero modulo 2^128");
}
