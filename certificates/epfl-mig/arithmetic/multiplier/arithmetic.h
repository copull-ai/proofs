/* SPDX-License-Identifier: MIT */
#ifndef BOUND_ARITHMETIC_H
#define BOUND_ARITHMETIC_H
#include "net.h"
enum { LIMIT=27191, GATES=27062, PAIRS=65536, PO=128 };
typedef struct { uint64_t lo,hi; } Word;
typedef struct { unsigned a,b; uint64_t support; } Gate;
typedef struct {
    Gate gate[LIMIT];
    unsigned index[PAIRS], output[PO], literal[NODES], bound[LIMIT];
    unsigned stamp[LIMIT],epoch,cache[LIMIT];
    Word weight[LIMIT];
} Audit;
unsigned number(FILE *f);
void bind_original(Audit *a,const Network *n,FILE *in);
void row_start(Audit *a,const unsigned *variables,unsigned arity,unsigned row);
unsigned read_lit(Audit *a,unsigned lit);
void cofactor(const Audit *a);
static inline int nonzero(Word x) { return x.hi || x.lo; }
static inline Word plus(Word x,Word y) {
    Word z={x.lo+y.lo,x.hi+y.hi};
    z.hi+=(uint64_t)(z.lo<x.lo);return z;
}
static inline Word negate(Word x) {
    Word r={0u-x.lo,0u-x.hi-(uint64_t)(x.lo!=0)};
    return r;
}
static inline Word power(unsigned i) {
    Word z={0,0};
    require(i<128,"power");
    if (i<64) z.lo=UINT64_C(1)<<i; else z.hi=UINT64_C(1)<<(i-64u);
    return z;
}
#endif
