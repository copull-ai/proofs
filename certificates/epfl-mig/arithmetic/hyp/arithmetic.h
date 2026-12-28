/* SPDX-License-Identifier: MIT */
#ifndef BOUND_ARITHMETIC_H
#define BOUND_ARITHMETIC_H
#include "net.h"
enum { LIMIT=214592, GATES=214335, PAIRS=524288, PO=128, CAP=74000 };
typedef struct { unsigned a,b; } Gate;
typedef struct {
    Gate gate[LIMIT];
    unsigned index[PAIRS], output[PO], literal[NODES], bound[LIMIT];
} Audit;
typedef struct { uint64_t limb[4]; } Word;
typedef struct { uint64_t lo,hi; } Mask;
typedef struct {
    unsigned ni,no,limit;
    Gate gate[CAP];
    unsigned output[256],stamp[CAP],cache[CAP],epoch;
    Word weight[CAP];
    Mask support[CAP];
} Piece;
unsigned number(FILE *f);
void bind_original(Audit *a,const Network *n,FILE *in);
void row_start(Piece *a,const unsigned *variables,unsigned arity,unsigned row);
unsigned read_lit(Piece *a,unsigned lit);
void balance(Piece *a,unsigned cells,unsigned exc,FILE *witness,const char *cnf_name);
#endif
