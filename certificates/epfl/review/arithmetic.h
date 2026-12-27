/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef SQUARE_ORIGINAL_H
#define SQUARE_ORIGINAL_H
#include "net.h"

enum { LIMIT = 18549, GATES = 18484, PAIRS = 65536, CELL_COUNT = 4008,
       MAX_BAD = 32768, MONOMIALS = 131072, PO = 128 };

typedef struct { uint64_t lo, hi; } Word;
typedef struct { unsigned a,b; uint64_t support; } Gate;
typedef struct { unsigned p[3]; } Forbidden;
typedef struct { uint64_t bits; Word coefficient; } Term;
typedef struct {
    Gate gate[LIMIT];
    unsigned index[PAIRS], output[PO], literal[NODES], bound[LIMIT];
    unsigned stamp[LIMIT], epoch, cache[LIMIT];
    Word weight[LIMIT];
    Forbidden bad[MAX_BAD];
    Term term[MONOMIALS];
    unsigned rows, count, residual_rows, occupied;
} Audit;

unsigned number(FILE *f);
void bind_original(Audit *a, const Network *n, FILE *in);
void row_start(Audit *a, const unsigned *variables, unsigned arity, unsigned row);
unsigned read_lit(Audit *a, unsigned lit);
void contradict(Audit *a, FILE *file);
Word negate_word(Word x);
Word power_word(unsigned bit);
void increase(Word *z, Word x);
void check_polynomial(Audit *a);

#endif
