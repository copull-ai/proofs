/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
/* Verify weighted local identities independently. A row failing an
 * identity becomes an obligation in a single reachability miter. */
#include "arithmetic.h"
#include <stdlib.h>

typedef struct {
    unsigned width, edge[6], arity, variable[3];
    int coefficient[6];
    Word factor;
} Equation;

static void add_literal(Audit *a, unsigned literal, Word w)
{
    if (literal & 1u) {
        increase(&a->weight[0],w);
        w = negate_word(w);
    }
    if (literal >= 2u) increase(&a->weight[literal/2u],w);
}

static void top(Audit *a, unsigned carry)
{
    unsigned j, vars[3] = {63,64,carry/2u};
    for (j = 0; j < 8; ++j) {
        unsigned left, right;
        row_start(a,vars,3,j);
        left = read_lit(a,a->output[126]) + 2u*read_lit(a,a->output[127]);
        right = read_lit(a,carry) + read_lit(a,128) + (read_lit(a,126) & read_lit(a,128));
        require(left == right, "high two bits");
    }
    for (j = 0; j < 126; ++j) add_literal(a,a->output[j],power_word(j));
    add_literal(a,carry,power_word(126));
}

static void append(Equation *q, unsigned edge, int coefficient)
{
    require(q->width < 6, "identity size");
    q->edge[q->width] = edge;
    q->coefficient[q->width++] = coefficient;
}

static Equation identity(FILE *in)
{
    Equation q = {0};
    unsigned kind = number(in);
    unsigned s = number(in);
    unsigned c = number(in);
    unsigned neg = number(in);
    unsigned shift = number(in), j;
    require(kind >= 1u && kind <= 4u && neg < 2u && shift <= 126u, "identity kind");
    q.factor = power_word(shift);
    if (neg) q.factor = negate_word(q.factor);
    q.arity = number(in);
    require(q.arity == 2 || q.arity == 3, "local arity");
    append(&q,s,kind == 2u ? 1 : -1);
    if (kind == 1) append(&q,c,-2);
    if (kind == 3) append(&q,c,-1);
    if (kind == 4) { append(&q,c,1); append(&q,1,-1); }
    for (j = 0; j < q.arity; ++j) {
        unsigned p = number(in);
        q.variable[j] = p/2u;
        if (kind != 3 || !j) append(&q,p,kind == 2u ? -1 : 1);
    }
    return q;
}

static void exception(Audit *a, const Equation *q, unsigned row)
{
    Forbidden r = {{0}};
    unsigned i;
    for (i = 0; i < q->arity; ++i) {
        unsigned v = q->variable[i]*2u + (1u ^ ((row >> i) & 1u)), j = i;
        while (j && r.p[j-1u] > v) { r.p[j] = r.p[j-1u]; --j; }
        r.p[j] = v;
    }
    require(a->count < MAX_BAD, "pattern capacity");
    a->bad[a->count++] = r;
}

static void verify_equation(Audit *a, Equation q)
{
    unsigned j, row;
    for (row = 0; row < (1u << q.arity); ++row) {
        int total = 0;
        row_start(a,q.variable,q.arity,row);
        for (j = 0; j < q.width; ++j)
            total += q.coefficient[j] * (int)read_lit(a,q.edge[j]);
        if (total) exception(a,&q,row);
        ++a->rows;
    }
    for (j = 0; j < q.width; ++j) {
        Word w = q.factor;
        if (q.coefficient[j] < 0) w = negate_word(w);
        if (q.coefficient[j] == -2) increase(&w,w);
        add_literal(a,q.edge[j],w);
    }
}

int main(int argc, char **argv)
{
    Network *net;
    FILE *f;
    unsigned i;
    Audit *a = calloc(1,sizeof(*a));
    require(a != NULL && argc == 4, "usage balance square.blif witness.txt unreachable.cnf");
    net = blif(argv[1]);
    f = fopen(argv[2],"rb");
    require(f != NULL, "witness file");
    bind_original(a,net,f);
    free(net);
    top(a,number(f));
    for (i = 0; i < CELL_COUNT; ++i) verify_equation(a,identity(f));
    require(fgetc(f) == EOF && !ferror(f) && !fclose(f) && a->rows == 20544, "witness length");
    check_polynomial(a);
    f = fopen(argv[3],"wb");
    require(f != NULL, "CNF output");
    contradict(a,f);
    require(!fclose(f), "CNF write");
    (void)puts("4008 proposed identities  20544 rows  2521 exceptional patterns require a checked refutation");
    free(a);
    return 0;
}
