/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
/* AIG variable numbers and signed edges in the witness are suggestions.
 * Every AND and every output is required to match the supplied BLIF. */
#include "arithmetic.h"
#include <stdlib.h>
#include <string.h>

unsigned number(FILE *f)
{
    unsigned v = 0;
    int c;
    do { c = fgetc(f); } while (c == ' ' || c == '\n');
    require(c >= '0' && c <= '9', "missing witness integer");
    do {
        v = 10u*v + (unsigned)(c-'0');
        require(v < 2u*LIMIT, "witness range");
        c = fgetc(f);
    } while (c >= '0' && c <= '9');
    require(c == ' ' || c == '\n', "witness syntax");
    return v;
}

static unsigned lookup(const Audit *a, unsigned x, unsigned y)
{
    unsigned h = (x*509u + y) % PAIRS;
    while (a->index[h]) {
        const Gate *g = &a->gate[a->index[h]];
        if (g->a == x && g->b == y) break;
        h = (h+1u) % PAIRS;
    }
    return h;
}

static void graph(Audit *a, FILE *in)
{
    unsigned i;
    for (i = 0; i < PO; ++i) a->output[i] = number(in);
    for (i = 1; i <= 64u; ++i) a->gate[i].support = UINT64_C(1) << (i-1u);
    for (i = 65; i < LIMIT; ++i) {
        Gate *g = &a->gate[i];
        unsigned h;
        g->a = number(in);
        g->b = number(in);
        require(g->b >= 2 && g->b <= g->a && g->a < 2u*i, "AND order");
        h = lookup(a,g->a,g->b);
        require(!a->index[h], "repeated AND");
        a->index[h] = i;
        g->support = a->gate[g->a/2u].support | a->gate[g->b/2u].support;
    }
}

static unsigned recover(Audit *a, const Signal *s)
{
    unsigned phase, row, x, y, id;
    if (s->count == 0) return (unsigned)s->table;
    if (s->count == 1) {
        require(s->table == 1 || s->table == 2, "alias");
        return a->literal[s->pin[0]] ^ (unsigned)(s->table == 1);
    }
    require(s->count == 2, "AIG gate width");
    for (phase = 0; phase <= 1; ++phase) {
        for (row = 0; row < 4; ++row)
            if (s->table == ((1u << row) ^ (phase ? 15u : 0u))) break;
        if (row < 4) break;
    }
    require(row < 4, "AND table");
    x = a->literal[s->pin[0]] ^ (1u ^ (row & 1u));
    y = a->literal[s->pin[1]] ^ (1u ^ (row >> 1));
    id = a->index[lookup(a,x > y ? x : y,x > y ? y : x)];
    require(id && !a->bound[id], "unmatched or repeated gate");
    a->bound[id] = 1;
    return 2u*id + phase;
}

void bind_original(Audit *a, const Network *n, FILE *in)
{
    unsigned i;
    char name[32];
    require(n->ni == 64 && n->no == PO && n->size == GATES, "original dimensions");
    graph(a,in);
    for (i = 0; i < 64; ++i) {
        (void)snprintf(name,sizeof(name),"a[%u]",i);
        require(!strcmp(n->s[n->pi[i]].name,name), "input label");
        a->literal[n->pi[i]] = 2u*(i+1u);
    }
    for (i = 0; i < n->scheduled; ++i) {
        unsigned wire = n->order[i];
        a->literal[wire] = recover(a,&n->s[wire]);
    }
    for (i = 65; i < LIMIT; ++i) require(a->bound[i] == 1, "missing AND");
    for (i = 0; i < PO; ++i) {
        (void)snprintf(name,sizeof(name),"asquared[%u]",i);
        require(!strcmp(n->s[n->po[i]].name,name), "output label");
        require(a->literal[n->po[i]] == a->output[i], "output equation");
    }
    (void)puts("PASS  18484 AND nodes  128 signed outputs");
}

void row_start(Audit *a, const unsigned *variables, unsigned arity, unsigned row)
{
    unsigned i;
    ++a->epoch;
    a->stamp[0] = a->epoch;
    for (i = 0; i < arity; ++i) {
        unsigned v = variables[i];
        require(v && v < LIMIT && a->stamp[v] != a->epoch, "cut boundary");
        a->stamp[v] = a->epoch;
        a->cache[v] = (row >> i) & 1u;
    }
}

static unsigned evaluate_at(Audit *a, unsigned lit, unsigned depth)
{
    unsigned v = lit/2u;
    if (a->stamp[v] != a->epoch) {
        const Gate *g = &a->gate[v];
        unsigned left, right;
        require(v >= 65 && depth < 512, "cut is not closed");
        left = evaluate_at(a,g->a,depth+1u);
        right = evaluate_at(a,g->b,depth+1u);
        a->cache[v] = left & right;
        a->stamp[v] = a->epoch;
    }
    return a->cache[v] ^ (lit & 1u);
}

unsigned read_lit(Audit *a, unsigned lit)
{
    require(lit < LIMIT*2u, "edge range");
    return evaluate_at(a,lit,0);
}

static int order(const void *p, const void *q)
{
    const Forbidden *x = p, *y = q;
    unsigned j;
    for (j = 0; j < 3; ++j) {
        if (x->p[j] < y->p[j]) return -1;
        if (x->p[j] > y->p[j]) return 1;
    }
    return 0;
}

static int signed_id(unsigned edge)
{
    int v = (int)(edge/2u);
    return (edge & 1u) ? -v : v;
}

static unsigned unique_patterns(Audit *a)
{
    unsigned i, n = 0;
    qsort(a->bad,a->count,sizeof(a->bad[0]),order);
    for (i = 0; i < a->count; ++i)
        if (!n || order(&a->bad[i],&a->bad[n-1u]) != 0) a->bad[n++] = a->bad[i];
    return n;
}

void contradict(Audit *a, FILE *file)
{
    unsigned n = unique_patterns(a), i, j, count = 3u*GATES+1u;
    require(n == 2521, "unexpected exceptional rows");
    (void)fputs("p cnf 21069 60821\n",file);
    for (i = 65; i < LIMIT; ++i) {
        int x = signed_id(a->gate[i].a), y = signed_id(a->gate[i].b);
        (void)fprintf(file,"-%u %d 0\n-%u %d 0\n%u %d %d 0\n",i,x,i,y,i,-x,-y);
    }
    for (i = 0; i < n; ++i)
        for (j = 0; j < 3; ++j) {
            unsigned p = a->bad[i].p[j];
            if (p) {
                (void)fprintf(file,"-%u %d 0\n",i+LIMIT,signed_id(p));
                ++count;
            }
        }
    for (i = 0; i < n; ++i) (void)fprintf(file,"%u ",i+LIMIT);
    (void)fputs("0\n",file);
    require(count == 60821 && !ferror(file), "exception CNF");
}
