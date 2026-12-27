/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "cut.h"

typedef struct { FILE *file; unsigned clauses; } Writer;

static int var(unsigned id, unsigned offset)
{
    return (int)(11u + id + (id < PEOPLE ? 0u : offset));
}

static int literal(unsigned id, unsigned offset, unsigned bit)
{
    int x = var(id,offset);
    return bit ? -x : x;
}

static void emit(Writer *w, int x)
{
    if (!x) ++w->clauses;
    if (w->file) (void)fprintf(w->file,"%d%c",x,x ? ' ' : '\n');
}

static void mask(Writer *w, const Signal *s, unsigned row, unsigned offset)
{
    unsigned p;
    for (p = 0; p < s->count; ++p) emit(w,literal(s->pin[p],offset,(row >> p) & 1u));
}

static void equations(Writer *w, const Network *n, unsigned offset, int flip)
{
    unsigned i;
    for (i = 0; i < PEOPLE; ++i) require(n->pi[i] == i, "non-contiguous PI numbering");
    for (i = 0; i < n->scheduled; ++i) {
        unsigned id = n->order[i], row;
        const Signal *s = &n->s[id];
        for (row = 0; row < (1u << s->count); ++row) {
            unsigned bit = (unsigned)((s->table >> row) & 1u);
            if (flip && s->output) bit ^= 1u;
            mask(w,s,row,offset);
            emit(w,literal(id,offset,bit ^ 1u));
            emit(w,0);
        }
    }
}

static void annotate(Writer *w, const Signal *s, unsigned offset, const Range *r)
{
    unsigned row, x, p;
    for (row = 0; row < (1u << s->count); ++row)
        for (x = 0; x < 1024; ++x) {
            if (r[row].lo <= x && x <= r[row].hi) continue;
            mask(w,s,row,offset);
            for (p = 0; p < 10; ++p) {
                int bit = (int)p+1;
                emit(w,((x >> p) & 1u) ? -bit : bit);
            }
            emit(w,0);
        }
}

static void rounded(Range r[8])
{
    const unsigned up[] = {1,1,0,1,0,0,0,0};
    unsigned row, x;
    for (row = 0; row < 8; ++row) r[row] = (Range){UNREACHED,0};
    for (x = 0; x <= PEOPLE; ++x) {
        unsigned i, y = x;
        for (i = 0; i < 8; ++i) y = (y + up[i]) / 2u;
        require(y == (x+11u)/256u, "column invariant");
        for (row = 0; row < 8; ++row)
            if ((row & 1u) + ((row >> 1) & 1u) + (row >> 2) == y) {
                if (r[row].lo > x) r[row].lo = x;
                r[row].hi = x;
            }
    }
}

static void formula(Writer *w, const Network *a, const Cut *cut, const Network *b, int flip)
{
    unsigned offset = a->n - PEOPLE, i;
    const Signal *last = &b->s[b->s[b->po[0]].pin[0]];
    Range bounds[8];
    require(last->count == 3, "proposal tail");
    rounded(bounds);
    annotate(w,&a->s[cut->node],0,cut->row);
    annotate(w,last,offset,bounds);
    for (i = 0; i < 2; ++i) {
        emit(w,literal(a->po[0],0,i));
        emit(w,literal(b->po[0],offset,i));
        emit(w,0);
    }
    equations(w,a,0,0);
    equations(w,b,offset,flip);
    if (flip) {
        for (i = 0; i < PEOPLE; ++i) { emit(w,var(i,0)); emit(w,0); }
        for (i = 0; i < 10; ++i) {
            int bit = (int)i+1;
            emit(w,((PEOPLE >> i) & 1u) ? bit : -bit);
            emit(w,0);
        }
    }
}

void miter(const Network *a, const Cut *cut, const Network *b, const char *path, int mutation)
{
    Writer w = {NULL,0};
    unsigned vars = 10u + a->n + b->n - PEOPLE;
    unsigned clauses;
    formula(&w,a,cut,b,mutation);
    clauses = w.clauses;
    w.clauses = 0;
    w.file = fopen(path,"wb");
    require(w.file != NULL, "CNF output");
    (void)fprintf(w.file,"p cnf %u %u\n",vars,clauses);
    formula(&w,a,cut,b,mutation);
    require(!ferror(w.file) && !fclose(w.file) && w.clauses == clauses, "CNF write");
    (void)printf("CNF  %u variables  %u clauses  output flip %d\n",vars,clauses,mutation);
}
