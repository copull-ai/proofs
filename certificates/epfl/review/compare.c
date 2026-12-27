/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

typedef struct { unsigned map[NODES]; } Vars;

static int labels(const Network *a, const Network *b, unsigned i, int out)
{
    char x[24], y[24];
    const char *u = a->s[out ? a->po[i] : a->pi[i]].name;
    const char *v = b->s[out ? b->po[i] : b->pi[i]].name;
    if (!strcmp(u,v)) return 1;
    if (a->ni != 11 || a->no != 7) return 0;
    (void)snprintf(x,sizeof(x),"%c[%u]",out ? (i < 4 ? 'M' : 'E') : 'B',out && i >= 4 ? i-4u : i);
    (void)snprintf(y,sizeof(y),"n%u",out ? 37u+2u*i : 2u+i);
    return !strcmp(u,x) && !strcmp(v,y);
}

static void allocate(const Network *a, const Network *b, Vars *v, Vars *w)
{
    unsigned i;
    require(a->ni == b->ni && a->no == b->no, "port counts");
    for (i = 0; i < a->ni; ++i) {
        unsigned number = a->ni == 256 && a->no == 129 ? (2u*(i%128u) + i/128u) : i;
        require(labels(a,b,i,0), "PI declaration");
        v->map[a->pi[i]] = number+1u;
        w->map[b->pi[i]] = number+1u;
    }
    for (i = 0; i < a->no; ++i)
        require(labels(a,b,i,1), "PO declaration");
    for (i = 0; i < a->scheduled; ++i) v->map[a->order[i]] = 1u+a->ni+i;
    for (i = 0; i < b->scheduled; ++i) w->map[b->order[i]] = 1u+a->n+i;
}

static unsigned terms(const Network *n)
{
    unsigned i, total = 0;
    for (i = 0; i < n->scheduled; ++i) total += 1u << n->s[n->order[i]].count;
    return total;
}

static void literal(FILE *f, unsigned number, unsigned negative)
{
    (void)fprintf(f,"%s%u ",negative ? "-" : "",number);
}

static void equations(FILE *f, const Network *n, const Vars *v)
{
    unsigned i;
    for (i = 0; i < n->scheduled; ++i) {
        unsigned id = n->order[i], row;
        const Signal *s = &n->s[id];
        for (row = 0; row < (1u << s->count); ++row) {
            unsigned k;
            for (k = 0; k < s->count; ++k)
                literal(f,v->map[s->pin[k]],(row >> k) & 1u);
            literal(f,v->map[id],(unsigned)(1u ^ ((s->table >> row) & 1u)));
            (void)fputs("0\n",f);
        }
    }
}

static void difference(FILE *f, const Network *a, const Network *b, const Vars *v, const Vars *w)
{
    unsigned i, off = a->n+b->scheduled+1u;
    (void)fprintf(f,"p cnf %u %u\n",off+a->no-1u,terms(a)+terms(b)+4u*a->no+1u);
    equations(f,a,v);
    equations(f,b,w);
    for (i = 0; i < a->no; ++i) {
        unsigned row;
        for (row = 0; row < 4; ++row) {
            literal(f,v->map[a->po[i]],row & 1u);
            literal(f,w->map[b->po[i]],row >> 1);
            literal(f,off+i,(unsigned)(row == 0 || row == 3));
            (void)fputs("0\n",f);
        }
    }
    for (i = 0; i < a->no; ++i) literal(f,off+i,0);
    (void)fputs("0\n",f);
}

static void metrics(const Network *b, const char *size, const char *depth)
{
    unsigned i;
    char pair[24];
    (void)snprintf(pair,sizeof(pair),"%u",b->size);
    require(!strcmp(pair,size), "size mismatch");
    (void)snprintf(pair,sizeof(pair),"%u",b->depth);
    require(!strcmp(pair,depth), "depth mismatch");
    for (i = 0; i < b->n; ++i) {
        const Signal *s = &b->s[i];
        if (s->count > 1u) require(s->live != 0, "dead LUT");
    }
}

int main(int argc, char **argv)
{
    FILE *f;
    Vars v, w;
    Network *a, *b;
    require(argc == 6, "usage compare original mapped size depth out.cnf");
    a = blif(argv[1]);
    b = blif(argv[2]);
    inspect(a,argv[1]);
    inspect(b,argv[2]);
    metrics(b,argv[3],argv[4]);
    allocate(a,b,&v,&w);
    f = fopen(argv[5],"wb");
    require(f != NULL, "CNF output file");
    difference(f,a,b,&v,&w);
    require(!ferror(f) && !fclose(f), "CNF write");
    free(a);
    free(b);
    return 0;
}
