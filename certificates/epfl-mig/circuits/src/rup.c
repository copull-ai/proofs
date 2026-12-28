/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
/* Small hosted verifier for the exact certificate subset used here.
 * Accept positive-hint reverse unit propagation and deletion records.
 * Proof order is checked, and no search or SAT library is involved. */
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { VARIABLES = 1000000, CLAUSES = 2000000, LITERALS = 36000000 };
typedef struct {
    int lit[LITERALS], trail[VARIABLES+1], sign[VARIABLES+1];
    unsigned first[CLAUSES+1], n, base, size, used, assigned;
} Database;

static void check(int ok, const char *why)
{
    if (!ok) {
        (void)fprintf(stderr,"Rejected %s\n",why);
        exit(EXIT_FAILURE);
    }
}

static int nonblank(FILE *f)
{
    int c;
    do { c = fgetc(f); } while (c == ' ' || c == '\r' || c == '\n' || c == '\t');
    check(!ferror(f), "input error");
    return c;
}

static int integer(FILE *f, int c)
{
    int n = 0, neg = c == '-';
    if (neg) c = fgetc(f);
    check(c >= '0' && c <= '9', "expected a number");
    do {
        check(n <= (INT_MAX - (c-'0'))/10, "integer limit");
        n = n*10 + (c-'0');
        c = fgetc(f);
    } while (c >= '0' && c <= '9');
    check(c == EOF || c == ' ' || c == '\n' || c == '\r' || c == '\t', "bad number");
    check(!neg || n != 0, "negative zero");
    return neg ? -n : n;
}

static int next(FILE *f)
{
    return integer(f,nonblank(f));
}

static unsigned natural(FILE *f)
{
    int v = next(f);
    check(v >= 0, "negative clause or hint");
    return (unsigned)v;
}

static unsigned index_of(int lit, const Database *d)
{
    unsigned v = (unsigned)(lit < 0 ? -lit : lit);
    check(v > 0 && v <= d->n, "invalid literal");
    return v;
}

static void add(Database *d, FILE *f, int x)
{
    check(d->size < CLAUSES, "clause limit");
    d->first[++d->size] = d->used+1u;
    while (x) {
        (void)index_of(x,d);
        check(d->used < LITERALS, "literal limit");
        d->lit[d->used++] = x;
        x = next(f);
    }
    check(d->used < LITERALS, "literal limit");
    d->lit[d->used++] = 0;
}

static void problem(Database *d, FILE *f)
{
    int c = nonblank(f);
    char token[4];
    check(c == 'p' && fscanf(f,"%3s",token) == 1 && !strcmp(token,"cnf"), "DIMACS preamble");
    d->n = natural(f);
    d->base = natural(f);
    check(d->n > 0 && d->n <= VARIABLES && d->base > 0 && d->base < CLAUSES, "formula size");
    while (d->size < d->base) add(d,f,next(f));
    check(nonblank(f) == EOF, "extra formula data");
}

static void assign(Database *d, int x)
{
    unsigned v = index_of(x,d);
    int s = x > 0 ? 1 : -1;
    if (d->sign[v]) {
        check(d->sign[v] == s, "inconsistent assignment");
        return;
    }
    d->sign[v] = s;
    d->trail[d->assigned++] = (int)v;
}

static int value(const Database *d, int x)
{
    int s = d->sign[index_of(x,d)];
    return x > 0 ? s : -s;
}

static int unit(const Database *d, unsigned id)
{
    unsigned p;
    int pivot = 0;
    check(id && id < d->size && d->first[id], "unknown or deleted hint");
    for (p = d->first[id]-1u; d->lit[p]; ++p) {
        int x = d->lit[p], v = value(d,x);
        check(v <= 0, "satisfied hint");
        if (!v) {
            check(!pivot || pivot == x, "nonunit hint");
            pivot = x;
        }
    }
    return pivot;
}

static void derive(Database *d, FILE *f)
{
    unsigned p, hint;
    int conflict = 0;
    for (p = d->first[d->size]-1u; d->lit[p]; ++p) assign(d,-d->lit[p]);
    while ((hint = natural(f)) != 0) {
        int pivot;
        check(!conflict, "unused hint");
        pivot = unit(d,hint);
        if (!pivot) conflict = 1;
        else assign(d,pivot);
    }
    check(conflict, "missing contradiction");
    while (d->assigned) d->sign[d->trail[--d->assigned]] = 0;
}

static void proof(Database *d, FILE *f)
{
    int done = 0;
    while (!done) {
        unsigned id = natural(f);
        int c = nonblank(f);
        if (c == 'd') {
            unsigned k;
            check(id == d->size, "deletion index");
            while ((k = natural(f)) != 0) {
                check(k <= d->size && d->first[k], "invalid deletion");
                d->first[k] = 0;
            }
        } else {
            check(id == d->size + 1u, "nonconsecutive clause");
            add(d,f,integer(f,c));
            derive(d,f);
            done = !d->lit[d->first[id]-1u];
        }
    }
    check(nonblank(f) == EOF, "extra proof data");
    (void)printf("UNSAT  %u original  %u derived  final empty %u\n",d->base,d->size-d->base,d->size);
}

static void model(Database *d, FILE *f)
{
    unsigned i;
    char token[16];
    int complete = 0;
    check(nonblank(f) == 's' && fscanf(f,"%15s",token) == 1 &&
          !strcmp(token,"SATISFIABLE"), "model header");
    check(nonblank(f) == 'v', "model line");
    while (!complete) {
        int c = nonblank(f), x;
        if (c == 'v') c = nonblank(f);
        x = integer(f,c);
        if (!x) complete = 1;
        else assign(d,x);
    }
    check(d->assigned == d->n && nonblank(f) == EOF, "model size");
    for (i = 1; i <= d->base; ++i) {
        unsigned k;
        int ok = 0;
        for (k = d->first[i]-1u; d->lit[k]; ++k)
            if (value(d,d->lit[k]) > 0) ok = 1;
        check(ok, "violated clause");
    }
    (void)printf("SAT  %u assigned  %u satisfied\n",d->n,d->base);
}

int main(int argc, char **argv)
{
    FILE *p, *q;
    Database *d;
    check(argc == 4 && (!strcmp(argv[1],"proof") || !strcmp(argv[1],"model")),
          "usage rup proof|model problem.cnf certificate");
    p = fopen(argv[2],"rb");
    q = fopen(argv[3],"rb");
    d = calloc(1,sizeof(*d));
    check(p && q && d, "file or storage");
    problem(d,p);
    if (!strcmp(argv[1],"proof")) proof(d,q);
    else model(d,q);
    check(!fclose(p) && !fclose(q), "close");
    free(d);
    return 0;
}
