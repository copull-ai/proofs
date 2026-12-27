/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "cut.h"
#include <stdlib.h>
#include <string.h>

enum { MAX_FRONT = 63, MAX_STATES = 16384, MAP_SIZE = 32768, MAX_HEIGHT = 64 };
typedef struct { uint64_t bits; Range r; } State;
typedef struct {
    unsigned width, length, wire[MAX_FRONT], index[MAP_SIZE];
    State states[MAX_STATES];
} Front;
typedef struct {
    unsigned available[NODES], op[NODES], count;
    unsigned char val[NODES];
} Join;
typedef struct {
    const Network *n;
    Range supply[NODES], demand[NODES];
    FILE *plan;
    Join j;
    Cut *cut;
    uint64_t pairs;
} Check;

static void merge(Range *r, Range b)
{
    if (r->lo > b.lo) r->lo = b.lo;
    if (r->hi < b.hi) r->hi = b.hi;
}

static int within(Range a, Range b)
{
    return a.lo >= b.lo && a.hi <= b.hi;
}

static unsigned port(const Network *n, unsigned i)
{
    return n->pi[i == 1000u ? i : (847u + i) % 1000u];
}

static void prepare(Check *c)
{
    unsigned i, j;
    const Network *n = c->n;
    require(n->ni == PEOPLE && n->no == 1 && n->used == n->scheduled, "reference dimensions");
    for (i = 0; i < n->n; ++i) {
        c->supply[i].lo = PEOPLE;
        c->demand[i].lo = PEOPLE;
    }
    for (i = 0; i < PEOPLE; ++i) c->supply[port(n,i)] = (Range){i,i+1u};
    for (i = 0; i < n->scheduled; ++i) {
        unsigned id = n->order[i];
        const Signal *s = &n->s[id];
        require(s->count != 0, "unexpected constant");
        for (j = 0; j < s->count; ++j) merge(&c->supply[id],c->supply[s->pin[j]]);
        for (j = 0; j < s->count; ++j) merge(&c->demand[s->pin[j]],c->supply[id]);
    }
    i = n->po[0];
    while (n->s[i].count == 1) i = n->s[i].pin[0];
    require(n->s[i].count > 1 && c->supply[i].lo == 0 && c->supply[i].hi == PEOPLE, "output support");
    c->cut->node = i;
    for (j = 0; j < PATTERNS; ++j) c->cut->row[j] = (Range){UNREACHED,0};
}

static void record(Front *f, uint64_t bits, Range w)
{
    unsigned h = (unsigned)((bits * UINT64_C(11400714819323198485)) >> 49);
    while (f->index[h]) {
        State *s = &f->states[f->index[h]-1u];
        if (s->bits == bits) {
            merge(&s->r,w);
            return;
        }
        h = (h + 1u) % MAP_SIZE;
    }
    require(f->length < MAX_STATES, "state budget");
    f->states[f->length++] = (State){bits,w};
    f->index[h] = f->length;
}

static Front *fresh(void)
{
    Front *p = calloc(1,sizeof(*p));
    require(p != NULL, "state memory");
    return p;
}

static void expose(Join *j, const Front *f)
{
    unsigned i;
    for (i = 0; i < f->width; ++i) {
        unsigned w = f->wire[i];
        require(!j->available[w], "overlapping partitions");
        j->available[w] = 1u;
    }
}

static void activate(Check *c, Front *out, Range r, unsigned split)
{
    const Network *n = c->n;
    unsigned i;
    Join *j = &c->j;
    for (i = 0; i < n->scheduled; ++i) {
        unsigned id = n->order[i], p;
        Range need = c->supply[id];
        if (!within(need,r)) continue;
        if (split && (need.hi <= split || need.lo >= split)) continue;
        require(!j->available[id], "duplicate evaluation");
        for (p = 0; p < n->s[id].count; ++p)
            require(j->available[n->s[id].pin[p]] != 0, "missing cut input");
        j->op[j->count++] = id;
        j->available[id] = 1u;
    }
    for (i = 0; i < n->n; ++i)
        if (within(c->supply[i],r) && (n->s[i].output || !within(c->demand[i],r))) {
            require(j->available[i] && out->width < MAX_FRONT, "frontier width or driver");
            out->wire[out->width++] = i;
        }
}

static void unpack(Join *j, const Front *f, uint64_t bits)
{
    unsigned i;
    for (i = 0; i < f->width; ++i) j->val[f->wire[i]] = (unsigned char)((bits >> i) & 1u);
}

static void combine(Check *c, Front *out, Range w)
{
    Join *j = &c->j;
    unsigned i;
    uint64_t key = 0;
    for (i = 0; i < j->count; ++i) {
        unsigned id = j->op[i], p, row = 0;
        const Signal *s = &c->n->s[id];
        for (p = 0; p < s->count; ++p) row |= (unsigned)j->val[s->pin[p]] << p;
        j->val[id] = (unsigned char)((s->table >> row) & 1u);
        if (id == c->cut->node) merge(&c->cut->row[row],w);
    }
    for (i = 0; i < out->width; ++i) key |= (uint64_t)j->val[out->wire[i]] << i;
    record(out,key,w);
}

static Front *product(Check *c, Range r, unsigned split, const Front *a, const Front *b)
{
    unsigned x, y;
    Front *out = fresh();
    Join *j = &c->j;
    (void)memset(j->available,0,sizeof(j->available));
    j->count = 0;
    expose(j,a);
    expose(j,b);
    activate(c,out,r,split);
    c->pairs += (uint64_t)a->length * b->length;
    require(c->pairs <= UINT64_C(10000000), "transition budget");
    for (x = 0; x < a->length; ++x) {
        Range u = a->states[x].r;
        unpack(j,a,a->states[x].bits);
        for (y = 0; y < b->length; ++y) {
            Range v = b->states[y].r;
            unpack(j,b,b->states[y].bits);
            combine(c,out,(Range){u.lo+v.lo,u.hi+v.hi});
        }
    }
    return out;
}

static unsigned division(FILE *plan, Range r)
{
    unsigned k = 0;
    int x;
    while ((x = fgetc(plan)) >= '0' && x <= '9') {
        k = k * 10u + (unsigned)(x - '0');
        require(k < PEOPLE, "partition range");
    }
    require(x == '\n' && r.lo < k && k < r.hi, "invalid split");
    return k;
}

static Front *visit(Check *c, Range r, unsigned depth)
{
    Front *a, *b, *out;
    unsigned split = 0;
    require(depth < MAX_HEIGHT, "partition height");
    if (r.hi == r.lo+1u) {
        a = fresh();
        b = fresh();
        a->wire[a->width++] = port(c->n,r.lo);
        record(a,0,(Range){0,0});
        record(a,1,(Range){1,1});
        record(b,0,(Range){0,0});
    } else {
        split = division(c->plan,r);
        a = visit(c,(Range){r.lo,split},depth + 1u);
        b = visit(c,(Range){split,r.hi},depth + 1u);
    }
    out = product(c,r,split,a,b);
    free(a);
    free(b);
    return out;
}

void exact_weights(const Network *n, const char *path, Cut *cut)
{
    Check *c = calloc(1,sizeof(*c));
    Front *root;
    unsigned i;
    require(c != NULL, "checker memory");
    c->n = n;
    c->cut = cut;
    c->plan = fopen(path,"rb");
    require(c->plan != NULL, "partition file");
    prepare(c);
    root = visit(c,(Range){0,PEOPLE},0);
    require(fgetc(c->plan) == EOF && !ferror(c->plan) && !fclose(c->plan), "trailing partitions");
    require(root->width == 1 && root->length == 2 && root->wire[0] == n->po[0], "root");
    for (i = 0; i < 2; ++i) {
        State s = root->states[i];
        require(s.r.lo == (s.bits ? 501u : 0u) && s.r.hi == (s.bits ? 1001u : 500u), "threshold");
        (void)printf("output %u  weight extremes %u..%u\n",(unsigned)s.bits,s.r.lo,s.r.hi);
    }
    free(root);
    free(c);
}
