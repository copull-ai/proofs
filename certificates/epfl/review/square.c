/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

extern uint8_t square_patch(uint8_t site, uint8_t boundary);

typedef struct {
    unsigned before, after, count, leaf[7];
} Site;

static unsigned known_id(Network *n, const char *name)
{
    unsigned prev = n->n;
    unsigned id = symbol(n,name);
    require(id < prev, "missing common vertex");
    return id;
}

static int same(const Network *a, unsigned x, const Network *b, unsigned y)
{
    unsigned i;
    const Signal *u = &a->s[x], *v = &b->s[y];
    if (strcmp(u->name,v->name) || u->kind != v->kind ||
        u->count != v->count || u->table != v->table) return 0;
    for (i = 0; i < u->count; ++i)
        if (strcmp(a->s[u->pin[i]].name,b->s[v->pin[i]].name)) return 0;
    return 1;
}

static unsigned bind(Network *full, const Network *cut)
{
    unsigned i;
    require(cut->no == 1 && cut->ni <= 7 && cut->ni > 0, "cut size");
    for (i = 0; i < cut->scheduled; ++i) {
        unsigned y = cut->order[i];
        unsigned x = known_id(full,cut->s[y].name);
        require(same(full,x,cut,y), "unbound local equation");
    }
    return known_id(full,cut->s[cut->po[0]].name);
}

static unsigned value(const Network *n, unsigned bits)
{
    unsigned char v[NODES] = {0};
    unsigned i;
    for (i = 0; i < n->ni; ++i) v[n->pi[i]] = (unsigned char)((bits >> i) & 1u);
    evaluate(n,v);
    return v[n->po[0]];
}

static unsigned site(Network *a, Network *b, Site *s, unsigned index, char **paths)
{
    Network *u = blif(paths[0]), *v = blif(paths[1]);
    unsigned i, rows;
    s->before = bind(a,u);
    s->after = bind(b,v);
    require(!strcmp(a->s[s->before].name,b->s[s->after].name), "changed cut label");
    require(u->ni == v->ni, "cut boundary size");
    s->count = u->ni;
    for (i = 0; i < u->ni; ++i) {
        const char *name = u->s[u->pi[i]].name;
        require(!strcmp(name,v->s[v->pi[i]].name), "cut boundary order");
        s->leaf[i] = known_id(b,name);
        (void)known_id(a,name);
    }
    rows = 1u << u->ni;
    for (i = 0; i < rows; ++i) {
        unsigned x = value(u,i);
        require(x == value(v,i), "failed local identity");
        require(x == square_patch((uint8_t)index,(uint8_t)i), "word implementation");
    }
    (void)printf("site %u  %s  %u rows\n",index,b->s[s->after].name,rows);
    free(u);
    free(v);
    return rows;
}

static void bind_ports(const Network *a, const Network *b)
{
    unsigned i;
    require(a->ni == 64 && b->ni == 64 && a->no == 128 && b->no == 128, "port count");
    require(a->used == a->scheduled && b->used == b->scheduled, "unused signal");
    require(a->size == 1753 && b->size == 1752 && a->depth == 114 && b->depth == 115, "metrics");
    for (i = 0; i < a->ni; ++i) require(same(a,a->pi[i],b,b->pi[i]), "PI");
    for (i = 0; i < a->no; ++i)
        require(!strcmp(a->s[a->po[i]].name,b->s[b->po[i]].name), "PO");
}

static int ready(const unsigned *pins, unsigned count, const unsigned char *equal)
{
    unsigned j;
    for (j = 0; j < count; ++j) if (!equal[pins[j]]) return 0;
    return 1;
}

static int transfer(Network *a, Network *b, const Site *sites, unsigned id,
                    const unsigned char *equal)
{
    const Signal *s = &b->s[id];
    unsigned before = known_id(a,s->name), k;
    require(strcmp(s->name,"m_1343") != 0, "deleted node present");
    for (k = 0; k < 7; ++k)
        if (sites[k].after == id) {
            require(sites[k].before == before && !same(a,before,b,id), "unchanged edit");
            return ready(sites[k].leaf,sites[k].count,equal);
        }
    require(same(a,before,b,id), "unexpected edit");
    return ready(s->pin,s->count,equal);
}

static void induct(Network *a, Network *b, const Site *sites)
{
    unsigned char equal[NODES] = {0};
    unsigned i, done = 0;
    require(a->n == b->n + 1u && b->scheduled == 1754, "vertex counts");
    (void)known_id(a,"m_1343");
    for (i = 0; i < b->ni; ++i) equal[b->pi[i]] = 1;
    while (done != b->scheduled) {
        unsigned before = done;
        for (i = 0; i < b->scheduled; ++i) {
            unsigned id = b->order[i];
            if (!equal[id] && transfer(a,b,sites,id,equal)) {
                equal[id] = 1;
                ++done;
            }
        }
        require(before < done, "cycle in equality dependencies");
    }
    for (i = 0; i < b->no; ++i) require(equal[b->po[i]] != 0, "incomplete output binding");
}

int main(int argc, char **argv)
{
    Network *a, *b;
    Site s[7];
    unsigned k, rows = 0;
    require(argc == 17, "usage square parent new (old-cut new-cut) seven times");
    a = blif(argv[1]);
    b = blif(argv[2]);
    inspect(a,argv[1]);
    inspect(b,argv[2]);
    bind_ports(a,b);
    for (k = 0; k < 7; ++k) {
        unsigned j;
        rows += site(a,b,&s[k],k,argv + 3u + k*2u);
        for (j = 0; j < k; ++j) require(s[j].after != s[k].after, "duplicate edit");
    }
    require(rows == 624, "row count");
    induct(a,b,s);
    free(a);
    free(b);
    (void)puts("PASS  624 local rows  1747 shared equations  128 outputs");
    return 0;
}
