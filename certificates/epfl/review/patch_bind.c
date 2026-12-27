/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

static unsigned mapped(const Network *n, unsigned id, unsigned offset)
{
    return id + 1u + (id < n->ni ? 0u : offset);
}

static unsigned equations(FILE *out, const Network *n, unsigned offset)
{
    unsigned i, count = 0;
    for (i = n->ni; i < n->n; ++i) {
        const Signal *s = &n->s[i];
        unsigned row;
        require(s->kind == LOGIC && s->live, "cut cell");
        for (row = 0; row < (1u << s->count); ++row) {
            unsigned k;
            if (out) {
                for (k = 0; k < s->count; ++k)
                    (void)fprintf(out,"%s%u ",((row >> k) & 1u) ? "-" : "",mapped(n,s->pin[k],offset));
                (void)fprintf(out,"%s%u 0\n",((s->table >> row) & 1u) ? "" : "-",mapped(n,i,offset));
            }
            ++count;
        }
    }
    return count;
}

int main(int argc, char **argv)
{
    Network *a, *b;
    unsigned i, top, count, x, y;
    FILE *f;
    require(argc == 4, "expected first cut, second cut and CNF");
    a = blif(argv[1]);
    b = blif(argv[2]);
    require(a->ni == b->ni && a->ni <= 7 && a->no == 1 && b->no == 1, "cut interface");
    for (i = 0; i < a->ni; ++i)
        require(a->pi[i] == i && b->pi[i] == i && !strcmp(a->s[i].name,b->s[i].name), "cut input order");
    require(!strcmp(a->s[a->po[0]].name,b->s[b->po[0]].name), "cut output");
    top = a->n + b->scheduled + 1u;
    count = equations(NULL,a,0) + equations(NULL,b,a->scheduled) + 3u;
    x = mapped(a,a->po[0],0);
    y = mapped(b,b->po[0],a->scheduled);
    f = fopen(argv[3],"wb");
    require(f != NULL, "CNF output");
    (void)fprintf(f,"p cnf %u %u\n",top,count);
    (void)equations(f,a,0);
    (void)equations(f,b,a->scheduled);
    (void)fprintf(f,"-%u %u %u 0\n-%u -%u -%u 0\n%u 0\n",top,x,y,top,x,y,top);
    require(!ferror(f) && !fclose(f), "CNF write");
    free(a);
    free(b);
    return 0;
}
