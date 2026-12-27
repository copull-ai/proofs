/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "cut.h"
#include <stdlib.h>
#include <string.h>

static void inputs(const Network *n)
{
    char name[32];
    unsigned i;
    require(n->ni == PEOPLE && n->no == 1, "wrong interface");
    for (i = 0; i < PEOPLE; ++i) {
        (void)snprintf(name,sizeof(name),"A[%u]",i);
        require(!strcmp(n->s[n->pi[i]].name,name), "input order");
    }
    require(!strcmp(n->s[n->po[0]].name,"maj"), "unexpected output");
}

static void rows(const Network *n, const Cut *cut)
{
    unsigned i;
    const Signal *s = &n->s[cut->node];
    (void)printf("cut %s  pins %u\n",s->name,s->count);
    for (i = 0; i < (1u << s->count); ++i) {
        Range r = cut->row[i];
        if (r.lo <= r.hi) (void)printf("row %u  weight extremes %u..%u\n",i,r.lo,r.hi);
        else (void)printf("row %u  unreachable\n",i);
    }
}

int main(int argc, char **argv)
{
    Network *v, *n;
    Cut cut;
    require(argc == 2 || argc == 5 || argc == 6 || argc == 7,
            "usage voter new.v [blif ref tree [miter.cnf [flip]]]");
    v = majorities(argv[1]);
    inspect(v,argv[1]);
    schedule_check(v);
    if (argc > 2) {
        require(!strcmp(argv[2],"blif"), "reference format");
        n = blif(argv[3]);
        inputs(n);
        inspect(n,argv[3]);
        exact_weights(n,argv[4],&cut);
        rows(n,&cut);
        if (argc == 7) require(!strcmp(argv[6],"flip"), "expected flip");
        if (argc >= 6) miter(n,&cut,v,argv[5],argc == 7);
        free(n);
    }
    free(v);
    return 0;
}
