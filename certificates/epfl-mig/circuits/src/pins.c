/* SPDX-License-Identifier: MIT */
#include "net.h"
#include <stdlib.h>
#include <string.h>

static unsigned gates(const Network *g)
{
    unsigned i,n=0;
    for(i=0;i<g->n;++i)n+=(unsigned)(g->s[i].live && g->s[i].count>1u);
    return n;
}
int main(int argc,char **argv)
{
    Network *a,*b;
    unsigned i,va,vb;
    FILE *f;
    require(argc==5,"original.blif candidate.v names.tsv paths.tsv");
    a=blif(argv[1]);
    b=majorities(argv[2],a->ni,a->no);
    require(a->ni==b->ni && a->no==b->no,"pin count");
    f=fopen(argv[3],"wb");
    require(f!=NULL,"pin file");
    for(i=0;i<a->ni;++i)
        fprintf(f,"in\t%u\t%s\t%s\n",i,a->s[a->pi[i]].name,b->s[b->pi[i]].name);
    for(i=0;i<a->no;++i)
        fprintf(f,"out\t%u\t%s\t%s\n",i,a->s[a->po[i]].name,b->s[b->po[i]].name);
    require(!ferror(f) && !fclose(f),"write pins");
    va=gates(a);vb=gates(b);
    require(vb==b->size,"unreachable majority");
    f=fopen(argv[4],"wb");
    require(f!=NULL,"report file");
    fprintf(f,"inputs\toutputs\treference\treference_live\treference_depth\tgates\tlive\tdepth\n");
    fprintf(f,"%u\t%u\t%u\t%u\t%u\t%u\t%u\t%u\n",a->ni,a->no,a->size,va,a->depth,b->size,vb,b->depth);
    require(!ferror(f) && !fclose(f),"write metrics");
    free(a);free(b);return 0;
}
