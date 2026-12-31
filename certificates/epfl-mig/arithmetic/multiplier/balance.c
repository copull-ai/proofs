/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
#include "arithmetic.h"
#include <stdlib.h>
#include <string.h>
enum { CELLS=8887, EXC=46, ROWS=(CELLS+EXC)*8 };
typedef struct { uint64_t key; Word w; } Monomial;
typedef struct {
    Monomial terms[ROWS];
    unsigned used,bad[EXC][4],tests;
} CutTable;
static Word read_factor(FILE *in)
{
    Word w={0,0};
    unsigned i;
    for (i=0;i<32;++i) {
        int c=fgetc(in);
        require((c>='0'&&c<='9')||(c>='a'&&c<='f'),"factor");
        w.hi=(w.hi<<4)|(w.lo>>60);
        w.lo=(w.lo<<4)|(unsigned)(c<='9'?c-'0':c-'a'+10);
    }
    require(fgetc(in)=='\n' && nonzero(w),"weight delimiter");
    return w;
}
static void put(CutTable *ctx, uint64_t key,Word w)
{
    require(ctx->used<ROWS,"term capacity");
    ctx->terms[ctx->used].key=key;
    ctx->terms[ctx->used++].w=w;
}
static void cell(CutTable *ctx, Audit *a,FILE *f,unsigned id)
{
    unsigned v[3],head=0,t=0,j,k,m;
    int val[8]={0};
    Word w;
    if (id<CELLS) head=number(f);
    for(j=0;j<3;++j) v[j]=number(f);
    m=v[2]?3u:2u;
    require(v[0]>0 && v[0]<v[1] && v[1]<LIMIT &&
            (!v[2] || (v[1]<v[2] && v[2]<LIMIT)),"cut indices");
    if (id<CELLS) {
        require(head>=129 && head<LIMIT && head>v[m-1u],"cut root");
        for (j=0;j<(1u<<m);++j) {
            row_start(a,v,m,j);
            val[j]=(int)read_lit(a,2u*head);
            ++ctx->tests;
        }
    } else {
        unsigned b=id-CELLS;
        t=number(f);
        require(m==3 && t<8,"exception");
        for (k=0;k<3;++k) ctx->bad[b][k]=v[k];
        ctx->bad[b][3]=t;
        val[t]=1;
    }
    w=read_factor(f);
    if (head) a->weight[head]=plus(a->weight[head],negate(w));
    for (k=0;k<m;++k)
        for (j=0;j<(1u<<m);++j)
            if ((j>>k)&1u) val[j]-=val[j^(1u<<k)];
    for (j=0;j<(1u<<m);++j) if (val[j]) {
        uint64_t key=0;
        Word z={0,0};
        unsigned x=(unsigned)(val[j]<0?-val[j]:val[j]);
        for (k=m;k>0;--k) if ((j>>(k-1u))&1u) key=(key<<16)|v[k-1u];
        while (x--) z=plus(z,w);
        put(ctx, key,val[j]<0?negate(z):z);
    }
}
static int cmp(const void *p,const void *q)
{
    const Monomial *a=p,*b=q;
    return (a->key>b->key)-(a->key<b->key);
}
static void reduce(CutTable *ctx, Audit *a)
{
    unsigned i=0;
    qsort(ctx->terms,ctx->used,sizeof(*ctx->terms),cmp);
    while (i<ctx->used) {
        uint64_t key=ctx->terms[i].key;
        Word s={0,0};
        do { s=plus(s,ctx->terms[i++].w); } while(i<ctx->used && ctx->terms[i].key==key);
        if (key<LIMIT) a->weight[key]=plus(a->weight[key],s);
        else require(!nonzero(s),"internal nonlinear coefficient");
    }
}
static int lit(unsigned w)
{
    int x=(int)(w/2u);
    return w%2u?-x:x;
}
static void cnf(CutTable *ctx, const Audit *a,FILE *f)
{
    unsigned i,j;
    fprintf(f,"p cnf %u %u\n",LIMIT-1u+EXC,3u*(GATES+EXC)+1u);
    for (i=129;i<LIMIT;++i) {
        int x=lit(a->gate[i].a),y=lit(a->gate[i].b);
        fprintf(f,"-%u %d 0\n-%u %d 0\n%u %d %d 0\n",i,x,i,y,i,-x,-y);
    }
    for (i=0;i<EXC;++i)
        for (j=0;j<3;++j)
            fprintf(f,"-%u %s%u 0\n",i+LIMIT,((ctx->bad[i][3]>>j)&1u)?"":"-",ctx->bad[i][j]);
    for (i=0;i<EXC;++i) fprintf(f,"%u ",i+LIMIT);
    fputs("0\n",f);
}
int main(int argc,char **argv)
{
    unsigned i;
    FILE *f;
    Network *net;
    Audit *a=calloc(1,sizeof(*a));
    require(argc==4 && a,"usage balance source.blif identities.txt exceptions.cnf");
    CutTable *ctx=calloc(1,sizeof *ctx);
    require(ctx != NULL,"cut table allocation");
    net=blif(argv[1]);
    f=fopen(argv[2],"rb");
    require(f!=NULL,"open witness");
    bind_original(a,net,f);
    free(net);
    for(i=0;i<128;++i) {
        unsigned w=a->output[i];
        Word z=power(i);
        if (w&1u) { a->weight[0]=plus(a->weight[0],z); z=negate(z); }
        if (w>=2u) a->weight[w>>1]=plus(a->weight[w>>1],z);
    }
    for(i=0;i<CELLS+EXC;++i)cell(ctx, a,f,i);
    require(fgetc(f)==EOF && !ferror(f) && fclose(f)==0,"end of witness");
    reduce(ctx, a);
    printf("cuts %u rows %u\n",CELLS,ctx->tests);
    cofactor(a);
    f=fopen(argv[3],"wb");
    require(f!=NULL,"write CNF");
    cnf(ctx, a,f);
    require(!ferror(f)&&fclose(f)==0,"CNF output");
    free(a);
    puts("46 excluded rows require a separate RUP refutation");
    free(ctx);
    return 0;
}
