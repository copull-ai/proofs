/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
/* Compare 25 Boolean outputs over the entire 24-bit input domain. */
#include "net.h"
#include <stdlib.h>
#include <string.h>

enum { NI=24, NO=25, FIRST=NI+2, WORDS=1u<<18, TILE=64, LIMIT=90000 };
typedef struct { unsigned select,lo,hi; } Select;
typedef struct { uint64_t word[TILE]; } Block;
typedef struct {
    Select ops[LIMIT];
    unsigned used;
    Block work[LIMIT];
} PlaneWork;

static unsigned emit(PlaneWork *ctx, unsigned select,unsigned lo,unsigned hi)
{
    if (lo==hi) return lo;
    if (!lo && hi==1u) return select;
    require(ctx->used<LIMIT,"table capacity");
    ctx->ops[ctx->used]=(Select){select,lo,hi};
    return ctx->used++;
}
static unsigned compile_table(PlaneWork *ctx, unsigned k,uint64_t t,const unsigned *pins)
{
    unsigned half,lo,hi;
    uint64_t mask;
    if (!k) { require(t<=1u,"terminal"); return (unsigned)t; }
    half=1u<<(k-1u);
    mask=(UINT64_C(1)<<half)-1u;
    lo=compile_table(ctx, k-1u,t&mask,pins);
    hi=compile_table(ctx, k-1u,t>>half,pins);
    return emit(ctx, pins[k-1u],lo,hi);
}
static void load(PlaneWork *ctx, const char *file,unsigned *out,unsigned side)
{
    Network *net=side?majorities(file,NI,NO):blif(file);
    unsigned id[NODES]={0},i,j;
    char label[32];
    require(net->ni==NI && net->no==NO,"interface dimensions");
    for (i=0;i<NI;++i) {
        (void)snprintf(label,sizeof(label),side?"x%u":"a[%u]",i);
        require(!strcmp(net->s[net->pi[i]].name,label),"input name or order");
        id[net->pi[i]]=2u+i;
    }
    for (i=0;i<net->scheduled;++i) {
        unsigned p[6]={0};
        unsigned x=net->order[i];
        const Signal *s=&net->s[x];
        for (j=0;j<s->count;++j) p[j]=id[s->pin[j]];
        id[x]=compile_table(ctx, s->count,s->table,p);
    }
    for (i=0;i<NO;++i) {
        (void)snprintf(label,sizeof(label),side?"y%u":"sin[%u]",i);
        require(!strcmp(net->s[net->po[i]].name,label),"output name or order");
        out[i]=id[net->po[i]];
    }
    fprintf(stderr,"%u cells, %u levels, %u driven signals live\n",net->size,net->depth,net->used);
    free(net);
}
static void inputs(PlaneWork *ctx, unsigned start)
{
    unsigned j,k;
    for (j=0;j<NI;++j) {
        uint64_t pattern=0;
        if (j<6) {
            for (k=0;k<64;++k) pattern|=((uint64_t)((k>>j)&1u))<<k;
            for (k=0;k<TILE;++k) ctx->work[j+2u].word[k]=pattern;
        } else {
            for (k=0;k<TILE;++k)
                ctx->work[j+2u].word[k]=((start+k)>>(j-6u))&1u ? UINT64_MAX:UINT64_C(0);
        }
    }
}
static void run(PlaneWork *ctx)
{
    unsigned i,k;
    for (i=FIRST;i<ctx->used;++i) {
        const Select op=ctx->ops[i];
        const Block *s=&ctx->work[op.select], *x=&ctx->work[op.lo], *y=&ctx->work[op.hi];
        Block *out=&ctx->work[i];
        for (k=0;k<TILE;++k)
            out->word[k]=x->word[k] ^ (s->word[k] & (x->word[k] ^ y->word[k]));
    }
}
static void compare(PlaneWork *ctx, const unsigned *left,const unsigned *right,unsigned start)
{
    unsigned j,k;
    for (j=0;j<NO;++j) for (k=0;k<TILE;++k) {
        uint64_t w=ctx->work[left[j]].word[k]^ctx->work[right[j]].word[k];
        if (w!=0) {
            unsigned bit=0;
            while (!(w&1u)) { ++bit; w>>=1; }
            fprintf(stderr,"mismatch at input %u output %u\n",(start+k)*64u+bit,j);
            exit(1);
        }
    }
}
int main(int argc,char **argv)
{
    unsigned left[NO],right[NO],w;
    require(argc==3,"usage planes_cert original.blif candidate.v");
    PlaneWork *ctx=calloc(1,sizeof *ctx);
    require(ctx != NULL,"plane work allocation");
    ctx->used=FIRST;
    load(ctx, argv[1],left,0);
    load(ctx, argv[2],right,1);
    for(w=0;w<TILE;++w) ctx->work[1].word[w]=UINT64_MAX;
    for (w=0;w<WORDS;w+=TILE) {
        inputs(ctx, w);
        run(ctx);
        compare(ctx, left,right,w);
    }
    puts("ACCEPT 16777216 inputs 25 outputs 419430400 bits");
    free(ctx);
    return 0;
}
