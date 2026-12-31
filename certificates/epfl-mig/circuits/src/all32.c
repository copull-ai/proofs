/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
/* Enumerate 32-input Boolean networks after fixing the upper input bits. */
#include "net.h"
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

#ifndef TILE
#define TILE 64
#endif
#ifndef FREE
#define FREE 18
#endif
enum { CAP=2*NODES+64, GROUPS=1u<<(32-FREE), N=32 };
typedef struct { unsigned a,b,c; } Triple;
typedef struct { unsigned a,b,c,d,op; } Gate;
typedef struct { uint64_t lane[TILE]; } Vec;
typedef struct {
    Triple source[CAP],cut[CAP];
    Gate code[CAP];
    unsigned end,in[NODES],po[2][N],value[CAP],refs[CAP],loc[CAP],idle[CAP],out[2][N],nc;
    Vec mem[CAP];
} GroupWork;

static unsigned maj(Triple *ar,unsigned *n,unsigned a,unsigned b,unsigned c)
{
    if(a==b || a==c)return a;
    if(b==c)return b;
    if(a==(b^1u))return c;
    if(a==(c^1u))return b;
    if(b==(c^1u))return a;
    require(*n<CAP,"node count");
    ar[*n]=(Triple){a,b,c};
    return 2u*(*n)++;
}
static unsigned convert(GroupWork *ctx, const Signal *s)
{
    unsigned h=(unsigned)s->table, k=s->count,i,j,u=0;
    require(k<=3u,"arity");
    if(!k)return h;
    if(k==1u){
        if(!h || h==3u)return h&1u;
        return ctx->in[s->pin[0]]^(h&1u);
    }
    for(i=0;i<(1u<<k);++i){
        u=0;
        for(j=0;j<(1u<<k);++j){
            unsigned r=j^i;
            unsigned v=(r&1u)+((r>>1)&1u)+(r>>2);
            u|=(unsigned)(v>=2u)<<j;
        }
        if(u==h || (k==2 && (u^15u)==h)){
            unsigned a=ctx->in[s->pin[0]]^(i&1u),b=ctx->in[s->pin[1]]^((i>>1)&1u);
            unsigned c=k==2?0u:ctx->in[s->pin[2]]^(i>>2);
            return maj(ctx->source,&ctx->end,c,a,b)^(unsigned)(u!=h);
        }
    }
    require(0,"expected majority, conjunction or disjunction");return 0;
}
static void load(GroupWork *ctx, Network *g,unsigned side)
{
    unsigned i;
    char label[32];
    require(g->ni==N && g->no==N,"pin count");
    for(i=0;i<N;++i){
        (void)snprintf(label,sizeof label,side?"x%u":"a[%u]",i);
        require(!strcmp(g->s[g->pi[i]].name,label),"input name or order");
        ctx->in[g->pi[i]]=2u*(i+1u);
    }
    for(i=0;i<g->scheduled;++i){
        unsigned x=g->order[i];
        ctx->in[x]=convert(ctx, &g->s[x]);
    }
    for(i=0;i<N;++i){
        (void)snprintf(label,sizeof label,side?"y%u":"result[%u]",i);
        require(!strcmp(g->s[g->po[i]].name,label),"output name or order");
        ctx->po[side][i]=ctx->in[g->po[i]];
    }
    fprintf(stderr,"side=%u cells=%u depth=%u\n",side,g->size,g->depth);
    free(g);
}
static unsigned literal(GroupWork *ctx, unsigned x){return ctx->value[x>>1]^(x&1u);}
static void uses(GroupWork *ctx, Triple x){++ctx->refs[x.a>>1];++ctx->refs[x.b>>1];++ctx->refs[x.c>>1];}
static unsigned address(GroupWork *ctx, unsigned x){return 2u*ctx->loc[x>>1]+(x&1u);}
static void release_slot(GroupWork *ctx, unsigned x,unsigned *f)
{
    x>>=1;
    if(x>FREE && --ctx->refs[x]==0u)ctx->idle[(*f)++]=ctx->loc[x];
}
static void prepare(GroupWork *ctx, unsigned group)
{
    unsigned i,k,m=FREE+1u,n=m,top=0;
    for(i=0;i<=FREE;++i)ctx->value[i]=2u*i;
    for(;i<=N;++i)ctx->value[i]=(group>>(i-FREE-1u))&1u;
    for(i=N+1u;i<ctx->end;++i){
        Triple x=ctx->source[i];
        ctx->value[i]=maj(ctx->cut,&m,literal(ctx, x.a),literal(ctx, x.b),literal(ctx, x.c));
    }
    memset(ctx->refs,0,m*sizeof *ctx->refs);
    for(k=0;k<2;++k)for(i=0;i<N;++i)++ctx->refs[literal(ctx, ctx->po[k][i])>>1];
    for(i=m;i>FREE+1u;--i)if(ctx->refs[i-1u])uses(ctx, ctx->cut[i-1u]);
    ctx->nc=0;
    for(i=0;i<=FREE;++i)ctx->loc[i]=i;
    for(;i<m;++i)if(ctx->refs[i]){
        Triple x=ctx->cut[i];unsigned a=x.a,b=x.b,c=x.c;
        unsigned dst=top?ctx->idle[--top]:n++;
        unsigned op;
        ctx->loc[i]=dst;
        if(b<2u){b=a;a=x.b;}else if(c<2u){c=a;a=x.c;}
        op=a<2u?((a<<2)|((b&1u)<<1)|(c&1u)):(8u|((a&1u)<<2)|((b&1u)<<1)|(c&1u));
        ctx->code[ctx->nc++]=(Gate){ctx->loc[a>>1],ctx->loc[b>>1],ctx->loc[c>>1],dst,op};
        release_slot(ctx, a,&top);release_slot(ctx, b,&top);release_slot(ctx, c,&top);
    }
    for(k=0;k<2;++k)for(i=0;i<N;++i)ctx->out[k][i]=address(ctx, literal(ctx, ctx->po[k][i]));
}
#define RUN(ID,EXPR) case ID: for(k=0;k<TILE;++k){d[k]=(EXPR);} break
#define MAJ(X,Y,Z) (((X)&(Y))|(((X)^(Y))&(Z)))
static void run(GroupWork *ctx)
{
    unsigned i,k;
    for(i=0;i<ctx->nc;++i){
        const Gate *g=&ctx->code[i];
        const uint64_t *a=ctx->mem[g->a].lane,*b=ctx->mem[g->b].lane,*c=ctx->mem[g->c].lane;
        uint64_t *restrict d=ctx->mem[g->d].lane;
        switch(g->op){
        RUN(0,b[k]&c[k]);RUN(1,b[k]&~c[k]);RUN(2,~b[k]&c[k]);RUN(3,~(b[k]|c[k]));
        RUN(4,b[k]|c[k]);RUN(5,b[k]|~c[k]);RUN(6,~b[k]|c[k]);RUN(7,~(b[k]&c[k]));
        RUN(8,MAJ(a[k],b[k],c[k])); RUN(9,MAJ(a[k],b[k],~c[k]));
        RUN(10,MAJ(a[k],~b[k],c[k]));RUN(11,~MAJ(~a[k],b[k],c[k]));
        RUN(12,MAJ(~a[k],b[k],c[k]));RUN(13,~MAJ(a[k],~b[k],c[k]));
        RUN(14,~MAJ(a[k],b[k],~c[k]));RUN(15,~MAJ(a[k],b[k],c[k]));
        default:abort();
        }
    }
}
static void inputs(GroupWork *ctx, unsigned start)
{
    unsigned i,k;
    for(i=0;i<FREE;++i){
        if(i<6u){
            uint64_t mask=0;
            for(k=0;k<64u;++k)mask|=(uint64_t)((k>>i)&1u)<<k;
            for(k=0;k<TILE;++k)ctx->mem[i+1u].lane[k]=mask;
        }else for(k=0;k<TILE;++k)ctx->mem[i+1u].lane[k]=0u-(uint64_t)(((start+k)>>(i-6u))&1u);
    }
}
static void compare(GroupWork *ctx, unsigned start)
{
    unsigned i,k;
    for(i=0;i<N;++i){
        unsigned l=ctx->out[0][i],r=ctx->out[1][i];
        uint64_t mask=0u-(uint64_t)((l^r)&1u);
        for(k=0;k<TILE;++k){
            uint64_t x=ctx->mem[l>>1].lane[k]^ctx->mem[r>>1].lane[k]^mask;
            if(x){
                unsigned bit=0;
                while(!(x&1u)){x>>=1;++bit;}
                fprintf(stderr,"DIFFER x=%08x bit=%u\n",(start+k)*64u+bit,i);
                exit(EXIT_FAILURE);
            }
        }
    }
}
static unsigned group_id(const char *s)
{
    unsigned long z;char *last;
    require(*s>='0'&&*s<='9',"group number");z=strtoul(s,&last,10);
    require(!*last&&z<=GROUPS,"group range");return (unsigned)z;
}
int main(int argc,char **argv)
{
    unsigned g,k,lo,hi,span=1u<<(FREE-6);
    uint64_t work=0;
    require(argc==3 || argc==5,"original.blif candidate.v [begin end]");
    require(TILE>0 && span%TILE==0,"tile");
    lo=argc==3?0u:group_id(argv[3]);hi=argc==3?GROUPS:group_id(argv[4]);
    require(lo<hi,"empty interval");
    GroupWork *ctx=calloc(1,sizeof *ctx);
    require(ctx != NULL,"group work allocation");
    ctx->end=N+1u;
    load(ctx, blif(argv[1]),0);load(ctx, majorities(argv[2],N,N),1);
    for(g=lo;g<hi;++g){
        prepare(ctx, g);work+=ctx->nc;
        for(k=0;k<span;k+=TILE){
            inputs(ctx, k);
            run(ctx);
            compare(ctx, g*span+k);
        }
        if((g+1u)%512u==0u){fprintf(stderr,"through group %u\n",g+1u);}
    }
    printf("ACCEPT groups %u %u of %u inputs %" PRIu64 " outputs 32 cells %" PRIu64 "\n",
        lo,hi,GROUPS,(uint64_t)(hi-lo)<<FREE,work);
    free(ctx);
    return 0;
}
