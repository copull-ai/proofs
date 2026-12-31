/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
/* Distinct Shannon nodes are interned only after a full key comparison. */
#include "arithmetic.h"
#include <stdlib.h>
#include <string.h>
enum { N=120000, H=262144, CAP=180000, D=8192, S=16 };
typedef struct { unsigned q,l,h; } Node;
typedef struct { unsigned x,y,v; } Cache;
typedef struct { unsigned id; Word w; } Pair;
typedef struct { uint64_t mask; Pair p; } Term;
typedef struct { unsigned len; Pair p[D]; } State;
typedef struct {
    Node bdd[N];
    unsigned used,index7[H],negative[N],memo[LIMIT][16];
    unsigned terms,states,maximum,groups;
    Cache memo2[H];
    Term pool[CAP];
    State states7[2][S],scratch;
} CofactorWork;

static unsigned make(CofactorWork *ctx, unsigned q,unsigned l,unsigned h)
{
    unsigned t;
    if (l==h) return l;
    require(q<ctx->bdd[l].q && q<ctx->bdd[h].q,"variable order");
    t=(l*12347u+h*173u+q)%H;
    while (ctx->index7[t]!=0) {
        Node a=ctx->bdd[ctx->index7[t]];
        if (a.q==q && a.l==l && a.h==h) return ctx->index7[t];
        t=(t+1u)%H;
    }
    require(ctx->used<N,"decision diagram capacity");
    ctx->index7[t]=ctx->used;
    ctx->bdd[ctx->used]=(Node){q,l,h};
    return ctx->used++;
}
static unsigned flip(CofactorWork *ctx, unsigned x)
{
    if (x<2u) return x^1u;
    if (!ctx->negative[x]) {
        unsigned l=flip(ctx, ctx->bdd[x].l);
        unsigned h=flip(ctx, ctx->bdd[x].h);
        ctx->negative[x]=make(ctx, ctx->bdd[x].q,l,h);
    }
    return ctx->negative[x];
}
static unsigned branch(CofactorWork *ctx, unsigned x,unsigned q,unsigned which)
{
    require(q<=ctx->bdd[x].q,"variable revisited");
    return q==ctx->bdd[x].q?(which?ctx->bdd[x].h:ctx->bdd[x].l):x;
}
static unsigned meet(CofactorWork *ctx, unsigned x,unsigned y)
{
    unsigned t,i,q,l,h,k;
    if (!x || !y) return 0;
    if (x==1u) return y;
    if (y==1u || x==y) return x;
    if (x>y) { k=x; x=y; y=k; }
    t=(x*173u+y*47u)%H;
    for (i=0;i<8u;++i) {
        const Cache c=ctx->memo2[(t+i)%H];
        if (c.x==x && c.y==y) return c.v;
        if (!c.x) break;
    }
    q=ctx->bdd[x].q<ctx->bdd[y].q?ctx->bdd[x].q:ctx->bdd[y].q;
    l=meet(ctx, branch(ctx, x,q,0),branch(ctx, y,q,0));
    h=meet(ctx, branch(ctx, x,q,1),branch(ctx, y,q,1));
    k=make(ctx, q,l,h);
    ctx->memo2[(t+i)%H]=(Cache){x,y,k};
    return k;
}
static unsigned project(uint64_t a,uint64_t m)
{
    unsigned j=0,p=0;
    while (m) {
        uint64_t low=m&(UINT64_C(0)-m);
        require(j<4,"first word support exceeds four");
        if (a&low) p|=1u<<j;
        ++j;
        m-=low;
    }
    return p;
}
static unsigned gate(CofactorWork *ctx, const Audit *a,unsigned i,uint64_t arg)
{
    unsigned p,alpha,beta,x,y;
    const Gate *g=&a->gate[i];
    if (i<=64) return (unsigned)((g->support&arg)!=0);
    if (i<=128) return make(ctx, i-65u,0,1);
    p=project(arg,g->support);
    if (ctx->memo[i][p]) return ctx->memo[i][p]-1u;
    alpha=g->a; beta=g->b;
    x=gate(ctx, a,alpha>>1,arg);
    y=gate(ctx, a,beta>>1,arg);
    if (alpha&1u) x=flip(ctx, x);
    if (beta&1u) y=flip(ctx, y);
    ctx->memo[i][p]=1u+meet(ctx, x,y);
    return ctx->memo[i][p]-1u;
}
static void append(CofactorWork *ctx, uint64_t mask,unsigned id,Word w)
{
    if (!id || !nonzero(w)) return;
    require(ctx->terms<CAP,"coefficient pool");
    ctx->pool[ctx->terms++]=(Term){mask,{id,w}};
}
static void expand(CofactorWork *ctx, const Audit *a,unsigned i,Word w)
{
    uint64_t mask=a->gate[i].support,s=mask;
    (void)project(mask,mask);
    for (;;) {
        unsigned v=i?gate(ctx, a,i,s):1u;
        uint64_t extra=mask^s,u=extra;
        for (;;) {
            unsigned sign=0;
            uint64_t t=u;
            while (t) { sign^=1u; t&=t-1u; }
            append(ctx, s|u,v,sign?negate(w):w);
            if (!u) break;
            u=(u-1u)&extra;
        }
        if (!s) break;
        s=(s-1u)&mask;
    }
}
static int cmp_term(const void *p,const void *q)
{
    const Term *a=p,*b=q;
    return (a->mask>b->mask)-(a->mask<b->mask);
}
static int cmp_pair(const void *p,const void *q)
{
    const Pair *a=p,*b=q;
    return (a->id>b->id)-(a->id<b->id);
}
static void simplify(State *s)
{
    unsigned n=0,i=0;
    qsort(s->p,s->len,sizeof(Pair),cmp_pair);
    while(i<s->len) {
        unsigned j=s->p[i].id;
        Word z={0,0};
        do { z=plus(z,s->p[i++].w); } while(i<s->len && s->p[i].id==j);
        if (j && nonzero(z)) s->p[n++]=(Pair){j,z};
    }
    s->len=n;
}
static int same(const State *a,const State *b)
{
    unsigned j;
    if (a->len!=b->len) return 0;
    for (j=0;j<a->len;++j) {
        const Pair x=a->p[j],y=b->p[j];
        if (x.id!=y.id || x.w.hi!=y.w.hi || x.w.lo!=y.w.lo) return 0;
    }
    return 1;
}
static void zeros(CofactorWork *ctx, unsigned begin,unsigned end)
{
    State *x=ctx->states7[0],*y=ctx->states7[1];
    unsigned i,k,q,num=1;
    require(end-begin<=D,"cofactor list capacity");
    x->len=end-begin;
    for (i=begin;i<end;++i) x->p[i-begin]=ctx->pool[i].p;
    simplify(x);
    for (q=0;q<64 && num;++q) {
        unsigned count=0;
        State *old=x;
        ctx->states+=num;
        if (num>ctx->maximum) ctx->maximum=num;
        for (i=0;i<num;++i) for(k=0;k<2;++k) {
            unsigned j;
            ctx->scratch.len=x[i].len;
            for (j=0;j<ctx->scratch.len;++j) {
                Pair p=x[i].p[j];
                p.id=branch(ctx, p.id,q,k);
                ctx->scratch.p[j]=p;
            }
            simplify(&ctx->scratch);
            if (!ctx->scratch.len) continue;
            for (j=0;j<count;++j) if (same(&ctx->scratch,&y[j])) break;
            if (j==count) {
                require(count<S,"cofactor state capacity");
                memcpy(y[count].p,ctx->scratch.p,ctx->scratch.len*sizeof(Pair));
                y[count++].len=ctx->scratch.len;
            }
        }
        x=y;y=old;num=count;
    }
    require(!num,"nonzero polynomial residue");
}
void cofactor(const Audit *a)
{
    CofactorWork *ctx=calloc(1,sizeof *ctx);
    require(ctx != NULL,"cofactor work allocation");
    ctx->bdd[0]=(Node){64,0,0};
    ctx->bdd[1]=(Node){64,1,1};
    ctx->used=2;
    unsigned i,j,n=0;
    for (i=0;i<LIMIT;++i) if (nonzero(a->weight[i])) {
        expand(ctx, a,i,a->weight[i]);
        ++n;
    }
    for (i=0;i<64;++i) for(j=0;j<64;++j)
        append(ctx, UINT64_C(1)<<i,make(ctx, j,0,1),negate(power(i+j)));
    qsort(ctx->pool,ctx->terms,sizeof(Term),cmp_term);
    for (i=0;i<ctx->terms;i=j) {
        j=i+1u;
        while (j<ctx->terms && ctx->pool[i].mask==ctx->pool[j].mask) ++j;
        zeros(ctx, i,j);
        ++ctx->groups;
    }
    printf("residual %u groups %u nodes %u visits %u width %u\n",n,ctx->groups,ctx->used,ctx->states,ctx->maximum);
    free(ctx);
}
