/* SPDX-License-Identifier: MIT */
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
static Node bdd[N]={{64,0,0},{64,1,1}};
static unsigned used=2,index7[H],negative[N],memo[LIMIT][16];
static unsigned terms,states,maximum,groups;
static Cache memo2[H];
static Term pool[CAP];
static State states7[2][S],scratch;

static unsigned make(unsigned q,unsigned l,unsigned h)
{
    unsigned t;
    if (l==h) return l;
    require(q<bdd[l].q && q<bdd[h].q,"variable order");
    t=(l*12347u+h*173u+q)%H;
    while (index7[t]!=0) {
        Node a=bdd[index7[t]];
        if (a.q==q && a.l==l && a.h==h) return index7[t];
        t=(t+1u)%H;
    }
    require(used<N,"decision diagram capacity");
    index7[t]=used;
    bdd[used]=(Node){q,l,h};
    return used++;
}
static unsigned flip(unsigned x)
{
    if (x<2u) return x^1u;
    if (!negative[x]) {
        unsigned l=flip(bdd[x].l);
        unsigned h=flip(bdd[x].h);
        negative[x]=make(bdd[x].q,l,h);
    }
    return negative[x];
}
static unsigned branch(unsigned x,unsigned q,unsigned which)
{
    require(q<=bdd[x].q,"variable revisited");
    return q==bdd[x].q?(which?bdd[x].h:bdd[x].l):x;
}
static unsigned meet(unsigned x,unsigned y)
{
    unsigned t,i,q,l,h,k;
    if (!x || !y) return 0;
    if (x==1u) return y;
    if (y==1u || x==y) return x;
    if (x>y) { k=x; x=y; y=k; }
    t=(x*173u+y*47u)%H;
    for (i=0;i<8u;++i) {
        const Cache c=memo2[(t+i)%H];
        if (c.x==x && c.y==y) return c.v;
        if (!c.x) break;
    }
    q=bdd[x].q<bdd[y].q?bdd[x].q:bdd[y].q;
    l=meet(branch(x,q,0),branch(y,q,0));
    h=meet(branch(x,q,1),branch(y,q,1));
    k=make(q,l,h);
    memo2[(t+i)%H]=(Cache){x,y,k};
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
static unsigned gate(const Audit *a,unsigned i,uint64_t arg)
{
    unsigned p,alpha,beta,x,y;
    const Gate *g=&a->gate[i];
    if (i<=64) return (unsigned)((g->support&arg)!=0);
    if (i<=128) return make(i-65u,0,1);
    p=project(arg,g->support);
    if (memo[i][p]) return memo[i][p]-1u;
    alpha=g->a; beta=g->b;
    x=gate(a,alpha>>1,arg);
    y=gate(a,beta>>1,arg);
    if (alpha&1u) x=flip(x);
    if (beta&1u) y=flip(y);
    memo[i][p]=1u+meet(x,y);
    return memo[i][p]-1u;
}
static void append(uint64_t mask,unsigned id,Word w)
{
    if (!id || !nonzero(w)) return;
    require(terms<CAP,"coefficient pool");
    pool[terms++]=(Term){mask,{id,w}};
}
static void expand(const Audit *a,unsigned i,Word w)
{
    uint64_t mask=a->gate[i].support,s=mask;
    (void)project(mask,mask);
    for (;;) {
        unsigned v=i?gate(a,i,s):1u;
        uint64_t extra=mask^s,u=extra;
        for (;;) {
            unsigned sign=0;
            uint64_t t=u;
            while (t) { sign^=1u; t&=t-1u; }
            append(s|u,v,sign?negate(w):w);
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
static void zeros(unsigned begin,unsigned end)
{
    State *x=states7[0],*y=states7[1];
    unsigned i,k,q,num=1;
    require(end-begin<=D,"cofactor list capacity");
    x->len=end-begin;
    for (i=begin;i<end;++i) x->p[i-begin]=pool[i].p;
    simplify(x);
    for (q=0;q<64 && num;++q) {
        unsigned count=0;
        State *old=x;
        states+=num;
        if (num>maximum) maximum=num;
        for (i=0;i<num;++i) for(k=0;k<2;++k) {
            unsigned j;
            scratch.len=x[i].len;
            for (j=0;j<scratch.len;++j) {
                Pair p=x[i].p[j];
                p.id=branch(p.id,q,k);
                scratch.p[j]=p;
            }
            simplify(&scratch);
            if (!scratch.len) continue;
            for (j=0;j<count;++j) if (same(&scratch,&y[j])) break;
            if (j==count) {
                require(count<S,"cofactor state capacity");
                memcpy(y[count].p,scratch.p,scratch.len*sizeof(Pair));
                y[count++].len=scratch.len;
            }
        }
        x=y;y=old;num=count;
    }
    require(!num,"nonzero polynomial residue");
}
void cofactor(const Audit *a)
{
    unsigned i,j,n=0;
    for (i=0;i<LIMIT;++i) if (nonzero(a->weight[i])) {
        expand(a,i,a->weight[i]);
        ++n;
    }
    for (i=0;i<64;++i) for(j=0;j<64;++j)
        append(UINT64_C(1)<<i,make(j,0,1),negate(power(i+j)));
    qsort(pool,terms,sizeof(Term),cmp_term);
    for (i=0;i<terms;i=j) {
        j=i+1u;
        while (j<terms && pool[i].mask==pool[j].mask) ++j;
        zeros(i,j);
        ++groups;
    }
    printf("residual %u groups %u nodes %u visits %u width %u\n",n,groups,used,states,maximum);
}
