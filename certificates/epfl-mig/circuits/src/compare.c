/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

enum { CAP=2*NODES+2*PORTS+3, BUCKETS=1048576 };
typedef struct {
    uint64_t table;
    unsigned count,pin[6],live,id;
} Lut;
typedef struct {FILE *out;unsigned count;} Writer;
typedef struct {
    Lut gates[CAP];
    unsigned index_table[BUCKETS],one,stop;
    int pins[NODES],roots[PORTS];
} FormulaWork;
static unsigned magnitude(int x){return (unsigned)(x<0?-x:x);}
static uint64_t full(unsigned k){return UINT64_MAX>>(64u-(1u<<k));}
static unsigned bit(uint64_t table,unsigned i){return (unsigned)((table>>i)&1u);}

static int intern(FormulaWork *ctx, const unsigned *p,unsigned k,uint64_t t)
{
    unsigned h=(unsigned)(t^(t>>32)),j;
    for(j=0;j<k;++j)h=h*263u+p[j];
    h%=BUCKETS;
    while(ctx->index_table[h]){
        unsigned id=ctx->index_table[h];
        const Lut *g=&ctx->gates[id];
        if(g->count==k && g->table==t && !memcmp(g->pin,p,k*sizeof *p))return (int)id;
        h=(h+1u)%BUCKETS;
    }
    require(ctx->stop<CAP,"joint circuit capacity");
    ctx->index_table[h]=ctx->stop;
    ctx->gates[ctx->stop].count=k;
    ctx->gates[ctx->stop].table=t;
    for(j=0;j<k;++j)ctx->gates[ctx->stop].pin[j]=p[j];
    return (int)ctx->stop++;
}

/* Recompute all local rows, fold constant and repeated inputs,
   drop inessential variables, and normalize output polarity. */
static int add(FormulaWork *ctx, unsigned n,const int *lit,uint64_t table)
{
    unsigned p[6],fan[6],k=0,d=0,i,j,addr;
    uint64_t t=0,reduced=0;
    for(i=0;i<n;++i){
        unsigned x=magnitude(lit[i]);
        require(x && x<ctx->stop,"nonpreceding signal");
        if(x==ctx->one)continue;
        for(j=0;j<k && p[j]<x;++j){}
        if(j==k || p[j]!=x){
            unsigned z=k++;
            while(z>j){p[z]=p[z-1u];--z;}
            p[j]=x;
        }
    }
    for(addr=0;addr<(1u<<k);++addr){
        unsigned row=0;
        for(i=0;i<n;++i){
            unsigned x=magnitude(lit[i]),v=1;
            if(x!=ctx->one){
                for(j=0;j<k && p[j]!=x;++j){}
                require(j<k,"fanin map");
                v=(addr>>j)&1u;
            }
            row|=(v^(unsigned)(lit[i]<0))<<i;
        }
        t|=(uint64_t)bit(table,row)<<addr;
    }
    for(i=0;i<k;++i){
        unsigned b=1u<<i;
        for(addr=0;addr<(1u<<k);++addr)if(bit(t,addr)!=bit(t,addr^b))break;
        if(addr<(1u<<k))fan[d++]=p[i];
    }
    for(addr=0;addr<(1u<<k);++addr){
        unsigned row=0;
        for(i=0,j=0;i<k && j<d;++i)if(p[i]==fan[j]){
            row|=((addr>>i)&1u)<<j;++j;
        }
        require(j==d,"support map");
        if(bit(t,addr))reduced|=UINT64_C(1)<<row;
    }
    for(addr=0;addr<(1u<<k);++addr){
        unsigned row=0;
        for(i=0,j=0;i<k && j<d;++i)if(p[i]==fan[j]){
            row|=((addr>>i)&1u)<<j;++j;
        }
        require(bit(reduced,row)==bit(t,addr),"inessential input check");
    }
    if(!d)return reduced?(int)ctx->one:-(int)ctx->one;
    if(d==1){require(reduced==1 || reduced==2,"projection");return reduced==2?(int)fan[0]:-(int)fan[0];}
    if(reduced&1u)return -intern(ctx, fan,d,reduced^full(d));
    return intern(ctx, fan,d,reduced);
}
static void load(FormulaWork *ctx, const Network *n,int *out)
{
    unsigned i,j;
    memset(ctx->pins,0,sizeof ctx->pins);
    for(i=0;i<n->ni;++i)ctx->pins[n->pi[i]]=(int)(i+1u);
    for(i=0;i<n->scheduled;++i){
        unsigned v=n->order[i];
        const Signal *s=&n->s[v];
        int args[6]={0};
        for(j=0;j<s->count;++j)args[j]=ctx->pins[s->pin[j]];
        ctx->pins[v]=add(ctx, s->count,args,s->table);
    }
    for(i=0;i<n->no;++i)out[i]=ctx->pins[n->po[i]];
}
static unsigned mark(FormulaWork *ctx, unsigned n)
{
    unsigned i=ctx->stop,j,vars=ctx->one;
    while(i>ctx->one+1u){
        Lut *g=&ctx->gates[--i];
        if(g->live)for(j=0;j<g->count;++j)ctx->gates[g->pin[j]].live=1;
    }
    for(i=1;i<=ctx->one;++i)ctx->gates[i].id=i;
    for(i=ctx->one+1u;i<ctx->stop;++i)if(ctx->gates[i].live)ctx->gates[i].id=++vars;
    for(i=0;i<n;++i){
        unsigned v=ctx->gates[magnitude(ctx->roots[i])].id;
        require(v && v<=vars,"unbound output");
        ctx->roots[i]=ctx->roots[i]<0?-(int)v:(int)v;
    }
    return vars;
}
static void emit(Writer *w,int x){
    if(!x)++w->count;
    if(w->out)fprintf(w->out,"%d%c",x,x?' ':'\n');
}
static void cover(FormulaWork *ctx, Writer *w,const Lut *g)
{
    unsigned phase,i,j;
    for(phase=0;phase<=1;++phase){
        uint64_t fn=phase?g->table:g->table^full(g->count);
        uint64_t left=fn;
        while(left){
            unsigned addr=0,keep=(1u<<g->count)-1u;
            uint64_t mask,verify=0;
            while(!bit(left,addr))++addr;
            mask=UINT64_C(1)<<addr;
            for(i=0;i<g->count;++i){
                unsigned step=1u<<i;
                uint64_t bigger=mask|((addr&step)?mask>>step:mask<<step);
                if(!(bigger&~fn)){keep^=step;mask=bigger;}
            }
            for(j=0;j<(1u<<g->count);++j)if(!((j^addr)&keep))verify|=UINT64_C(1)<<j;
            require(verify==mask && !(mask&~fn) && (mask&left),"cube soundness");
            for(i=0;i<g->count;++i)if(keep&(1u<<i)){
                int id=(int)ctx->gates[g->pin[i]].id;
                require(id>0,"support id");
                emit(w,(addr&(1u<<i))?-id:id);
            }
            emit(w,phase?(int)g->id:-(int)g->id);
            emit(w,0);
            left&=~mask;
        }
    }
}
static int cmp(const void *a,const void *b){
    int x=*(const int *)a,y=*(const int *)b;
    return (x>y)-(x<y);
}
static void formula(FormulaWork *ctx, Writer *w,unsigned n)
{
    unsigned i,terms=0;
    emit(w,(int)ctx->one);emit(w,0);
    for(i=ctx->one+1u;i<ctx->stop;++i)if(ctx->gates[i].live)cover(ctx, w,&ctx->gates[i]);
    for(i=0;i<n;++i)if(ctx->roots[i]!=-(int)ctx->one && (!i || ctx->roots[i]!=ctx->roots[i-1u])){
        emit(w,ctx->roots[i]);++terms;
    }
    if(!terms)emit(w,-(int)ctx->one);
    emit(w,0);
}

int main(int argc,char **argv)
{
    Network *a,*b;
    int x[PORTS],y[PORTS],mig;
    unsigned i,vars,clauses;
    Writer w={NULL,0};
    require(argc==5,"usage compare blif|mig source.blif candidate output.cnf");
    mig=!strcmp(argv[1],"mig");
    require(mig || !strcmp(argv[1],"blif"),"candidate format");
    FormulaWork *ctx=calloc(1,sizeof *ctx);
    require(ctx != NULL,"formula work allocation");
    a=blif(argv[2]);
    b=mig?majorities(argv[3],a->ni,a->no):blif(argv[3]);
    require(a->ni==b->ni && a->no==b->no,"interface dimensions");
    if(!mig){
        for(i=0;i<a->ni;++i)require(!strcmp(a->s[a->pi[i]].name,b->s[b->pi[i]].name),"PI order");
        for(i=0;i<a->no;++i)require(!strcmp(a->s[a->po[i]].name,b->s[b->po[i]].name),"PO order");
    }
    ctx->one=a->ni+1u;ctx->stop=ctx->one+1u;
    load(ctx, a,x);load(ctx, b,y);
    for(i=0;i<a->no;++i){
        int args[2]={x[i],y[i]};
        ctx->roots[i]=add(ctx, 2,args,6);ctx->gates[magnitude(ctx->roots[i])].live=1;
    }
    vars=mark(ctx, a->no);
    qsort(ctx->roots,a->no,sizeof *ctx->roots,cmp);
    formula(ctx, &w,a->no);clauses=w.count;
    w.count=0;w.out=fopen(argv[4],"wb");require(w.out!=NULL,"write CNF");
    fprintf(w.out,"p cnf %u %u\n",vars,clauses);
    formula(ctx, &w,a->no);
    require(!ferror(w.out) && !fclose(w.out) && w.count==clauses,"CNF write");
    printf("inputs %u outputs %u cells %u levels %u variables %u clauses %u\n",
           a->ni,a->no,b->size,b->depth,vars,clauses);
    free(b);free(a);
    free(ctx);
    return 0;
}
