/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
#include "arithmetic.h"
#include <stdlib.h>
#include <string.h>

enum { ROWS=260000, TERMS=350000 };
typedef struct { uint64_t key; Word w; } Monomial;
typedef struct { Mask key; Word w; } Term;
typedef struct {
    Monomial terms[ROWS];
    Term pool[TERMS];
    unsigned used,bad[38][4],tests,cells,exc,generated;
    uint64_t top;
} EquationWork;

static Word plus(EquationWork *ctx, Word x,Word y)
{
    uint64_t c=0;
    unsigned i;
    for(i=0;i<4;++i){
        uint64_t t=x.limb[i]+y.limb[i],a=t+c;
        c=(uint64_t)(t<x.limb[i] || a<t);
        x.limb[i]=a;
    }
    x.limb[3]&=ctx->top;
    return x;
}
static Word negate(EquationWork *ctx, Word x)
{
    unsigned i;
    for(i=0;i<4;++i)x.limb[i]=~x.limb[i];
    return plus(ctx, x,(Word){{1,0,0,0}});
}
static int nonzero(Word x){
    return (x.limb[0]|x.limb[1]|x.limb[2]|x.limb[3])!=0;
}
static Word power(unsigned i){
    Word x={{0}};
    require(i<256,"coefficient power");
    x.limb[i/64u]=UINT64_C(1)<<(i%64u);
    return x;
}
static Word mul(EquationWork *ctx, Word x,int v){
    Word z={{0}};
    unsigned k=(unsigned)(v<0?-v:v);
    while(k){
        if(k&1u)z=plus(ctx, z,x);
        x=plus(ctx, x,x);
        k>>=1;
    }
    return v<0?negate(ctx, z):z;
}
static Word read_factor(EquationWork *ctx, FILE *in){
    Word x={{0}};
    unsigned i;
    for(i=0;i<64;++i){
        int c=fgetc(in);
        unsigned j=3u-i/16u;
        require((c>='0'&&c<='9')||(c>='a'&&c<='f'),"factor");
        x.limb[j]=(x.limb[j]<<4)|(unsigned)(c<='9'?c-'0':c-'a'+10);
    }
    require(fgetc(in)=='\n' && nonzero(x) && !(x.limb[3]&~ctx->top),"factor range");
    return x;
}
static void difference(int *val,unsigned m){
    unsigned k,j;
    for(k=0;k<m;++k)
        for(j=0;j<(1u<<m);++j)
            if((j>>k)&1u)val[j]-=val[j^(1u<<k)];
}
static void cell(EquationWork *ctx, Piece *a,FILE *f,unsigned id)
{
    unsigned v[3],head=0,t=0,j,k,m;
    int val[8]={0};
    Word w;
    if(id<ctx->cells)head=number(f);
    for(j=0;j<3;++j)v[j]=number(f);
    m=v[2]?3u:2u;
    require(v[0]>0 && v[0]<v[1] && v[1]<a->limit &&
            (!v[2] || (v[1]<v[2] && v[2]<a->limit)),"cut indices");
    if(id<ctx->cells){
        require(head>a->ni && head<a->limit && head>v[m-1u],"cut root");
        for(j=0;j<(1u<<m);++j){
            row_start(a,v,m,j);
            val[j]=(int)read_lit(a,2u*head);
            ++ctx->tests;
        }
    }else{
        unsigned b=id-ctx->cells;
        t=number(f);require(b<38 && m==3 && t<8,"exception");
        for(k=0;k<3;++k)ctx->bad[b][k]=v[k];
        ctx->bad[b][3]=t;
        val[t]=1;
    }
    w=read_factor(ctx, f);
    if(head)a->weight[head]=plus(ctx, a->weight[head],negate(ctx, w));
    difference(val,m);
    for(j=0;j<(1u<<m);++j)if(val[j]){
        uint64_t key=0;
        for(k=0;k<m;++k)if((j>>k)&1u)key=(key<<20)|v[k];
        require(ctx->used<ROWS,"term capacity");
        ctx->terms[ctx->used++]=(Monomial){key,mul(ctx, w,val[j])};
    }
}
static int cmp(const void *p,const void *q)
{
    const Monomial *a=p,*b=q;
    return (a->key>b->key)-(a->key<b->key);
}
static void reduce(EquationWork *ctx, Piece *a)
{
    unsigned i=0;
    qsort(ctx->terms,ctx->used,sizeof(*ctx->terms),cmp);
    while (i<ctx->used) {
        uint64_t key=ctx->terms[i].key;
        Word s={{0}};
        do { s=plus(ctx, s,ctx->terms[i++].w); } while(i<ctx->used && ctx->terms[i].key==key);
        if (key<a->limit) a->weight[key]=plus(ctx, a->weight[key],s);
        else require(!nonzero(s),"internal nonlinear coefficient");
    }
}
static int lit(unsigned w)
{
    int x=(int)(w/2u);
    return w%2u?-x:x;
}
static void cnf(EquationWork *ctx, const Piece *a,FILE *f)
{
    unsigned i,j;
    fprintf(f,"p cnf %u %u\n",a->limit-1u+ctx->exc,3u*((a->limit-1u-a->ni)+ctx->exc)+1u);
    for (i=a->ni+1u;i<a->limit;++i) {
        int x=lit(a->gate[i].a),y=lit(a->gate[i].b);
        fprintf(f,"-%u %d 0\n-%u %d 0\n%u %d %d 0\n",i,x,i,y,i,-x,-y);
    }
    for (i=0;i<ctx->exc;++i)
        for (j=0;j<3;++j)
            fprintf(f,"-%u %s%u 0\n",i+a->limit,((ctx->bad[i][3]>>j)&1u)?"":"-",ctx->bad[i][j]);
    for (i=0;i<ctx->exc;++i) fprintf(f,"%u ",i+a->limit);
    fputs("0\n",f);
}
static void append(EquationWork *ctx, Mask key,Word w)
{
    require(ctx->generated<TERMS,"square term budget");
    ctx->pool[ctx->generated++]=(Term){key,w};
}
static int compare_mask(const void *p,const void *q)
{
    const Mask a=((const Term *)p)->key,b=((const Term *)q)->key;
    if(a.hi!=b.hi)return (a.hi>b.hi)?1:-1;
    return (a.lo>b.lo)-(a.lo<b.lo);
}
static Mask union_mask(Mask a,Mask b){return (Mask){a.lo|b.lo,a.hi|b.hi};}
static void square(EquationWork *ctx, Piece *a)
{
    unsigned i,j,k,rows=0,live=0;
    if(nonzero(a->weight[0]))append(ctx, (Mask){0,0},a->weight[0]);
    for(i=1;i<a->limit;++i)if(nonzero(a->weight[i])){
        unsigned v[6],n=0;
        Mask m=a->support[i];
        int val[64]={0};
        ++live;
        for(j=1;j<=128;++j){
            Mask s=a->support[j];
            if((s.lo&m.lo)||(s.hi&m.hi)){
                require(n<6,"residual support");
                v[n++]=j;
            }
        }
        for(j=0;j<(1u<<n);++j){
            row_start(a,v,n,j);
            val[j]=(int)read_lit(a,2u*i);
            ++rows;
        }
        difference(val,n);
        for(j=0;j<(1u<<n);++j)if(val[j]){
            Mask z={0,0};
            for(k=0;k<n;++k)if((j>>k)&1u)z=union_mask(z,a->support[v[k]]);
            append(ctx, z,mul(ctx, a->weight[i],val[j]));
        }
    }
    for(i=1;i<=128;++i){
        append(ctx, a->support[i],negate(ctx, power(2u*i-2u)));
        for(j=i+1u;j<=128;++j)
            append(ctx, union_mask(a->support[i],a->support[j]),negate(ctx, power(i+j-1u)));
    }
    qsort(ctx->pool,ctx->generated,sizeof(*ctx->pool),compare_mask);
    for(i=0;i<ctx->generated;){
        unsigned base=i;
        Word z={{0}};
        do{z=plus(ctx, z,ctx->pool[i++].w);}while(i<ctx->generated && !compare_mask(&ctx->pool[base],&ctx->pool[i]));
        require(!nonzero(z),"residual square coefficient");
    }
    printf("square 128 to 256, %u residual wires, %u rows, %u terms\n",live,rows,ctx->generated);
}

void balance(Piece *a,unsigned count,unsigned exceptions,FILE *in,const char *name)
{
    unsigned i;
    EquationWork *ctx=calloc(1,sizeof *ctx);
    require(ctx != NULL,"equation work allocation");
    ctx->cells=count;
    ctx->exc=exceptions;
    require((a->no==256 && a->ni==128 && ctx->exc && ctx->exc<=38)||
            (a->no==254 && a->ni==508 && !ctx->exc),"equation dimensions");
    ctx->top=UINT64_MAX>>(256u-a->no);
    for(i=0;i<a->no;++i){
        unsigned w=a->output[i];
        Word z=power(i);
        if(w&1u){a->weight[0]=plus(ctx, a->weight[0],z);z=negate(ctx, z);}
        if(w>=2u)a->weight[w>>1]=plus(ctx, a->weight[w>>1],z);
    }
    for(i=0;i<ctx->cells+ctx->exc;++i)cell(ctx, a,in,i);
    reduce(ctx, a);
    printf("%u cuts, %u truth rows, %u excluded rows\n",ctx->cells,ctx->tests,ctx->exc);
    if(ctx->exc){
        FILE *cn;
        square(ctx, a);
        cn=fopen(name,"wb");
        require(cn!=NULL,"write CNF");cnf(ctx, a,cn);
        require(!ferror(cn) && fclose(cn)==0,"finish CNF");
    }else{
        for(i=1;i<=508;++i)a->weight[i]=plus(ctx, a->weight[i],negate(ctx, power((i-1u)%254u)));
        for(i=0;i<a->limit;++i)require(!nonzero(a->weight[i]),"residual sum coefficient");
        puts("addition modulo 2^254");
    }
    free(ctx);
}
