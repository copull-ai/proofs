/* SPDX-License-Identifier: MIT */
#include "arithmetic.h"
#include <stdlib.h>
#include <string.h>

enum { ROWS=260000, TERMS=350000 };
typedef struct { uint64_t key; Word w; } Monomial;
typedef struct { Mask key; Word w; } Term;
static Monomial terms[ROWS];
static Term pool[TERMS];
static unsigned used,bad[38][4],tests,cells,exc,generated;
static uint64_t top;

static Word plus(Word x,Word y)
{
    uint64_t c=0;
    unsigned i;
    for(i=0;i<4;++i){
        uint64_t t=x.limb[i]+y.limb[i],a=t+c;
        c=(uint64_t)(t<x.limb[i] || a<t);
        x.limb[i]=a;
    }
    x.limb[3]&=top;
    return x;
}
static Word negate(Word x)
{
    unsigned i;
    for(i=0;i<4;++i)x.limb[i]=~x.limb[i];
    return plus(x,(Word){{1,0,0,0}});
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
static Word mul(Word x,int v){
    Word z={{0}};
    unsigned k=(unsigned)(v<0?-v:v);
    while(k){
        if(k&1u)z=plus(z,x);
        x=plus(x,x);
        k>>=1;
    }
    return v<0?negate(z):z;
}
static Word read_factor(FILE *in){
    Word x={{0}};
    unsigned i;
    for(i=0;i<64;++i){
        int c=fgetc(in);
        unsigned j=3u-i/16u;
        require((c>='0'&&c<='9')||(c>='a'&&c<='f'),"factor");
        x.limb[j]=(x.limb[j]<<4)|(unsigned)(c<='9'?c-'0':c-'a'+10);
    }
    require(fgetc(in)=='\n' && nonzero(x) && !(x.limb[3]&~top),"factor range");
    return x;
}
static void difference(int *val,unsigned m){
    unsigned k,j;
    for(k=0;k<m;++k)
        for(j=0;j<(1u<<m);++j)
            if((j>>k)&1u)val[j]-=val[j^(1u<<k)];
}
static void cell(Piece *a,FILE *f,unsigned id)
{
    unsigned v[3],head=0,t=0,j,k,m;
    int val[8]={0};
    Word w;
    if(id<cells)head=number(f);
    for(j=0;j<3;++j)v[j]=number(f);
    m=v[2]?3u:2u;
    require(v[0]>0 && v[0]<v[1] && v[1]<a->limit &&
            (!v[2] || (v[1]<v[2] && v[2]<a->limit)),"cut indices");
    if(id<cells){
        require(head>a->ni && head<a->limit && head>v[m-1u],"cut root");
        for(j=0;j<(1u<<m);++j){
            row_start(a,v,m,j);
            val[j]=(int)read_lit(a,2u*head);
            ++tests;
        }
    }else{
        unsigned b=id-cells;
        t=number(f);require(b<38 && m==3 && t<8,"exception");
        for(k=0;k<3;++k)bad[b][k]=v[k];
        bad[b][3]=t;
        val[t]=1;
    }
    w=read_factor(f);
    if(head)a->weight[head]=plus(a->weight[head],negate(w));
    difference(val,m);
    for(j=0;j<(1u<<m);++j)if(val[j]){
        uint64_t key=0;
        for(k=0;k<m;++k)if((j>>k)&1u)key=(key<<20)|v[k];
        require(used<ROWS,"term capacity");
        terms[used++]=(Monomial){key,mul(w,val[j])};
    }
}
static int cmp(const void *p,const void *q)
{
    const Monomial *a=p,*b=q;
    return (a->key>b->key)-(a->key<b->key);
}
static void reduce(Piece *a)
{
    unsigned i=0;
    qsort(terms,used,sizeof(*terms),cmp);
    while (i<used) {
        uint64_t key=terms[i].key;
        Word s={{0}};
        do { s=plus(s,terms[i++].w); } while(i<used && terms[i].key==key);
        if (key<a->limit) a->weight[key]=plus(a->weight[key],s);
        else require(!nonzero(s),"internal nonlinear coefficient");
    }
}
static int lit(unsigned w)
{
    int x=(int)(w/2u);
    return w%2u?-x:x;
}
static void cnf(const Piece *a,FILE *f)
{
    unsigned i,j;
    fprintf(f,"p cnf %u %u\n",a->limit-1u+exc,3u*((a->limit-1u-a->ni)+exc)+1u);
    for (i=a->ni+1u;i<a->limit;++i) {
        int x=lit(a->gate[i].a),y=lit(a->gate[i].b);
        fprintf(f,"-%u %d 0\n-%u %d 0\n%u %d %d 0\n",i,x,i,y,i,-x,-y);
    }
    for (i=0;i<exc;++i)
        for (j=0;j<3;++j)
            fprintf(f,"-%u %s%u 0\n",i+a->limit,((bad[i][3]>>j)&1u)?"":"-",bad[i][j]);
    for (i=0;i<exc;++i) fprintf(f,"%u ",i+a->limit);
    fputs("0\n",f);
}
static void append(Mask key,Word w)
{
    require(generated<TERMS,"square term budget");
    pool[generated++]=(Term){key,w};
}
static int compare_mask(const void *p,const void *q)
{
    const Mask a=((const Term *)p)->key,b=((const Term *)q)->key;
    if(a.hi!=b.hi)return (a.hi>b.hi)?1:-1;
    return (a.lo>b.lo)-(a.lo<b.lo);
}
static Mask union_mask(Mask a,Mask b){return (Mask){a.lo|b.lo,a.hi|b.hi};}
static void square(Piece *a)
{
    unsigned i,j,k,rows=0,live=0;
    if(nonzero(a->weight[0]))append((Mask){0,0},a->weight[0]);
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
            append(z,mul(a->weight[i],val[j]));
        }
    }
    for(i=1;i<=128;++i){
        append(a->support[i],negate(power(2u*i-2u)));
        for(j=i+1u;j<=128;++j)
            append(union_mask(a->support[i],a->support[j]),negate(power(i+j-1u)));
    }
    qsort(pool,generated,sizeof(*pool),compare_mask);
    for(i=0;i<generated;){
        unsigned base=i;
        Word z={{0}};
        do{z=plus(z,pool[i++].w);}while(i<generated && !compare_mask(&pool[base],&pool[i]));
        require(!nonzero(z),"residual square coefficient");
    }
    printf("square 128 to 256, %u residual wires, %u rows, %u terms\n",live,rows,generated);
}

void balance(Piece *a,unsigned count,unsigned exceptions,FILE *in,const char *name)
{
    unsigned i;
    cells=count;exc=exceptions;used=tests=generated=0;
    require((a->no==256 && a->ni==128 && exc && exc<=38)||
            (a->no==254 && a->ni==508 && !exc),"equation dimensions");
    top=UINT64_MAX>>(256u-a->no);
    for(i=0;i<a->no;++i){
        unsigned w=a->output[i];
        Word z=power(i);
        if(w&1u){a->weight[0]=plus(a->weight[0],z);z=negate(z);}
        if(w>=2u)a->weight[w>>1]=plus(a->weight[w>>1],z);
    }
    for(i=0;i<cells+exc;++i)cell(a,in,i);
    reduce(a);
    printf("%u cuts, %u truth rows, %u excluded rows\n",cells,tests,exc);
    if(exc){
        FILE *cn;
        square(a);
        cn=fopen(name,"wb");
        require(cn!=NULL,"write CNF");cnf(a,cn);
        require(!ferror(cn) && fclose(cn)==0,"finish CNF");
    }else{
        for(i=1;i<=508;++i)a->weight[i]=plus(a->weight[i],negate(power((i-1u)%254u)));
        for(i=0;i<a->limit;++i)require(!nonzero(a->weight[i]),"residual sum coefficient");
        puts("addition modulo 2^254");
    }
}
