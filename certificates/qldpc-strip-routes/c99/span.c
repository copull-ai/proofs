/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Check both corrected one-site axes, the relation between the Pauli
 * commutation tests and the edges, and the span of 2k further tests.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <ctype.h>
enum { N=512, P=2*N, W=(P+63)/64 };
typedef struct { uint64_t word[W]; } Row;
typedef struct { unsigned left,right,tag; } Edge;
typedef struct {
    unsigned n,r,count,k;
    Edge edge[P];
    Row test[N+12],dual[N],base[P];
} Data;
static int number(unsigned limit,unsigned *v)
{
    int c;
    unsigned x=0;
    do { c=getchar(); } while (c!=EOF && isspace((unsigned char)c));
    if(c<'0' || c>'9')return 0;
    do {
        x=10*x+(unsigned)(c-'0');
        if(x>limit)return 0;
        c=getchar();
    } while (c>='0' && c<='9');
    if(c!=EOF && !isspace((unsigned char)c))return 0;
    *v=x;return 1;
}
static unsigned bit(const Row *r,unsigned j)
{
    return (unsigned)((r->word[j/64]>>(j%64)) & 1u);
}
static void put(Row *r,unsigned j)
{
    r->word[j/64]|=UINT64_C(1)<<(j%64);
}
static void add(Row *r,const Row *h)
{
    unsigned i;
    for(i=0;i<W;i++)r->word[i]^=h->word[i];
}
static int read_row(Row *r,unsigned n,unsigned want)
{
    unsigned len,j,prev=0;
    if(!number(n,&len) || (want && want!=len))return 0;
    for(j=0;j<len;j++){
        unsigned code,q;
        if(!number(4*n-1,&code) || !(code%4))return 0;
        q=code/4;
        if(j && prev>=q)return 0;
        prev=q;
        if(code&1)put(r,2*q);
        if(code&2)put(r,2*q+1);
    }
    return 1;
}
static int parse(Data *a)
{
    unsigned j;
    int c;
    if(!number(N,&a->n) || a->n<4)return 0;
    if(!number(12,&a->k) || a->k==0 || 4*a->k>a->n)return 0;
    a->r=a->n-a->k;
    for(j=0;j<a->r;j++)if(!read_row(&a->test[j],a->n,4))return 0;
    for(j=0;j<a->r;j++)if(!read_row(&a->dual[j],a->n,0))return 0;
    for(j=0;j<2*a->n;j++){
        Edge *e=&a->edge[j];
        unsigned b;
        if(!number(a->r,&e->left) || !number(a->r,&e->right) ||
           e->left>=e->right || !number((1u<<(2*a->k))-1,&e->tag))return 0;
        for(b=0;b<2*a->k;b++)if((e->tag>>b)&1)put(&a->test[a->r+b],j^1u);
    }
    do { c=getchar(); } while (c!=EOF && isspace((unsigned char)c));
    return c==EOF && !ferror(stdin);
}
static unsigned sign(const Row *x,const Row *y)
{
    unsigned j;
    uint64_t acc=0;
    const uint64_t lo=UINT64_C(0x5555555555555555);
    for(j=0;j<W;j++){
        uint64_t z=y->word[j];
        acc^=x->word[j]&(((z&lo)<<1)|((z>>1)&lo));
    }
    acc^=acc>>32;acc^=acc>>16;acc^=acc>>8;
    acc^=acc>>4;acc^=acc>>2;acc^=acc>>1;
    return (unsigned)(acc&1u);
}
static int pairing(const Data *a)
{
    unsigned i,j;
    for(i=0;i<a->r;i++){
        for(j=0;j<2*a->n;j++){
            Edge e=a->edge[j];
            if(bit(a->test+i,j^1u)!=(unsigned)(i==e.left || i==e.right))return 0;
        }
        for(j=0;j<a->r;j++)if(sign(a->test+i,a->dual+j)!=(unsigned)(i==j))return 0;
        for(j=0;j<a->n+a->k;j++)if(sign(a->test+i,a->test+j))return 0;
    }
    return 1;
}
/* Highest pivot first. Return the first missing pivot or P for zero. */
static unsigned reduce(const Data *a,Row *w)
{
    unsigned j=2*a->n;
    while(j){
        --j;
        if(!bit(w,j))continue;
        if(!bit(&a->base[j],j))return j;
        add(w,&a->base[j]);
    }
    return P;
}
static int covers(Data *a)
{
    unsigned i;
    for(i=0;i<a->n+a->k;i++){
        Row w=a->test[i];
        unsigned p=reduce(a,&w);
        if(p==P)return 0;
        a->base[p]=w;
    }
    for(i=0;i<2*a->n;i++){
        Row w={{0}};
        Edge e=a->edge[i];
        put(&w,i);
        add(&w,&a->dual[e.left]);
        if(e.right<a->r)add(&w,&a->dual[e.right]);
        if(reduce(a,&w)!=P)return 0;
        a->count++;
    }
    return a->count==2*a->n;
}
int main(void)
{
    Data *a=calloc(1,sizeof *a);
    int status=0;
    if(!a)return 1;
    if(!parse(a))status=2;
    else if(!pairing(a))status=3;
    else if(!covers(a))status=4;
    else printf("%u %u %u %u\n",a->n,a->r,a->n+a->k,a->count);
    free(a);
    return status;
}
