/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Integer verification of a Pauli check matrix with a right inverse,
 * a pair of logical operators, and planar coordinates in millionths.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <ctype.h>

enum { CAP=512, DEN=1000000, LIM=33554431 };
typedef struct { unsigned char v[CAP]; unsigned w; } Word;
typedef struct { unsigned x,y; } Point;
typedef struct {
    unsigned n,k,d,r,site,sites[CAP][4],degree[CAP];
    Point p[CAP];
    Word h[CAP],dual[CAP],left,right;
    uint64_t sep,diam;
} Instance;

/* All external fields are nonnegative decimal integers less than 2^25. */
static int get_number(unsigned max, unsigned *out)
{
    int c;
    unsigned value=0;
    do { c=getchar(); } while (c!=EOF && isspace((unsigned char)c));
    if (c<'0' || c>'9') return 0;
    do {
        value=10u*value+(unsigned)(c-'0');
        if (value>max) return 0;
        c=getchar();
    } while (c>='0' && c<='9');
    if (c!=EOF && !isspace((unsigned char)c)) return 0;
    *out=value;
    return 1;
}

static int read_word(Word *w,unsigned n,unsigned *sites)
{
    unsigned i,u,prev=0;
    if (!get_number(n,&w->w) || !w->w || (sites && w->w!=4)) return 0;
    for (i=0;i<w->w;++i) {
        if (!get_number(4u*n-1u,&u) || !(u%4u)) return 0;
        if (i && u/4u<=prev) return 0;
        prev=u/4u;
        w->v[prev]=(unsigned char)(u%4u);
        if (sites) sites[i]=prev;
    }
    return 1;
}

static int parse(Instance *a)
{
    unsigned i;
    int c;
    if (!get_number(CAP,&a->n) || !get_number(CAP,&a->k)) return 0;
    if (!a->k || a->n<=a->k || !get_number(a->n,&a->d)) return 0;
    if (a->d<7 || !(a->d%2u) || 8u*a->n!=a->k*(3u*a->d*a->d+5u)) return 0;
    a->r=a->n-a->k;
    if (!get_number(a->n-1,&a->site)) return 0;
    for (i=0;i<a->n;++i)
        if (!get_number(LIM,&a->p[i].x) || !get_number(LIM,&a->p[i].y)) return 0;
    for (i=0;i<a->r;++i)
        if (!read_word(&a->h[i],a->n,a->sites[i])) return 0;
    for (i=0;i<a->r;++i)
        if (!read_word(&a->dual[i],a->n,NULL)) return 0;
    if (!read_word(&a->left,a->n,NULL) || !read_word(&a->right,a->n,NULL)) return 0;
    do { c=getchar(); } while (c!=EOF && isspace((unsigned char)c));
    return c==EOF && !ferror(stdin);
}

static uint64_t distance_sq(Point a,Point b)
{
    uint64_t x=(a.x<b.x)?b.x-a.x:a.x-b.x;
    uint64_t y=(a.y<b.y)?b.y-a.y:a.y-b.y;
    return x*x+y*y;
}

static int placement(Instance *a)
{
    unsigned i,j,l;
    a->sep=UINT64_MAX;
    for (i=0;i<a->n;++i) for (j=0;j<i;++j) {
        uint64_t d=distance_sq(a->p[i],a->p[j]);
        if (d<a->sep) a->sep=d;
    }
    for (i=0;i<a->r;++i) for (j=0;j<4;++j) {
        unsigned q=a->sites[i][j];
        ++a->degree[q];
        for (l=0;l<j;++l) {
            uint64_t d=distance_sq(a->p[q],a->p[a->sites[i][l]]);
            if (d>a->diam) a->diam=d;
        }
    }
    for (i=0;i<a->n;++i) if (a->degree[i]<3 || a->degree[i]>4) return 0;
    return a->sep>=UINT64_C(1)*DEN*DEN && a->diam<=UINT64_C(16)*DEN*DEN;
}

static unsigned sign_at(unsigned a,unsigned b)
{
    return (a&(b>>1)) ^ (b&(a>>1));
}

static unsigned sign_row(const Instance *a,unsigned i,const Word *w)
{
    unsigned j,p=0;
    for (j=0;j<4;++j) {
        unsigned q=a->sites[i][j];
        p^=sign_at(a->h[i].v[q],w->v[q]);
    }
    return p;
}

static int verify_pairings(const Instance *a)
{
    unsigned i,j,p=0;
    for (i=0;i<a->r;++i) {
        for (j=0;j<=i;++j) if (sign_row(a,i,&a->h[j])) return 0;
        for (j=0;j<a->r;++j)
            if (sign_row(a,i,&a->dual[j])!=(unsigned)(i==j)) return 0;
        if (sign_row(a,i,&a->left) || sign_row(a,i,&a->right)) return 0;
    }
    for (i=0;i<a->n;++i) p^=sign_at(a->left.v[i],a->right.v[i]);
    return a->left.w==a->d && p==1;
}

static int connected(const Instance *a)
{
    unsigned hits[CAP]={1},tail=1,queue[CAP]={0},i,j,l;
    for (i=0;i<tail;++i) for (j=0;j<a->r;++j) {
        if (!a->h[j].v[queue[i]]) continue;
        for (l=0;l<4;++l) {
            unsigned q=a->sites[j][l];
            if (!hits[q]) {
                hits[q]=1;
                queue[tail++]=q;
            }
        }
    }
    return tail==a->n;
}

static unsigned restricted_rank(const Instance *a,unsigned row)
{
    unsigned piv[8]={0},rank=0,i,j;
    for (i=0;i<a->r;++i) {
        unsigned v=0;
        for (j=0;j<4;++j) v=4*v+a->h[i].v[a->sites[row][j]];
        for (j=0;j<8;++j) {
            if (!(v&(1u<<j))) continue;
            if (piv[j]) v^=piv[j];
            else {
                piv[j]=v;
                ++rank;
                break;
            }
        }
    }
    return rank;
}

/* Rank seven forces a unique nonidentity commuting letter pattern on
 * each of these four-site supports. A CSS frame could use only two axes. */
static int three_axes(const Instance *a)
{
    unsigned i,axes=0;
    for (i=0;i<a->r;++i) {
        unsigned v=a->h[i].v[a->site];
        if (!v) continue;
        if (restricted_rank(a,i)!=7) return 0;
        axes|=1u<<v;
    }
    return axes==14;
}

int main(void)
{
    Instance *a=(Instance *)calloc(1,sizeof(Instance));
    int status=0;
    if (!a) return 1;
    if (!parse(a)) status=2;
    else if (!placement(a)) status=3;
    else if (!verify_pairings(a)) status=4;
    else if (!connected(a)) status=5;
    else if (!three_axes(a)) status=6;
    if (!status) {
        printf("OK n=%u k=%u d<=%u rank=%u min2=%" PRIu64 " max2=%" PRIu64 " site=%u\n",
               a->n,a->k,a->d,a->r,a->sep,a->diam,a->site);
    }
    free(a);
    return status;
}
