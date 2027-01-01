/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Exact minimum number of distinct sites in a nonzero tagged cycle.
 * The two transitions of a site share their price. A shortest counterexample
 * can be taken to be a simple cycle because a closed edge set decomposes
 * into simple cycles with total tag equal to the original tag.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
enum { N=1024, L=48, T=16, F=12, FAR=255 };
typedef struct {unsigned v,t,id;} Arc;
typedef struct {unsigned u,v,t;} Edge;
typedef struct {unsigned k;Arc e[F];} List;
typedef struct {unsigned char dist[N][N];} Dist;
typedef struct {
    Edge edges[2*N];
    List adj[N];
    unsigned n,goal,nv,first,excluded[2*N];
    unsigned trace[2*L+1],state[N],seen[N];
    uint64_t visits,closed,prune,roots;
    Dist lengths,cheap;
    unsigned char repeat[N];
    unsigned char outward[N][2*N];
    unsigned char tail[N][T];
    unsigned queue[N*T];
} Search;

static void distances(Search *s,unsigned root)
{
    unsigned h=0,size=0,i,j;
    memset(s->tail,FAR,sizeof(s->tail[0])*s->nv);
    for(i=1;i<T;++i){
        s->tail[root][i]=0;
        s->queue[size++]=T*root+i;
    }
    while(h<size){
        unsigned x=s->queue[h++],v=x/T,t=x%T;
        unsigned d=s->tail[v][t]+1;
        if(d>2*s->goal)continue;
        for(j=0;j<s->adj[v].k;j++){
            Arc a=s->adj[v].e[j];
            if(s->excluded[a.id] || s->tail[a.v][t^a.t]!=FAR)continue;
            s->tail[a.v][t^a.t]=(unsigned char)d;
            s->queue[size++]=T*a.v+(t^a.t);
        }
    }
}
static void metric(Search *s)
{
    unsigned r;
    memset(&s->lengths,FAR,sizeof s->lengths);
    for(r=0;r<s->nv;r++){
        unsigned h=0,size=1;
        unsigned char *p=s->lengths.dist[r];
        p[r]=0;s->queue[0]=r;
        while(h<size){
            unsigned u=s->queue[h++],j;
            for(j=0;j<s->adj[u].k;j++){
                unsigned v=s->adj[u].e[j].v;
                if(p[v]!=FAR || p[u]>=2*L)continue;
                p[v]=(unsigned char)(p[u]+1);
                s->queue[size++]=v;
            }
        }
    }
}
static unsigned smaller(unsigned x,unsigned y)
{
    return x<y?x:y;
}
/* Before the first occurrence of a second transition the sites are all
 * distinct. If a walk uses both transitions at q, take the earliest such
 * repetition in traversal order. The first occurrence is reached from the start,
 * traversed, then connected to its mate through edges on distinct sites.
 * Reversing the path gives a second bound from the other endpoint. */
static void singles(Search *s)
{
    unsigned v,e;
    for(v=0;v<s->nv;v++){
        unsigned lo=FAR;
        for(e=0;e<2*s->n;e++){
            Edge a=s->edges[e],b=s->edges[e^1];
            unsigned z=s->lengths.dist[v][a.u]+1u+smaller(s->lengths.dist[a.v][b.u],s->lengths.dist[a.v][b.v]);
            unsigned w=s->lengths.dist[v][a.v]+1u+smaller(s->lengths.dist[a.u][b.u],s->lengths.dist[a.u][b.v]);
            if(z<lo)lo=z;
            if(w<lo)lo=w;
        }
        s->repeat[v]=(unsigned char)lo;
    }
    for(v=0;v<s->nv;v++){
        unsigned u;
        for(u=0;u<s->nv;u++){
            unsigned r=s->repeat[v]>s->repeat[u]?s->repeat[v]:s->repeat[u];
            unsigned l=s->lengths.dist[v][u];
            unsigned x=smaller(l,r);
            s->cheap.dist[v][u]=(unsigned char)(x<(l+1)/2?(l+1)/2:x);
        }
        for(e=0;e<2*s->n;e++){
            unsigned a=s->edges[e].u,b=s->edges[e].v;
            s->outward[v][e^1]=(unsigned char)smaller(s->cheap.dist[v][a],s->cheap.dist[v][b]);
        }
    }
}
/* Every continuation by a simple path has at most two edges per new
 * site and at most one per open site. If it uses an open site, the parts
 * up to the first such use and after the last fit in the new budget.
 * A prefix with no affordable first use or no affordable last use receives
 * no credit for open sites anywhere. */
static int possible(Search *s,unsigned v,unsigned x,unsigned len,unsigned cost)
{
    unsigned i,budget=s->goal-cost,hi=2*s->goal-len;
    unsigned least=s->tail[v][x],slack,bill;
    unsigned lo=s->repeat[v]>s->repeat[s->first]?s->repeat[v]:s->repeat[s->first];
    unsigned front=FAR,back=FAR;
    if(least>hi)return 0;
    bill=smaller(least,lo);
    if(bill<(least+1)/2)bill=(least+1)/2;
    if(bill<=budget)return 1;
    slack=hi-least;
    for(i=0;i<len;i++){
        unsigned k=s->trace[i],a,b;
        Edge m;
        if(s->state[k/2]==3)continue;
        m=s->edges[k^1];
        a=m.u;b=m.v;
        if(s->excluded[k^1] || (s->seen[a] && a!=v && a!=s->first)
           || (s->seen[b] && b!=v && b!=s->first)
           || ((s->lengths.dist[v][a]+1u+s->lengths.dist[s->first][b]>hi)
             && (s->lengths.dist[v][b]+1u+s->lengths.dist[s->first][a]>hi))){
            if(!slack)return 0;
            --slack;--hi;
        }else{
            front=smaller(front,s->outward[v][k]);
            back=smaller(back,s->outward[s->first][k]);
        }
    }
    return front<=budget && back<=budget && bill<=hi-budget;
}
static int extend(Search *s,unsigned v,unsigned x,unsigned len,unsigned cost)
{
    unsigned i;
    const List *p=s->adj+v;
    ++s->visits;
    if(v==s->first){
        ++s->closed;
        if(!x)return 0;
        printf("hit %u %u %u",cost,len,x);
        for(i=0;i<len;i++)printf(" %u",s->trace[i]);
        puts("");
        return 1;
    }
    if(!possible(s,v,x,len,cost)){++s->prune;return 0;}
    s->seen[v]=1;
    for(i=0;i<p->k;++i){
        Arc a=p->e[i];
        unsigned z=a.id/2,old=s->state[z];
        unsigned val=cost+(!old);
        if(s->seen[a.v] || val>s->goal || s->excluded[a.id] || a.id==s->trace[len-1])continue;
        s->state[z]=old|(1u<<(a.id%2));
        s->trace[len]=a.id;
        if(extend(s,a.v,x^a.t,len+1,val))return 1;
        s->state[z]=old;
    }
    s->seen[v]=0;
    return 0;
}
static int traverse(Search *s)
{
    unsigned root;
    metric(s);
    singles(s);
    for(root=0;root<2*s->n;root++){
        Edge e=s->edges[root];
        if(!e.t)continue;
        ++s->roots;
        s->excluded[root]=1;
        if(s->repeat[e.u]<s->repeat[e.v]){
            unsigned tmp=e.u;
            e.u=e.v;e.v=tmp;
        }
        s->first=e.u;
        distances(s,s->first);
        s->state[root/2]=1u<<(root%2);
        s->trace[0]=root;
        if(extend(s,e.v,e.t,1,1))return 1;
        s->state[root/2]=0;
    }
    return 0;
}
static int read_graph(Search *s,int argc,char **argv)
{
    unsigned d,i;

    if(scanf("%u%u",&s->n,&d)!=2 || s->n<4 || s->n>N || !d || d>L)return 2;
    s->goal=d-1;
    if(argc==2 && !strcmp(argv[1],"hit"))s->goal=d;
    else if(argc!=1)return 2;
    s->nv=s->n-1;
    for(i=0;i<2*s->n;i++){
        unsigned a,b,t;
        if(scanf("%u%u%u",&a,&b,&t)!=3 || a==b || a>=s->nv || b>=s->nv || t>=T)return 2;
        if(s->adj[a].k>=F || s->adj[b].k>=F)return 2;
        s->edges[i]=(Edge){a,b,t};
        s->adj[a].e[s->adj[a].k++]=(Arc){b,t,i};
        s->adj[b].e[s->adj[b].k++]=(Arc){a,t,i};
    }
    return 0;
}
static void record(const Search *s,int yes)
{
    printf("n=%u bound=%u hit=%d roots=%"PRIu64" visits=%"PRIu64" closed=%"PRIu64" pruned=%"PRIu64"\n",
         s->n,s->goal,yes,s->roots,s->visits,s->closed,s->prune);
}

int main(int argc,char **argv)
{
    Search *s=calloc(1,sizeof *s);
    int status;
    if(!s)return 3;
    status=read_graph(s,argc,argv);
    if(!status){
        int result=traverse(s);
        record(s,result);
    }
    free(s);
    return status;
}
