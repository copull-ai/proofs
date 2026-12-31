/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi, https://copull.ai
 * https://github.com/copull-ai/proofs
 * Exhaustive CSS distance check with verified cyclic translations.
 * The input is n, period, number of syndrome and stabilizer rows, k,
 * then those rows, each given as its weight and its zero-based indices.
 * One final row specifies the claimed logical operator on this side.
 */
#include <stdio.h>
#include <ctype.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <inttypes.h>

#ifndef LIMBS
#define LIMBS 5
#endif
#define N 1024u
#define M (64u*LIMBS)
#define G 600u
#define QW (N/64u)
#define BIT(i) (UINT64_C(1)<<((i)&63u))
#define TEST(a,i) (((a)[(i)>>6]&BIT(i))!=0)
#define FLIP(a,i) ((a)[(i)>>6]^=BIT(i))
#define MAXCUT 64u
typedef uint64_t Word;
typedef struct { Word w[LIMBS]; } Mask;
typedef struct { unsigned m; unsigned q[8]; } Row;
typedef struct { unsigned m, row[8]; unsigned char bit[8]; } Col;
typedef struct {
    unsigned n,p,h,g,k;
    Row H[M],B[G];
    Col ht[N],bt[N];
    Word rref[N][QW];
    Mask toggle[N], around[M][2][16];
    unsigned short path[MAXCUT+1],trail[N];
    unsigned char loads[N],blocked[N],avail[M],used[G],earliest[G],limit[G];
    unsigned position[N],order[N], top, strategy;
    uint64_t nodes,hits,leaves,bound,visited[MAXCUT+1];
    unsigned maxdeg, debit[N];
    uint64_t round[N];
} Code;
static void check(int ok,const char *s)
{
    if (!ok) { fprintf(stderr,"invalid %s\n",s); exit(2); }
}
static unsigned size64(Word x)
{
#if defined(__GNUC__) && !defined(PORTABLE)
    return (unsigned)__builtin_popcountll(x);
#else
    unsigned a=0;
    while (x) { x&=x-1u; ++a; }
    return a;
#endif
}
static unsigned low(Word x)
{
#if defined(__GNUC__) && !defined(PORTABLE)
    return (unsigned)__builtin_ctzll(x);
#else
    return size64((x&(UINT64_C(0)-x))-1u);
#endif
}
static unsigned decimal(const char *s)
{
    unsigned v=0;
    check(*s!='\0',"empty decimal");
    for (;*s;s++) {
        unsigned digit=(unsigned)(*s-'0');
        check(digit<10u && v<=(UINT_MAX-digit)/10u,"decimal");
        v=v*10u+digit;
    }
    return v;
}
static unsigned read_nat(void)
{
    char field[24];
    unsigned n=0;
    int a;
    do a=getchar(); while (isspace(a));
    while (a!=EOF && !isspace(a)) {
        check(n+1u<sizeof(field) && a>='0' && a<='9',"integer token");
        field[n++]=(char)a;
        a=getchar();
    }
    field[n]='\0';
    return decimal(field);
}
static void read_rows(Row *rows, Col *cols, unsigned m, unsigned n, unsigned p)
{
    unsigned i,j,u,v,q,w;
    for (i=0;i<m;i++) {
        w=read_nat();
        check(w>0u && w<=8u,"row size");
        rows[i].m=w;
        for (j=0;j<w;j++) {
            q=read_nat(); check(q<n,"qubit");
            for (u=0;u<j;u++) check(rows[i].q[u]!=q,"duplicate qubit");
            rows[i].q[j]=q;
            v=cols[q].m++;
            check(v<8u,"degree");
            cols[q].row[v]=i; cols[q].bit[v]=(unsigned char)(1u<<j);
        }
    }
    for (i=0;i<m;i++) {
        unsigned next=i-i%p+(i+1u)%p;
        check(next<m && rows[i].m==rows[next].m,"next shift");
        for (j=0;j<rows[i].m;j++) {
            q=rows[i].q[j]; q=q-q%p+(q+1u)%p;
            for (v=0;v<rows[next].m;v++) if (rows[next].q[v]==q) break;
            check(v<rows[next].m,"translation");
        }
    }
}
static unsigned reduce(Code *c,Word *v,int add)
{
    unsigned i,j;
    for (i=0;i<c->n;i++) if (TEST(v,i)) {
        const Word *r=c->rref[i];
        if (!TEST(r,i)) {
            if (add) for (j=0;j<QW;j++) c->rref[i][j]=v[j];
            return 1u;
        }
        for (j=i>>6;j<QW;j++) v[j]^=r[j];
    }
    return 0u;
}
static unsigned rank_rows(Code *c,const Row *r,unsigned m)
{
    unsigned i,j,rank=0;
    memset(c->rref,0,sizeof(c->rref));
    for (i=0;i<m;i++) {
        Word v[QW]={0};
        for (j=0;j<r[i].m;j++) FLIP(v,r[i].q[j]);
        rank+=reduce(c,v,1);
    }
    return rank;
}
static void prepare(Code *c)
{
    unsigned i,j,q,rank,a,l,b;
    c->n=read_nat(); c->p=read_nat(); c->h=read_nat(); c->g=read_nat(); c->k=read_nat();
    check(c->n<=N && c->p && c->p<=c->n && !(c->n%c->p),"parameters");
    check(c->h && c->g && c->h<=M && c->g<=G && !(c->h%c->p) && !(c->g%c->p),"dimensions");
    read_rows(c->H,c->ht,c->h,c->n,c->p);
    read_rows(c->B,c->bt,c->g,c->n,c->p);
    rank=rank_rows(c,c->H,c->h);
    printf("syndrome rank %u",rank);
    i=rank_rows(c,c->B,c->g);
    printf(" stabilizer rank %u\n",i);
    rank+=i;
    check(rank<c->n && c->n-rank==c->k,"dimension");
    for (q=0;q<c->n;q++) {
        const Col *d=c->ht+q;
        for (i=0;i<d->m;i++) FLIP(c->toggle[q].w,d->row[i]);
        if (d->m>c->maxdeg) c->maxdeg=d->m;
    }
    for (i=0;i<c->h;i++) {
        c->avail[i]=(unsigned char)((1u<<c->H[i].m)-1u);
        for (j=0;j<c->H[i].m;j++) {
            q=c->H[i].q[j];
            for (b=0;b<16u;b++) if ((b>>(j&3u))&1u) {
                for (l=0;l<LIMBS;l++) c->around[i][j>>2][b].w[l]|=c->toggle[q].w[l];
            }
        }
    }
    for (i=0;i<c->g;i++) {
        Mask t={{0}};
        for (j=0;j<c->B[i].m;j++) for (l=0;l<LIMBS;l++) t.w[l]^=c->toggle[c->B[i].q[j]].w[l];
        for (l=0;l<LIMBS;l++) check(!t.w[l],"commutation");
    }
    /* Descending syndrome degree, or ascending by explicit request.
     * Within each block the first site precedes all shifts. */
    for (q=0;q<c->n;q+=c->p) {
        i=q;
        while (i) {
            unsigned prev=c->order[i-c->p];
            if (c->strategy&1u ? c->ht[prev].m<=c->ht[q].m : c->ht[prev].m>=c->ht[q].m) break;
            for (a=0;a<c->p;a++) c->order[i+a]=prev+a;
            i-=c->p;
        }
        for (a=0;a<c->p;a++) c->order[i+a]=q+a;
    }
    for (q=0;q<c->n;q++) c->position[c->order[q]]=q;
    for (i=0;i<c->g;i++) {
        unsigned pos=c->n;
        for (j=0;j<c->B[i].m;j++) {
            a=c->position[c->B[i].q[j]];
            if (a<pos) { pos=a; c->earliest[i]=(unsigned char)(1u<<j); }
        }
        c->limit[i]=(unsigned char)(c->B[i].m/2u);
    }
}
static void verify_upper(Code *c,unsigned cut)
{
    unsigned i,j,w=read_nat();
    Word op[QW]={0};
    Mask v={{0}};
    int a;
    check(w>cut && w<=c->n,"witness bound");
    for (i=0;i<w;i++) {
        unsigned q=read_nat();
        check(q<c->n && !TEST(op,q),"logical support");
        FLIP(op,q);
        for (j=0;j<LIMBS;j++) v.w[j]^=c->toggle[q].w[j];
    }
    do a=getchar(); while (isspace(a));
    check(a==EOF && !ferror(stdin),"trailing text");
    for (j=0;j<LIMBS;j++) check(!v.w[j],"logical syndrome");
    check(reduce(c,op,0)!=0u,"stabilizer membership");
    printf("nontrivial witness %u\n",w);
}
static void ban(Code *c,unsigned q)
{
    const Col *x=c->ht+q;
    unsigned i;
    c->trail[c->top++]=(unsigned short)q; c->blocked[q]=1;
    for (i=0;i<x->m;i++) c->avail[x->row[i]]^=x->bit[i];
}
static void undo(Code *c,unsigned mark)
{
    unsigned i;
    while (c->top>mark) {
        unsigned q=c->trail[--c->top];
        const Col *x=c->ht+q;
        c->blocked[q]=0;
        for (i=0;i<x->m;i++) c->avail[x->row[i]]^=x->bit[i];
    }
}
/* Select the lexicographically largest binary string among nontrivial
 * minimum-weight logicals, with earlier coordinates preferred. A selected
 * set containing more than half of a stabilizer can be improved by XOR.
 * At a tie it must contain the earliest coordinate in that stabilizer. */
static unsigned include(Code *c,unsigned q)
{
    const Col *x=c->bt+q;
    unsigned i;
    for (i=0;i<x->m;i++) {
        unsigned b=x->row[i],u=c->used[b]|x->bit[i],w=2u*size64(u);
        if (w>c->B[b].m || (w==c->B[b].m && !(u&c->earliest[b]))) {
            while (i) { --i; c->used[x->row[i]]^=x->bit[i]; }
            return 0u;
        }
        c->used[b]=(unsigned char)u;
    }
    return 1u;
}
static void exclude(Code *c,unsigned q)
{
    const Col *x=c->bt+q;
    unsigned i;
    for (i=0;i<x->m;i++) c->used[x->row[i]]^=x->bit[i];
}
/* Each unsatisfied check must be hit. Greedily pack checks having
 * pairwise disjoint sets of still available columns. A packing larger
 * than the remaining budget proves infeasibility. */
static unsigned pivot(const Code *c,Mask s,unsigned left)
{
    Mask todo=s;
    unsigned a,j,r,best=M,bestscore=65535u,k=0;
    for (a=0;a<LIMBS;a++) while (todo.w[a]) {
        unsigned links=0,avail,score;
        const Mask *x,*y;
        if (++k>left) return M;
        r=64u*a+low(todo.w[a]);
        avail=c->avail[r];
        if (!avail) return M;
        x=&c->around[r][0][avail&15u];
        y=&c->around[r][1][avail>>4];
        for (j=0;j<LIMBS;j++) {
            Word w=x->w[j]|y->w[j];
            links+=size64(w&s.w[j]);
            todo.w[j]&=~w;
        }
        score=(c->strategy&2u)? 64u*size64(avail)+links:16u*links+size64(avail);
        if (score<bestscore) { bestscore=score; best=r; }
    }
    return best;
}
/* A chosen column cannot waste more than the total remaining
 * slack in the packing inequalities. Return only eligible branches. */
static unsigned affordable(const Code *c,const unsigned *order,unsigned count,
                           unsigned cap,unsigned pick,unsigned *filter)
{
    unsigned stop=(c->strategy&32u)?count:1u;
    unsigned j,score=65535u;
    for (j=0;j<stop;j++) {
        unsigned r=stop==1u?pick:order[j],a=c->avail[r],g=0,bs=0,t;
        const Row *row=&c->H[r];
        while (a) {
            unsigned i=low(a),q=row->q[i];
            a&=a-1u;
            if (c->debit[q]>=cap) {
                g|=1u<<i;
                bs+=c->loads[q];
            }
        }
        if (!g) return M;
        t=64u*size64(g)+bs;
        if (t<score) { score=t; pick=r; *filter=g; }
    }
    return pick;
}
/* The integer price assigned to a defect is 840 divided by the largest
 * number of defects covered by one available column through that defect.
 * Summed over the defects hit by any column these prices total at most
 * 840. Every completion must pay all the prices. */
static unsigned dual(Code *c,Mask s,unsigned left,unsigned m,unsigned *filter)
{
    static const unsigned price[9]={0,840,420,280,210,168,140,120,105};
    unsigned j,score=65535u,pick=M,value=0,avg=price[c->maxdeg];
    unsigned long limit=840ul*left;
    unsigned order[M],cost[M],count=0;
    *filter=255u;
    for (j=0;j<LIMBS;j++) {
        Word u=s.w[j];
        while (u) {
            unsigned r=64u*j+low(u),freebits=c->avail[r],d=0,bs=0,trial;
            const Row *row=&c->H[r];
            u&=u-1u;
            if (!freebits) return M;
            {
                unsigned a=freebits;
                while (a) {
                    unsigned q=row->q[low(a)],h=c->loads[q];
                    if (h>d) d=h;
                    bs+=h;
                    a&=a-1u;
                }
                value+=price[d];
                if (c->strategy&16u) { order[count]=r; cost[count++]=price[d]; }
                --m;
                if ((unsigned long)value+(unsigned long)avg*m>limit) return M;
            }
            trial=(c->strategy&2u)?64u*size64(freebits)+bs:64u*d+2u*bs+size64(freebits);
            if (trial<score) { score=trial; pick=r; }
        }
    }
    if (count>left && (c->strategy&16u)) {
        for (j=0;j<count;j++) {
            unsigned r=order[j],a=c->avail[r];
            const Row *row=&c->H[r];
            while (a) {
                unsigned q=row->q[low(a)];a&=a-1u;
                if (c->round[q]!=c->nodes) { c->round[q]=c->nodes; c->debit[q]=0; }
                c->debit[q]+=cost[j];
            }
        }
        /* Increase a row price until one of its columns is tight. */
        for (j=0;j<count;j++) {
            unsigned r=order[j],a=c->avail[r],d=0;
            const Row *row=&c->H[r];
            while (a) {
                unsigned q=row->q[low(a)];a&=a-1u;
                if (c->debit[q]>d) d=c->debit[q];
            }
            if (d<840u) {
                value+=840u-d;
                if (value>limit) return M;
                a=c->avail[r];
                while (a) {
                    unsigned q=row->q[low(a)];a&=a-1u;
                    c->debit[q]+=840u-d;
                }
            }
        }
        if (value+840u>limit)
            return affordable(c,order,count,value+840u-(unsigned)limit,pick,filter);
    }
    return pick;
}
static void adjust(Code *c,Mask s,unsigned q,int inv)
{
    const Col *col=&c->ht[q];
    unsigned i,j;
    for (i=0;i<col->m;i++) {
        unsigned r=col->row[i];
        const Row *x=&c->H[r];
        int delta=TEST(s.w,r)?-inv:inv;
        for (j=0;j<x->m;j++) c->loads[x->q[j]]=(unsigned char)(c->loads[x->q[j]]+delta);
    }
}
static void restrict_choices(Code *c,unsigned q)
{
    const Col *col=&c->bt[q];
    unsigned i,j;
    for (i=0;i<col->m;i++) {
        unsigned r=col->row[i],u=c->used[r],d=size64(u);
        unsigned allow=0;
        if (d<c->limit[r]) {
            if (d+1u<c->limit[r] || (u&c->earliest[r]) || (c->B[r].m&1u)) continue;
            allow=c->earliest[r];
        }
        for (j=0;j<c->B[r].m;j++) {
            unsigned v=c->B[r].q[j];
            if (!c->blocked[v] && !((allow>>j)&1u)) ban(c,v);
        }
    }
}
static unsigned visit(Code *c,Mask s,unsigned level,unsigned left)
{
    unsigned m=0,r,a,i,q,filter,mark=c->top;
    check(c->nodes<UINT64_MAX,"nodes"); c->nodes++; c->visited[level]++;
    for (i=0;i<LIMBS;i++) m+=size64(s.w[i]);
    if (m==0u) {
        Word v[QW]={0};
        c->leaves++;
        for (i=0;i<level;i++) FLIP(v,c->path[i]);
        if (!reduce(c,v,0)) return 0u;
        c->hits++;
        printf("witness %u",level);
        for (i=0;i<level;i++) printf(" %u",(unsigned)c->path[i]);
        printf("\n");
        return 1u;
    }
    if (m>left*c->maxdeg) return 0u;
    r=dual(c,s,left,m,&filter);
    if (r!=M && (c->strategy&4u) && m>left && pivot(c,s,left)==M) r=M;
    if (r==M) { c->bound++; return 0u; }
    a=filter&c->avail[r];
    while (a) {
        Mask next;
        q=c->H[r].q[low(a)]; a&=a-1u;
        ban(c,q);
        if (!include(c,q)) continue;
        c->path[level]=(unsigned short)q;
        for (i=0;i<LIMBS;i++) next.w[i]=s.w[i]^c->toggle[q].w[i];
        {
            unsigned here=c->top;
            if (!(c->strategy&8u)) restrict_choices(c,q);
            adjust(c,s,q,1);
            if (visit(c,next,level+1u,left-1u)) return 1u;
            adjust(c,s,q,-1);
            undo(c,here);
        }
        exclude(c,q);
    }
    undo(c,mark);
    return 0u;
}
int main(int argc,char **argv)
{
    Code *c;
    unsigned i,j,cut,begin,end,hit=0;
    clock_t start=clock();
    if (argc<2 || argc>5) { fprintf(stderr,"usage: distance cutoff [order [first [end]]] < rows\n"); return 2; }
    c=calloc(1,sizeof(*c)); check(c!=NULL,"memory allocation");
    cut=decimal(argv[1]); check(cut>=1 && cut<=MAXCUT,"cutoff");
    c->strategy=argc>2?decimal(argv[2]):0u;
    check(c->strategy<64u,"order");
    prepare(c);
    verify_upper(c,cut);
    begin=argc>3?decimal(argv[3]):0u;
    end=argc>4?decimal(argv[4]):c->n/c->p;
    check(begin<end && end<=c->n/c->p,"slice");
    printf("code %u %u period %u limit %u order %u slice %u %u\n",c->n,c->k,c->p,cut,c->strategy,begin,end);
    for (i=0;i<end;i++) {
        unsigned q=c->order[i*c->p];
        uint64_t before=c->nodes;
        if (i>=begin) {
            unsigned mark=c->top;
            ban(c,q);
            if (include(c,q)) {
                c->path[0]=(unsigned short)q;
                Mask empty={{0}};
                if (!(c->strategy&8u)) restrict_choices(c,q);
                adjust(c,empty,q,1);
                hit=visit(c,c->toggle[q],1u,cut-1u);
                adjust(c,empty,q,-1);
                if (hit) break;
                exclude(c,q);
            }
            undo(c,mark);
            printf("root %u block %u nodes %" PRIu64 " cpu %.3f\n",i,q/c->p,c->nodes-before,((double)clock()-(double)start)/CLOCKS_PER_SEC);
            fflush(stdout);
        }
        for (j=0;j<c->p;j++) ban(c,q+j);
    }
    printf("levels");
    for (i=1;i<=cut;i++) printf(" %" PRIu64,c->visited[i]);
    printf("\n%s nodes %" PRIu64 " zeros %" PRIu64 " packing_cuts %" PRIu64 " cpu %.3f\n",
           hit?"FOUND":(begin||end<c->n/c->p)?"SLICE":"EXHAUSTED",c->nodes,c->leaves,c->bound,((double)clock()-(double)start)/CLOCKS_PER_SEC);
    free(c);
    return hit?1:0;
}
