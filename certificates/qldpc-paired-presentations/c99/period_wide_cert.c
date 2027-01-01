/*
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi, "Copull"
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 * No patent rights are granted.
 *
 * Finite CSS distance certificate for small circulant templates.
 * Rebuild both binary spaces before searching. A bound on the number
 * of remaining positions uses disjoint sets of parity equations.
 */
#include <ctype.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if UINT_MAX < 4294967295U || CHAR_BIT != 8
#error "32-bit unsigned integers and eight-bit bytes required."
#endif

#ifndef CHECK_WORDS
#define CHECK_WORDS 5
#endif
#if CHECK_WORDS < 1 || CHECK_WORDS > 8
#error "Choose 1 to 8 groups of 64 checks."
#endif

enum { ROWS=CHECK_WORDS*64, BITS=1024, CLASSES=32, PERIOD=96, CUT=32,
       FULL=BITS/64, WORDS=ROWS/64, NONE=ROWS };
typedef uint64_t U;
typedef struct { U w[WORDS]; } Mask;
typedef struct { U w[FULL]; } Support;
typedef struct { uint16_t at[8]; unsigned len; } Row;
typedef struct { unsigned len; uint16_t check[4]; uint8_t bit[4]; } Column;
typedef struct {
    Row row[ROWS];
    Column col[BITS];
    Support basis[BITS];
    unsigned rank;
} Space;
typedef struct {
    unsigned period, n, blocks, m, k;
    Space x, z;
    unsigned order[CLASSES], priority[BITS], dual[BITS];
    Mask change[BITS], meet[ROWS][2][16];
    uint8_t free_at[ROWS], lead[ROWS], selected[ROWS], byte_size[256], slot[256];
    uint16_t trail[BITS], path[CUT+1];
    unsigned top, mode, found;
    uint64_t nodes, zero, pruned, tested[CUT+1];
} Code;

static void reject(const char *s)
{
    (void)fprintf(stderr,"rejected: %s\n",s);
    exit(2);
}

static unsigned option(const char *s, unsigned limit)
{
    unsigned v=0;
    if (!*s) reject("empty option");
    for (;*s;++s) {
        if (*s<'0' || *s>'9') reject("option syntax");
        v=v*10u+(unsigned)(*s-'0');
        if (v>limit) reject("option range");
    }
    return v;
}

static int first(void)
{
    int c;
    do { c=getchar(); } while (c!=EOF && isspace((unsigned char)c));
    if (ferror(stdin)) reject("input");
    return c;
}

static unsigned read_value(unsigned lo, unsigned hi)
{
    int c=first();
    unsigned v=0;
    if (c<'0'||c>'9') reject("decimal number");
    do {
        v=v*10u+(unsigned)(c-'0');
        if (v>hi) reject("upper limit");
        c=getchar();
    } while (c>='0'&&c<='9');
    if (c!=EOF && !isspace((unsigned char)c)) reject("separator");
    if (ferror(stdin)||v<lo) reject("lower limit");
    return v;
}

static inline unsigned count(U x)
{
    x-=((x>>1)&UINT64_C(0x5555555555555555));
    x=(x&UINT64_C(0x3333333333333333))+((x>>2)&UINT64_C(0x3333333333333333));
    x=(x+(x>>4))&UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (unsigned)((x*UINT64_C(0x0101010101010101))>>56);
}

static inline unsigned first_bit(U x)
{
    return count((x&(0u-x))-1u);
}

static inline U bit(unsigned i)
{
    return UINT64_C(1)<<(i&63u);
}

static inline void set_bit(U *v,unsigned i)
{
    v[i/64]|=bit(i);
}

static inline unsigned present(const U *v, unsigned i)
{
    return (v[i/64]&bit(i))!=0;
}

static unsigned insert(Space *s, Support a, int keep)
{
    unsigned i,j;
    for (i=0;i<FULL;++i) {
        while (a.w[i]) {
            unsigned q=64*i+first_bit(a.w[i]);
            Support *r=s->basis+q;
            if (!r->w[i]) {
                if (keep) *r=a;
                return 1;
            }
            for (j=i;j<FULL;++j) a.w[j]^=r->w[j];
        }
    }
    return 0;
}

static Support vector(const Row *r, const unsigned *perm)
{
    Support v={{0}};
    unsigned i;
    for (i=0;i<r->len;++i) set_bit(v.w,perm ? perm[r->at[i]] : r->at[i]);
    return v;
}

static void join(Space *s,unsigned r,unsigned q)
{
    Row *a=s->row+r;
    Column *b=s->col+q;
    if (a->len>=8 || b->len>=4) reject("incidence");
    b->check[b->len]=(uint16_t)r;
    b->bit[b->len++]=(uint8_t)(1u<<a->len);
    a->at[a->len++]=(uint16_t)q;
}

static void make(Code *c,Space *s)
{
    unsigned r,j,o,t,p=c->period;
    for (r=0;r<c->m;r+=p) {
        for (j=0;j<c->blocks;++j) {
            unsigned val=read_value(0,p);
            if (!val) continue;
            for (t=0;t<p;++t) join(s,r+t,j*p+(t+val-1u)%p);
        }
    }
    for (r=0;r<c->m;++r) {
        if (s->row[r].len<2) reject("short row");
        s->rank+=insert(s,vector(s->row+r,NULL),1);
    }
    for (o=0;o<c->n;++o) {
        if (!s->col[o].len) reject("isolated position");
    }
}

static void exchange(Code *c)
{
    unsigned i,j,o,p=c->period,t=read_value(0,p-1u);
    for (i=0;i<c->blocks;++i) {
        unsigned b=read_value(0,c->blocks-1u),d=read_value(0,p-1u);
        for (o=0;o<p;++o) c->dual[i*p+o]=b*p+(d+o*t)%p;
    }
    for (i=0;i<c->n;++i) {
        if (c->dual[c->dual[i]]!=i) reject("involution");
    }
    for (j=0;j<c->m;++j) {
        if (insert(&c->z,vector(c->x.row+j,c->dual),0)) reject("exchange X");
        if (insert(&c->x,vector(c->z.row+j,c->dual),0)) reject("exchange Z");
    }
}

static void orthogonal(Code *c)
{
    unsigned i,j,r,t;
    for (i=0;i<c->m;++i) {
        Support u=vector(c->x.row+i,NULL);
        for (j=0;j<c->m;++j) {
            const Row *z=c->z.row+j;
            unsigned n=0,a=0;
            for (t=0;t<z->len;++t) n+=present(u.w,z->at[t]);
            if (n&1u) reject("orthogonality");
            if (j<=i) continue;
            for (t=0;t<z->len;++t) {
                const Row *other=c->z.row+i;
                for (r=0;r<other->len;++r) a+=(other->at[r]==z->at[t]);
            }
            if (a>1) reject("two common incidences");
        }
    }
}

static unsigned witness(Code *c, Space *s, const Space *other)
{
    unsigned n=read_value(1,c->n),r,i;
    Support u={{0}};
    for (i=0;i<n;++i) {
        unsigned q=read_value(0,c->n-1u);
        if (present(u.w,q)) reject("repeated witness position");
        set_bit(u.w,q);
    }
    for (r=0;r<c->m;++r) {
        const Row *z=other->row+r;
        unsigned x=0;
        for (i=0;i<z->len;++i) x^=present(u.w,z->at[i]);
        if (x) reject("witness parity");
    }
    if (!insert(s,u,0)) reject("witness in check space");
    return n;
}

static void read_code(Code *c)
{
    unsigned a,b,i;
    Support ones={{0}};
    c->period=read_value(1,PERIOD);
    c->blocks=read_value(1,CLASSES);
    c->n=c->period*c->blocks;
    c->m=c->period*read_value(1,ROWS);
    if (c->n>BITS || c->m>ROWS) reject("dimensions");
    c->k=read_value(1,c->n);
    make(c,&c->x);
    make(c,&c->z);
    if (c->x.rank+c->z.rank+c->k!=c->n) reject("rank");
    exchange(c);
    orthogonal(c);
    a=witness(c,&c->x,&c->z);
    b=witness(c,&c->z,&c->x);
    if (first()!=EOF) reject("extra input");
    for (i=0;i<c->n;++i) set_bit(ones.w,i);
    (void)printf("CSS %u %u %u %u %u %u %u %u\n",c->n,c->k,c->period,
        c->x.rank,c->z.rank,a,b,1u-insert(&c->z,ones,0));
}

static inline void unite(Mask *m,const Mask *a)
{
    unsigned i;
    for (i=0;i<WORDS;++i) m->w[i]|=a->w[i];
}

static inline Mask neighbours(const Code *c,unsigned r)
{
    unsigned a=c->free_at[r];
    Mask x=c->meet[r][0][a&15u];
    unite(&x,&c->meet[r][1][a>>4]);
    return x;
}

static void ordering(Code *c)
{
    unsigned i,j,q;
    for (i=0;i<c->blocks;++i) {
        unsigned d=c->z.col[c->period*i].len;
        j=i;
        while (j>0) {
            unsigned last=c->z.col[c->period*c->order[j-1]].len;
            if ((c->mode&1u) ? d>=last : d<=last) break;
            c->order[j]=c->order[j-1];
            --j;
        }
        c->order[j]=i;
    }
    for (i=0;i<c->blocks;++i) {
        for (j=0;j<c->period;++j) {
            q=c->period*c->order[i]+j;
            c->priority[q]=c->period*i+j;
        }
    }
}

static void tables(Code *c)
{
    unsigned q,i,j,r,v;
    ordering(c);
    for (i=1;i<256;++i) {
        c->byte_size[i]=(uint8_t)count(i);
        c->slot[i]=(uint8_t)first_bit(i);
    }
    for (q=0;q<c->n;++q) {
        const Column *a=c->z.col+q;
        for (i=0;i<a->len;++i) set_bit(c->change[q].w,a->check[i]);
    }
    for (r=0;r<c->m;++r) {
        const Row *a=c->z.row+r,*b=c->x.row+r;
        c->free_at[r]=(uint8_t)((1u<<a->len)-1u);
        for (i=0;i<a->len;++i) {
            for (v=1;v<16;++v) {
                if (v&(1u<<(i%4))) unite(&c->meet[r][i/4][v],&c->change[a->at[i]]);
            }
        }
        for (i=1,j=0;i<b->len;++i) {
            if (c->priority[b->at[i]]<c->priority[b->at[j]]) j=i;
        }
        c->lead[r]=(uint8_t)(1u<<j);
    }
}

static inline void flip(Code *c,unsigned q)
{
    const Column *a=c->z.col+q;
    unsigned i;
    for (i=0;i<a->len;++i) c->free_at[a->check[i]]^=a->bit[i];
}

static inline void take(Code *c,unsigned q)
{
    c->trail[c->top++]=(uint16_t)q;
    flip(c,q);
}

static inline void restore(Code *c,unsigned start)
{
    while (c->top>start) flip(c,c->trail[--c->top]);
}

/* The preferred minimum logical uses the earliest differing bit.
 * At a tie against a check row that bit must already be present. */
static inline unsigned allowed(const Code *c,unsigned q)
{
    const Column *a=c->x.col+q;
    unsigned i;
    for (i=0;i<a->len;++i) {
        unsigned r=a->check[i],row=c->selected[r]|a->bit[i];
        unsigned d=2u*c->byte_size[row],m=c->x.row[r].len;
        if (d>m || (d==m && !(row&c->lead[r]))) return 0;
    }
    return 1;
}

static inline void mark(Code *c,unsigned q)
{
    const Column *a=c->x.col+q;
    unsigned i;
    for (i=0;i<a->len;++i) c->selected[a->check[i]]^=a->bit[i];
}

static inline unsigned weight(Mask v)
{
    unsigned i,n=0;
    for (i=0;i<WORDS;++i) n+=count(v.w[i]);
    return n;
}

static inline Mask intersection(Mask a, Mask b)
{
    unsigned i;
    for (i=0;i<WORDS;++i) a.w[i]&=b.w[i];
    return a;
}

static inline void remove_set(Mask *a,Mask b)
{
    unsigned i;
    for (i=0;i<WORDS;++i) a->w[i]&=~b.w[i];
}

static inline int intersects(Mask a,Mask b)
{
    unsigned i;
    U x=0;
    for (i=0;i<WORDS;++i) x|=a.w[i]&b.w[i];
    return x!=0;
}

typedef struct {
    Mask chosen;
    unsigned len, list[CUT], best, score;
} Packing;

static inline unsigned score(const Code *c,Mask s,unsigned r,Mask n)
{
    unsigned a=c->byte_size[c->free_at[r]],b=weight(intersection(s,n));
    return (c->mode&2u) ? 32u*b+a : 32u*a+b;
}

/* Return zero only after proving impossibility. Each packed check
 * requires its own free position. The chosen sets are disjoint. */
static int pack(const Code *c,Mask s,unsigned left,Packing *p)
{
    Mask todo=s;
    unsigned i;
    p->len=0;
    p->score=UINT_MAX;
    p->best=NONE;
    for (i=0;i<WORDS;++i) p->chosen.w[i]=0;
    for (i=0;i<WORDS;++i) {
        while (todo.w[i]) {
            unsigned r=64*i+first_bit(todo.w[i]),cost;
            Mask n;
            if (p->len>=left || !c->free_at[r]) return 0;
            n=neighbours(c,r);
            if ((c->mode&4u) && weight(intersection(todo,n))>2) {
                unsigned j=r;
                Mask m=intersection(todo,n);
                unsigned w;
                for (w=i;w<WORDS && j==r;++w) {
                    U x=m.w[w];
                    while (x) {
                        unsigned z=64*w+first_bit(x);
                        Mask alt=neighbours(c,z);
                        if (!c->free_at[z]) return 0;
                        if (weight(intersection(todo,alt))<=2) { j=z; n=alt; break; }
                        x&=x-1u;
                    }
                }
                r=j;
            }
            cost=score(c,s,r,n);
            if (cost<p->score) { p->score=cost; p->best=r; }
            remove_set(&todo,n);
            set_bit(p->chosen.w,r);
            p->list[p->len++]=r;
        }
    }
    return 1;
}

/* Suppose q is included through a packed row r. Every other row at q
 * that currently has even syndrome needs another position. Such
 * positions are distinct because two rows share at most one position.
 * If no other packed row can supply the next position, charge one
 * extra unit to the completion. */
static inline int can_pay(const Code *c,Mask s,Mask other,unsigned q,unsigned extra)
{
    const Column *a=c->z.col+q;
    unsigned i;
    for (i=0;i<a->len;++i) {
        unsigned z=a->check[i];
        if (present(s.w,z)) continue;
        if (!(c->free_at[z]&~(unsigned)a->bit[i])) return 0;
        if (intersects(neighbours(c,z),other)) continue;
        if (!extra) return 0;
        --extra;
    }
    return 1;
}

static unsigned candidates(const Code *c,Mask s,const Packing *p,unsigned left,unsigned *at)
{
    unsigned result=c->free_at[p->best],extra=left-p->len,j,best=9;
    *at=p->best;
    if (extra>=3 || (c->mode&8u)) return result;
    for (j=0;j<p->len;++j) {
        unsigned r=p->list[j],a=c->free_at[r],ok=0;
        Mask other=p->chosen;
        other.w[r/64]^=bit(r);
        while (a) {
            unsigned i=c->slot[a];
            unsigned q=c->z.row[r].at[i];
            a&=a-1u;
            if (can_pay(c,s,other,q,extra)) ok|=1u<<i;
        }
        if (!ok) return 0;
        if (c->byte_size[ok]<best || (c->byte_size[ok]==best && r==p->best)) {
            best=c->byte_size[ok];
            *at=r;
            result=ok;
        }
    }
    return result;
}

static void leaf(Code *c,unsigned level)
{
    Support v={{0}};
    unsigned i;
    ++c->zero;
    for (i=0;i<level;++i) set_bit(v.w,c->path[i]);
    if (insert(&c->x,v,0)) c->found=level;
}

static void search(Code *c,Mask s,unsigned level,unsigned left)
{
    unsigned i,r,live,start=c->top,n=weight(s);
    Packing p;
    if (c->nodes==UINT64_MAX) reject("counter");
    ++c->nodes;
    ++c->tested[level];
    if (!n) { leaf(c,level); return; }
    if (n>4u*left || !pack(c,s,left,&p)) { ++c->pruned; return; }
    live=candidates(c,s,&p,left,&r);
    if (!live) { ++c->pruned; return; }
    while (live) {
        unsigned q=c->z.row[r].at[c->slot[live]];
        Mask next;
        live&=live-1u;
        take(c,q);
        if (!allowed(c,q)) continue;
        c->path[level]=(uint16_t)q;
        mark(c,q);
        for (i=0;i<WORDS;++i) next.w[i]=s.w[i]^c->change[q].w[i];
        search(c,next,level+1u,left-1u);
        if (c->found) return;
        mark(c,q);
    }
    restore(c,start);
}

static void run(Code *c,unsigned k,unsigned first_block,unsigned end)
{
    unsigned i,j;
    for (i=0;i<end;++i) {
        unsigned q=c->order[i]*c->period;
        if (i>=first_block) {
            uint64_t before=c->nodes;
            unsigned start=c->top;
            take(c,q);
            if (allowed(c,q)) {
                mark(c,q);
                c->path[0]=(uint16_t)q;
                search(c,c->change[q],1,k-1u);
                if (c->found) return;
                mark(c,q);
            }
            restore(c,start);
            (void)printf("block %u %u %" PRIu64 "\n",i,q/c->period,c->nodes-before);
            if (fflush(stdout)!=0) reject("output");
        }
        for (j=0;j<c->period;++j) take(c,q+j);
    }
}

static void report(const Code *c,unsigned begin,unsigned end,unsigned k)
{
    unsigned i;
    if (c->found) {
        (void)printf("FOUND %u",c->found);
        for (i=0;i<c->found;++i) (void)printf(" %u",(unsigned)c->path[i]);
        (void)putchar('\n');
    } else {
        const char *status=begin || end<c->blocks ? "SLICE" : "EXHAUSTED";
        (void)printf("%s %u %u %u\n",status,k,begin,end);
    }
    (void)printf("nodes %" PRIu64 " zeros %" PRIu64 " cuts %" PRIu64 "\n",
                 c->nodes,c->zero,c->pruned);
    (void)printf("depth");
    for (i=1;i<=k;++i) (void)printf(" %" PRIu64,c->tested[i]);
    (void)putchar('\n');
    if (fflush(stdout)!=0 || ferror(stdout)) reject("output");
}

int main(int argc,char **argv)
{
    Code *c;
    int result;
    unsigned k,begin,end;
    if (argc<2 || argc>5) reject("expected cutoff [mode [first [end]]]");
    k=option(argv[1],CUT);
    if (!k) reject("zero cutoff");
    c=calloc(1,sizeof(*c));
    if (!c) reject("memory");
    read_code(c);
    c->mode=argc>=3 ? option(argv[2],15u) : 0;
    begin=argc>=4 ? option(argv[3],c->blocks) : 0;
    end=argc>=5 ? option(argv[4],c->blocks) : c->blocks;
    if (begin>=end) reject("block interval");
    tables(c);
    (void)printf("limit %u mode %u range %u %u\n",k,c->mode,begin,end);
    if (fflush(stdout)!=0) reject("output");
    run(c,k,begin,end);
    report(c,begin,end,k);
    result=c->found ? 1 : 0;
    free(c);
    return result;
}
