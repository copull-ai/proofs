/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi
 * "Copull" | Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs
 * No patent license.
 *
 * Independent integer audit for two spin networks. ISO C99.
 * cc -std=c99 -O2 -Wall -Wextra -pedantic-errors kagome_nmr_cert.c -o check
 * Run without arguments for the complete discrete checks. Diagnostics go
 * to stderr. The embedded bounds need no separate input library.
 * --hamiltonians K.json N.json checks each signed term of the pinned tables.
 * --match K0|K50|N10 FILE rechecks discrete figures on a supplied circuit.
 * The file digests and physical accuracy are separate checks.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Each insertion advances the capped term count with the kernel of
 * SpinNetwork.Capacity. The caller separately checks available storage. */
#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_SpinNetwork_Capacity_kernel(uint64_t v_a_1_, uint64_t v_r_2_){
_start:
{
uint64_t v___x_3_; uint8_t v___x_4_; 
v___x_3_ = 373ULL;
v___x_4_ = lean_uint64_dec_lt(v_a_1_, v___x_3_);
if (v___x_4_ == 0)
{
uint64_t v___x_5_; 
v___x_5_ = 372ULL;
return v___x_5_;
}
else
{
uint64_t v___x_6_; uint8_t v___x_7_; 
v___x_6_ = 372ULL;
v___x_7_ = lean_uint64_dec_lt(v_r_2_, v___x_6_);
if (v___x_7_ == 0)
{
return v___x_6_;
}
else
{
uint64_t v_s_8_; uint8_t v___x_9_; 
v_s_8_ = lean_uint64_add(v_a_1_, v_r_2_);
v___x_9_ = lean_uint64_dec_lt(v_s_8_, v___x_6_);
if (v___x_9_ == 0)
{
return v___x_6_;
}
else
{
return v_s_8_;
}
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

typedef uint64_t U;
typedef uint32_t W;
enum { SITES=48, BONDS=81, KTERMS=372, NTERMS=54, WIDTH=96, SIZE=192 };
#define FOR(i,n) for (unsigned i=0; i<(unsigned)(n); ++i)
#define REQUIRE(p) do { if (!(p)) reject(#p,__LINE__); } while (0)
#define LENGTH(a) (sizeof(a)/sizeof((a)[0]))
#define UNIT UINT64_C(1000000000000000000)
#define BUDGET UINT64_C(1000000000000000)
#define MAX_WORK UINT64_C(120000000)

static void reject(const char *test, int line)
{
    fprintf(stderr,"Check failed at line %d (%s)\n",line,test);
    exit(EXIT_FAILURE);
}

static void *allocate(size_t count,size_t size)
{
    REQUIRE(count && size && count<=SIZE_MAX/size);
    void *result=calloc(count,size);
    if (result == NULL) reject("insufficient memory",__LINE__);
    return result;
}

static unsigned maximum(unsigned x,unsigned y)
{
    return x>y ? x : y;
}

static U bit64(unsigned n)
{
    REQUIRE(n<64);
    return UINT64_C(1)<<n;
}

static unsigned count64(U x)
{
    x-=((x>>1)&UINT64_C(0x5555555555555555));
    x=(x&UINT64_C(0x3333333333333333))+((x>>2)&UINT64_C(0x3333333333333333));
    x=(x+(x>>4))&UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (unsigned)((x*UINT64_C(0x0101010101010101))>>56);
}

/* One Pauli key uses exactly two 96-bit masks. The high fields are
 * explicitly 32-bit so every live bit has a physical wire. */
typedef struct { U x,z; W xh,zh; } Key;
typedef struct { unsigned a,b; } Edge;
typedef struct { Key key; int coefficient; } Term;
typedef struct { unsigned n,w; Term t[KTERMS]; } Hamiltonian;
typedef struct { unsigned n; Key row[SIZE]; } Basis;
typedef struct { unsigned size[6]; U touches[6]; } Powers;

static Key empty(void)
{
    const Key p={0,0,0,0};
    return p;
}

static Key add(Key p,Key q)
{
    const Key r={p.x^q.x,p.z^q.z,p.xh^q.xh,p.zh^q.zh};
    return r;
}

static int nonzero(Key p)
{
    return (p.x|p.z|p.xh|p.zh)!=0;
}

static unsigned weight(Key p)
{
    return count64(p.x|p.z)+count64(p.xh|p.zh);
}

static int same(Key p,Key q)
{
    return p.x==q.x && p.z==q.z && p.xh==q.xh && p.zh==q.zh;
}

static int touches(Key a,Key b)
{
    return ((a.x|a.z)&(b.x|b.z))!=0 || ((a.xh|a.zh)&(b.xh|b.zh))!=0;
}

static unsigned conflicts(Key a,Key b)
{
    return count64((a.x&b.z)^(a.z&b.x))+count64((a.xh&b.zh)^(a.zh&b.xh));
}

static int odd(Key a,Key b)
{
    U mask=(a.x&b.z)^(a.z&b.x)^((a.xh&b.zh)^(a.zh&b.xh));
    mask^=mask>>32;
    mask^=mask>>16;
    mask^=mask>>8;
    mask^=mask>>4;
    return (int)((UINT64_C(0x6996)>>(mask&15u))&1u);
}

static unsigned at(Key p,unsigned i)
{
    REQUIRE(i<WIDTH);
    if (i<64) return (unsigned)(((p.x>>i)&1u)|(((p.z>>i)&1u)<<1));
    i-=64;
    return ((p.xh>>i)&1u)|(((p.zh>>i)&1u)<<1);
}

static void set(Key *p,unsigned i,unsigned axis)
{
    REQUIRE(i<WIDTH && axis<=3 && at(*p,i)==0);
    if (i<64) {
        if (axis&1u) p->x|=bit64(i);
        if (axis&2u) p->z|=bit64(i);
    } else {
        const W mask=(W)bit64(i-64);
        if (axis&1u) p->xh|=mask;
        if (axis&2u) p->zh|=mask;
    }
}

static void capacity_test(void)
{
    /* Every distinct counter state and every increment through saturation,
       plus two cases at the maximum machine word. */
    FOR(a,KTERMS+1u) {
        FOR(r,KTERMS+2u) {
            unsigned sum=a+r;
            REQUIRE(l_SpinNetwork_Capacity_kernel(a,r)==(sum<KTERMS ? sum : KTERMS));
        }
        REQUIRE(l_SpinNetwork_Capacity_kernel(a,UINT64_MAX)==KTERMS);
    }
    REQUIRE(l_SpinNetwork_Capacity_kernel(UINT64_MAX,0u)==KTERMS);
}

static void append(Hamiltonian *h,Key p,int value)
{
    REQUIRE(h->n<KTERMS && nonzero(p) && value);
    FOR(i,h->n) REQUIRE(!same(h->t[i].key,p));
    FOR(i,WIDTH) REQUIRE(i<h->w || !at(p,i));
    h->t[h->n].key=p;
    h->t[h->n].coefficient=value;
    const U next=l_SpinNetwork_Capacity_kernel(h->n,1u);
    REQUIRE(next==h->n+1u && next<=KTERMS);
    h->n=(unsigned)next;
}

static void insert(Basis *b,Key p)
{
    FOR(i,SIZE) {
        if (!(at(p,i%WIDTH)&(1u<<(i/WIDTH)))) continue;
        if (!nonzero(b->row[i])) {
            b->row[i]=p;
            ++b->n;
            return;
        }
        p=add(p,b->row[i]);
    }
    REQUIRE(!nonzero(p));
}

static void pairs(const Hamiltonian *h,unsigned even0,unsigned anti,unsigned even2,
                  unsigned rank)
{
    Basis basis={0};
    unsigned histogram[3]={0};
    FOR(i,h->n) {
        const Key a=h->t[i].key;
        insert(&basis,a);
        FOR(j,i) {
            const Key b=h->t[j].key;
            const unsigned ab=conflicts(a,b);
            REQUIRE(ab<3 && odd(a,b)==(int)(ab&1u));
            ++histogram[ab];
            REQUIRE(odd(a,b)==odd(b,a));
        }
    }
    REQUIRE(basis.n==rank && histogram[0]==even0 && histogram[1]==anti &&
            histogram[2]==even2);
    REQUIRE(2*(even0+anti+even2)==h->n*(h->n-1));
}

static void emit(const Hamiltonian *h,char label)
{
    FOR(i,h->n) {
        printf("%c ",label);
        FOR(j,h->w) putchar("IXZY"[at(h->t[i].key,j)]);
        printf(" %d\n",h->t[i].coefficient);
    }
}

/* Two independently obtained colourings use lexicographic spatial edges. */
static const unsigned paint[BONDS]={
    1,0,3,2,2,0,3,1,2,3,2,1,3,0,3,2,2,1,3,0,3,2,1,3,0,3,1,
    0,2,1,3,2,0,3,1,2,1,0,0,3,1,0,2,1,1,2,0,3,1,3,0,2,1,0,
    3,2,1,3,1,0,0,3,2,0,2,1,1,2,0,3,1,2,0,3,2,1,0,3,2,0,3
};
static const unsigned replay[BONDS]={
    2,1,0,1,2,0,3,1,2,3,0,2,1,0,1,3,2,1,0,2,0,3,2,0,3,0,1,
    0,2,3,1,2,0,1,2,3,0,2,1,0,2,1,2,3,1,2,0,2,3,0,1,2,1,3,
    3,0,1,3,1,2,0,1,2,0,2,3,1,0,3,2,1,0,2,3,0,1,3,0,1,2,0
};

static unsigned centre(unsigned i)
{
    const unsigned cell=i/3;
    return 5*(cell/4+(i%3==1))+cell%4+(i%3==2);
}

static void colouring(const Edge *e,unsigned n,const unsigned *colour,unsigned star)
{
    unsigned used[SITES]={0},degree[SITES]={0};
    FOR(i,n) {
        const unsigned u=e[i].a,v=e[i].b;
        REQUIRE(u<v && v<SITES && colour[i]<4);
        const unsigned mask=1u<<colour[i];
        REQUIRE(!((used[u]|used[v])&mask));
        used[u]|=mask;
        used[v]|=mask;
        ++degree[u]; ++degree[v];
    }
    FOR(i,SITES) REQUIRE(degree[i]<=4 && degree[i]==count64(used[i]));
    REQUIRE(used[star]==15);
    /* All 3^4 assignments at this star fail. */
    FOR(code,81) {
        unsigned mask=0,num=code;
        FOR(i,4) { mask|=1u<<(num%3); num/=3; }
        REQUIRE(count64(mask)<degree[star]);
    }
}

static Key bond(unsigned u,unsigned v,unsigned op)
{
    Key p=empty();
    set(&p,u,op);
    set(&p,v,op);
    return p;
}

static Key hopping(unsigned u,unsigned v,unsigned op)
{
    Key p=bond(u,v,op);
    for (unsigned j=u+1;j<v;++j) set(&p,j,2);
    return p;
}

static void lattice(Edge *e)
{
    unsigned n=0,by_cell[16]={0},by_centre[25]={0},sizes[4]={0};
    Basis spatial={0},incidence={0};
    FOR(i,SITES) {
        ++by_cell[i/3];
        ++by_centre[centre(i)];
        for (unsigned j=i+1;j<SITES;++j) {
            const int a=i/3==j/3,b=centre(i)==centre(j);
            REQUIRE(!(a && b));
            if (!a && !b) continue;
            REQUIRE(n<BONDS);
            e[n].a=i;
            e[n++].b=j;
            insert(&spatial,bond(i,j,1));
            FOR(s,2) insert(&incidence,bond(2*i+s,2*j+s,1));
        }
    }
    REQUIRE(n==BONDS && spatial.n==47 && incidence.n==94);
    FOR(i,16) REQUIRE(by_cell[i]==3);
    FOR(i,25) {
        REQUIRE(by_centre[i]<=3);
        ++sizes[by_centre[i]];
    }
    REQUIRE(sizes[3]==9 && sizes[2]==6 && sizes[1]==9 && sizes[0]==1);
    REQUIRE(3*(16+sizes[3])+sizes[2]==n);
    colouring(e,n,paint,4);
    colouring(e,n,replay,4);
}

/* Check interval crossings directly on the 96-wire Pauli strings. */
static U disjoint(const Hamiltonian *h,const Edge *edges)
{
    U count=0;
    FOR(i,4*BONDS) {
        const unsigned a=2*edges[i/4].a+(i%4)/2,b=2*edges[i/4].b+(i%4)/2;
        FOR(j,i) {
            const unsigned c=2*edges[j/4].a+(j%4)/2,d=2*edges[j/4].b+(j%4)/2;
            if (a==c || b==d || a==d || b==c) continue;
            const unsigned k=(unsigned)(a<c && c<b)+(unsigned)(a<d && d<b)
                +(unsigned)(c<a && a<d)+(unsigned)(c<b && b<d);
            REQUIRE((k==0 || k==2) && k==conflicts(h->t[i].key,h->t[j].key));
            ++count;
        }
    }
    return count;
}

static U kagome(Hamiltonian *h)
{
    Edge e[BONDS];
    unsigned hist[WIDTH+1]={0},sizes[5]={0},shorts=0;
    Basis axes[5]={0};
    h->w=WIDTH;
    lattice(e);
    FOR(i,BONDS) {
        FOR(spin,2) FOR(y,2) {
            const unsigned a=2*e[i].a+spin,b=2*e[i].b+spin;
            const Key p=hopping(a,b,1+2*y);
            REQUIRE(weight(p)==b-a+1);
            append(h,p,-500000000);
            insert(&axes[paint[i]],p);
            ++sizes[paint[i]];
        }
    }
    FOR(i,SITES) {
        const Key p=bond(2*i,2*i+1,2);
        append(h,p,1000000000);
        insert(&axes[4],p);
        ++sizes[4];
    }
    REQUIRE(h->n==KTERMS);
    FOR(i,h->n) {
        const unsigned w=weight(h->t[i].key);
        ++hist[w];
        if (w<=5) ++shorts;
    }
    REQUIRE(hist[2]==48 && hist[3]==176 && hist[5]==64 &&
            hist[21]==36 && hist[23]==48 && shorts==288);
    FOR(c,5) REQUIRE(axes[c].n==sizes[c]);
    REQUIRE(sizes[0]==80 && sizes[1]==80 && sizes[2]==80 && sizes[3]==84 && sizes[4]==48);
    pairs(h,60272,1476,7258,190);
    return disjoint(h,e);
}

/* Each coefficient is an integer in units of 10^(-9). Colour 4 marks
 * longitudinal-only bonds. The fluorines have no single-site shift. */
typedef struct { unsigned a,b; int value; unsigned colour; } Link;
static const int shift[10]={
    -13963284,-13963284,0,47484533,-17369482,-16151766,47484533,0,-17369482,-16151766
};
static const Link links[22]={
    {2,7,307375,0},{2,3,12407675,4},{6,7,12407675,4},
    {0,2,3511950,4},{1,7,3511950,4},{0,7,9503675,4},{1,2,9503675,4},
    {2,4,6948625,4},{7,8,6948625,4},{2,5,4607925,4},{7,9,4607925,4},
    {0,3,2514100,1},{1,6,2514100,1},{0,6,545050,2},{1,3,545050,2},
    {3,4,1132700,0},{6,8,1132700,0},{3,5,1893475,3},{6,9,1893475,3},
    {0,1,-3779300,0},{4,5,-3610100,1},{8,9,-3610100,1}
};

static int fluorine(unsigned i)
{
    return i==2 || i==7;
}

static void charges(void)
{
    int best=1000000000;
    unsigned least=10;
    U reach[10];
    FOR(i,10) reach[i]=bit64(i);
    FOR(i,LENGTH(links)) {
        const Link t=links[i];
        if (t.colour==4) continue;
        reach[t.a]|=bit64(t.b);
        reach[t.b]|=bit64(t.a);
    }
    FOR(i,10) FOR(j,10) if (reach[j]&bit64(i)) reach[j]|=reach[i];
    FOR(i,10) FOR(j,10) REQUIRE(!!(reach[i]&bit64(j))==(fluorine(i)==fluorine(j)));
    REQUIRE(count64(reach[0])==8 && count64(reach[2])==2);
    /* Between two data values the sum of absolute deviations is affine.
     * Off the data the number of cancelled hydrogen terms is zero. */
    FOR(i,10) {
        unsigned n=0;
        int mass=0;
        FOR(j,10) {
            if (fluorine(j)) { REQUIRE(shift[j]==0); continue; }
            if (shift[j]!=shift[i]) ++n;
            mass+=abs(shift[j]-shift[i]);
        }
        if (mass<best) best=mass;
        if (n<least) least=n;
    }
    REQUIRE(best==134084994 && least==6);
}

static void symmetry(const Hamiltonian *h)
{
    const unsigned flip[10]={1,0,7,6,8,9,3,2,4,5};
    unsigned fixed=0,orbits=0,bands=0;
    FOR(i,h->n) {
        Key p=empty();
        int fresh=1;
        unsigned matches=0;
        FOR(j,10) {
            REQUIRE(flip[flip[j]]==j);
            set(&p,flip[j],at(h->t[i].key,j));
        }
        FOR(j,h->n) {
            if (same(h->t[j].key,p)) {
                REQUIRE(h->t[j].coefficient==h->t[i].coefficient);
                ++matches;
                if (i==j) ++fixed;
                if (i<=j) ++orbits;
            }
            if (j<i && abs(h->t[j].coefficient)==abs(h->t[i].coefficient)) fresh=0;
        }
        REQUIRE(matches==1);
        if (fresh) ++bands;
    }
    REQUIRE(fixed==6 && orbits==30 && bands==16);
}

static void treewidth(const Edge *edges)
{
    const U bags[5]={56,11,67,832,132}; /* 345, 013, 016, 689, 27 */
    unsigned triangle=0;
    FOR(i,5) REQUIRE(count64(bags[i])<=3);
    FOR(v,10) {
        unsigned start=5,end=0,n=0;
        FOR(j,5) if (bags[j]&bit64(v)) {
            if (!n) start=j;
            end=j;
            ++n;
        }
        REQUIRE(n && end+1==start+n);
    }
    FOR(i,12) {
        const U mask=bit64(edges[i].a)|bit64(edges[i].b);
        unsigned fits=0;
        FOR(j,5) if ((mask&bags[j])==mask) ++fits;
        REQUIRE(fits);
        if ((mask&bags[0])==mask) ++triangle;
    }
    REQUIRE(triangle==3);
}

static void layout(const Edge *all,unsigned n,const Edge *order,unsigned width,
                   unsigned depth,unsigned rank)
{
    Basis union_rows={0};
    unsigned used[30]={0};
    REQUIRE(n<=30 && n==width*depth && (depth-1)*rank<n);
    FOR(i,depth) {
        Basis current={0};
        FOR(j,width) {
            const Edge e=order[i*width+j];
            unsigned count=0;
            FOR(k,n) if (e.a==all[k].a && e.b==all[k].b) { ++used[k]; ++count; }
            REQUIRE(count==1 && e.a<e.b && e.b<=10);
            Key p=empty();
            set(&p,e.a,1);
            if (e.b<10) set(&p,e.b,1);
            insert(&current,p);
            insert(&union_rows,p);
        }
        REQUIRE(current.n==width);
    }
    FOR(i,n) REQUIRE(used[i]==1);
    REQUIRE(union_rows.n==rank);
}

static void molecular(Hamiltonian *h)
{
    const Edge dorder[30]={
        {1,7},{4,10},{7,8},{8,9},{2,3},{0,2},{5,10},{6,9},{0,6},{0,10},
        {0,1},{7,9},{3,4},{6,7},{1,6},{1,2},{2,5},{3,5},{3,10},{8,10},
        {9,10},{6,8},{6,10},{4,5},{2,4},{2,7},{0,7},{0,3},{1,3},{1,10}
    };
    const Edge xorder[12]={
        {2,7},{8,9},{6,9},{3,4},{0,3},{0,6},
        {0,1},{4,5},{3,5},{1,3},{1,6},{6,8}
    };
    unsigned dn=0,xn=0,colour[12];
    Edge diagonal[30],xy[12];
    h->w=10;
    FOR(i,10) if (shift[i]) {
        Key p=empty();
        set(&p,i,2);
        append(h,p,shift[i]);
        diagonal[dn++]=(Edge){i,10};
    }
    REQUIRE(dn==8);
    FOR(i,LENGTH(links)) {
        const Link t=links[i];
        const Edge e={t.a,t.b};
        REQUIRE(t.a<t.b && t.b<10);
        if (t.colour<4) {
            REQUIRE(xn<12);
            xy[xn]=e;
            colour[xn++]=t.colour;
            append(h,bond(t.a,t.b,1),t.value);
            append(h,bond(t.a,t.b,3),t.value);
        }
        append(h,bond(t.a,t.b,2),t.value);
        diagonal[dn++]=e;
    }
    REQUIRE(h->n==NTERMS && xn==12 && dn==30);
    charges();
    symmetry(h);
    treewidth(xy);
    colouring(xy,xn,colour,3);
    pairs(h,1143,252,36,18);
    layout(diagonal,dn,dorder,10,3,10);
    layout(xy,xn,xorder,6,2,8);
}

/* A dictionary of exact Pauli keys. The position function is only a
 * search accelerator. Membership always compares all 192 bits. */
typedef struct { Key *list; W *buckets; unsigned n,limit,mask; } Set;

static Set make_set(unsigned limit)
{
    REQUIRE(limit && limit<=4194304);
    Set s={NULL,NULL,0,limit,0};
    unsigned space=1;
    while (space<2*limit) space*=2;
    s.mask=space-1;
    s.list=allocate(limit,sizeof(Key));
    s.buckets=allocate(space,sizeof(W));
    return s;
}

static void release_set(Set *s)
{
    free(s->buckets);
    free(s->list);
    s->buckets=NULL;
    s->list=NULL;
}

static void remember(Set *s,Key a)
{
    U mix=a.x*UINT64_C(11995408973635179863)+a.z*UINT64_C(7615754538063816017);
    mix+=((U)a.xh+((U)a.zh<<32))*UINT64_C(29378912755622731);
    mix^=mix>>27;
    mix*=UINT64_C(3935559000370003845);
    unsigned i=(unsigned)(mix>>32)&s->mask;
    while (s->buckets[i]) {
        if (same(s->list[s->buckets[i]-1],a)) return;
        i=(i+1)&s->mask;
    }
    REQUIRE(s->n<s->limit);
    s->list[s->n]=a;
    ++s->n;
    s->buckets[i]=s->n;
}

/* Start with all 372 terms. At each step keep the XOR of every
 * anticommuting pair (term,previous key) once, irrespective of sign.
 * A zero summed coefficient does not remove a verifier dictionary key. */
static Powers powers(const Hamiltonian *h)
{
    const unsigned size[6]={372,1476,6722,30200,146876,731576};
    const U count[6]={20520,104704,544578,2876288,15637524,85649936};
    Powers report={{0},{0}};
    Set current=make_set(h->n);
    FOR(i,h->n) remember(&current,h->t[i].key);
    FOR(d,6) {
        Set next=make_set(d<5 ? size[d+1] : 1);
        U total=0;
        FOR(k,current.n) {
            const Key a=current.list[k];
            FOR(j,h->n) {
                const Key b=h->t[j].key;
                if (!touches(a,b)) continue;
                ++total;
                if (d<5 && odd(a,b)) remember(&next,add(a,b));
            }
        }
        report.size[d]=current.n;
        report.touches[d]=total;
        REQUIRE(current.n==size[d] && total==count[d]);
        release_set(&current);
        current=next;
    }
    release_set(&current);
    return report;
}

static U sweep_bound(Powers p)
{
    /* Zero-based sweeps. Row 3 is ready at the end of sweep 5, row 4
     * at 7, and row 5 at 9. Never charge overlapping turn factors. */
    U work=0;
    for (unsigned d=3;d<=5;++d) {
        for (unsigned s=2*d+1;s<12;s+=2) work+=p.touches[d];
    }
    REQUIRE(work==125553848 && work>MAX_WORK);
    return work;
}

/* Multiplicative complexity with free affine XOR, constants and fan-out. */
static unsigned triad(unsigned x)
{
    const unsigned a=x&1u,b=(x>>1)&1u,c=(x>>2)&1u;
    const unsigned carry=a^((a^b)&(a^c));
    return (a^b^c)+2*carry;
}

static int sign_of(unsigned x)
{
    return (x&1u) ? -1 : 1;
}

static unsigned nonlinear(const unsigned *values,unsigned n,unsigned bits)
{
    unsigned v[64];
    U rows[64]={0};
    unsigned r=0;
    REQUIRE(n<=6 && bits<=4);
    const unsigned count=1u<<n;
    FOR(i,count) v[i]=values[i];
    FOR(k,n) FOR(i,count) if (i&(1u<<k)) v[i]^=v[i^(1u<<k)];
    FOR(j,bits) {
        U key=0;
        FOR(k,count) if (count64(k)>=2 && (v[k]&(1u<<j))) key|=bit64(k);
        FOR(k,count) if (key&bit64(k)) {
            if (!rows[k]) { rows[k]=key; ++r; break; }
            key^=rows[k];
        }
    }
    return r;
}

static void degree(const unsigned *v,unsigned n,unsigned degree_expected,unsigned odd_expected)
{
    const unsigned bound=1u<<n;
    unsigned order=0,odd_total=0;
    FOR(mask,bound) FOR(value,bound) if (!(mask&value)) {
        unsigned parity=0;
        FOR(i,bound) if ((i&~mask)==value) parity^=v[i];
        if (parity) { ++odd_total; order=maximum(order,count64(mask)); }
    }
    REQUIRE(order==degree_expected && odd_total==odd_expected);
}

static void two_products(void)
{
    /* Sixteen-bit truth tables. A final free affine correction cannot
     * change odd parity. Enumerate both inputs to each of two ANDs. */
    unsigned affine[32]={0};
    FOR(a,32) {
        FOR(x,16) if ((count64((a&15u)&x)^(a>>4))&1u) affine[a]|=1u<<x;
        REQUIRE(!(count64(affine[a])&1u));
    }
    FOR(i,32) FOR(j,32) {
        const unsigned y=affine[i]&affine[j];
        REQUIRE(!(count64(y)&1u));
        unsigned tap[64];
        FOR(b,32) { tap[b]=affine[b]; tap[b+32]=affine[b]^y; }
        FOR(a,64) FOR(b,64) REQUIRE(!(count64(tap[a]&tap[b])&1u));
    }
}

static void split_search(void)
{
    unsigned trials=0,least=9;
    FOR(mask,64) if (count64(mask)==3) {
        FOR(bias,16) {
            unsigned a[8],b[8];
            FOR(x,8) {
                a[x]=(count64(x)+bias)&15u;
                b[x]=(count64(x)+16u-bias)&15u;
            }
            const unsigned r=nonlinear(a,3,4)+nonlinear(b,3,4);
            ++trials;
            if (r<least) least=r;
            FOR(x,64) {
                unsigned ia=0,ib=0;
                FOR(i,6) {
                    const unsigned bit=(x>>i)&1u;
                    if ((mask>>i)&1u) ia=2*ia+bit;
                    else ib=2*ib+bit;
                }
                REQUIRE(((a[ia]+b[ib])&15u)==count64(x));
            }
        }
    }
    REQUIRE(least==2 && trials==320);
}

static void four_points(void)
{
    /* Four active lanes start and end on the full four-state domain.
     * The constant zero is forced on each of the other twelve lanes. */
    const unsigned rel=0x7bde;
    unsigned pinned=0,free_lanes=0;
    FOR(a,4) FOR(b,4) REQUIRE(((rel>>(4*a+b))&1u)==(unsigned)(a!=b));
    FOR(i,4) {
        const unsigned a=i%2,b=(i+1)%2;
        REQUIRE(rel&(1u<<(4*a+b)));
    }
    FOR(i,16) {
        const unsigned lo=(0x1111u>>(4*i%16))&15u;
        const unsigned l=i<4 ? lo : 0;
        const unsigned u=i<4 ? 15 : 0;
        const unsigned v=i<4 ? 3 : 0;
        REQUIRE((l&v)==l && (v&u)==v && !(count64(v)&1u));
        FOR(j,4) REQUIRE(((v>>j)&1u)==(unsigned)(i<4 && j<2));
        if (l==u) ++pinned;
        else ++free_lanes;
    }
    REQUIRE(pinned==12 && free_lanes==4);
}

static void weights(void)
{
    unsigned three[8],four[16],flags[16],augmented[16],split[64];
    FOR(x,8) {
        REQUIRE(triad(x)==count64(x));
        three[x]=triad(x)>>1;
    }
    FOR(x,16) {
        const unsigned a=x&1u,b=(x>>1)&1u,c=(x>>2)&1u,d=x>>3;
        const unsigned first=triad(x),m=first>>1,l=first&1u,u=l&d;
        four[x]=m&u;
        REQUIRE((l^d)+2*(m^u)+4*four[x]==count64(x));
        REQUIRE(sign_of(a)+sign_of(b)+sign_of(c)+sign_of(d)==
                2*sign_of(m)+sign_of(l)+sign_of(d));
        const unsigned e=a^b,f=c^d,p=e&f,q=a&c;
        flags[x]=e+2*f;
        augmented[x]=p^((1u^e^f^p)&q);
        REQUIRE((e^f)+2*p==e+f);
        REQUIRE((e^f)+2*augmented[x]==e+f+2*(a&b&c&d));
    }
    FOR(x,64) {
        const unsigned a=triad(x),b=triad(x>>3);
        REQUIRE(a+b==count64(x));
        split[x]=a+4*b;
    }
    REQUIRE(nonlinear(flags,4,2)==0);
    REQUIRE(nonlinear(three,3,1)==1 && nonlinear(split,6,4)==2);
    degree(three,3,2,16);
    degree(four,4,4,16);
    degree(augmented,4,4,44);
    two_products();
    four_points();
    split_search();
}

/* Exact nonnegative integer arithmetic. A digit has 32 bits. Each column
 * update is at most (2^32-1)^2 + 2(2^32-1) = 2^64-1. Every dropped
 * digit and final carry must be zero. No compiler extensions are used. */
enum { DIGITS=12, MAX_ORDER=8 };
typedef struct { W d[DIGITS]; } Big;

static Big nat(U x)
{
    Big r={{0}};
    r.d[0]=(W)x;
    r.d[1]=(W)(x>>32);
    return r;
}

static int compare(Big a,Big b)
{
    for (unsigned j=DIGITS;j>0;--j) {
        const unsigned k=j-1;
        if (a.d[k]!=b.d[k]) return a.d[k]<b.d[k] ? -1 : 1;
    }
    return 0;
}

static Big plus(Big a,Big b)
{
    U carry=0;
    FOR(j,DIGITS) {
        carry+=(U)a.d[j]+b.d[j];
        a.d[j]=(W)carry;
        carry>>=32;
    }
    REQUIRE(!carry);
    return a;
}

static Big product(Big a,Big b)
{
    Big r={{0}};
    FOR(i,DIGITS) if (a.d[i]) {
        U carry=0;
        FOR(j,DIGITS) {
            if (i+j>=DIGITS) {
                REQUIRE(!b.d[j]);
                continue;
            }
            carry+=(U)a.d[i]*b.d[j]+r.d[i+j];
            r.d[i+j]=(W)carry;
            carry>>=32;
        }
        REQUIRE(!carry);
    }
    return r;
}

static Big times(Big a,U n)
{
    return product(a,nat(n));
}

static Big power(U a,unsigned k)
{
    Big r=nat(1);
    FOR(i,k) r=times(r,a);
    return r;
}

static void arithmetic(void)
{
    const Big high=power(2,64),all=nat(UINT64_MAX);
    REQUIRE(compare(plus(all,nat(1)),high)==0);
    REQUIRE(compare(plus(product(all,all),plus(all,high)),power(2,128))==0);
    REQUIRE(compare(power(10,36),product(nat(UNIT),nat(UNIT)))==0);
    REQUIRE(compare(power(2,383),power(2,382))>0);
}

typedef struct {
    const char *name;
    unsigned order,r,terms,steps;
    U work,k[MAX_ORDER+1];
} Envelope;
typedef struct { U n,slack,gap,price,origin,lower; } Line;

static const Envelope families[]={
    {"six",4,893,3928,858,57648384,{231483871,39307687,306920150,3637006347,850516263709042}},
    {"five",4,893,3696,858,53448582,{231179810,32045042,216036413,2213531101,848423820878205}},
    {"four",4,893,3560,849,54439204,{231078902,45992923,447979124,6651614413,816377670223051}},
    {"cell",4,893,2784,823,98436037,{230082137,22460467,130861087,1158635604,720446843906861}}
};
static const Line prices[]={
    {3507704,149479521572905,602948520241,58655757860,694142142,234716683},
    {3300528,151573486329433,602948520241,58655739579,694142134,220212900},
    {3179080,183614953111590,602948520241,58655727553,694142127,209903267}
};

/* A frozen, outward-rounded formula-only envelope, in units of 10^(-18).
 * All terms are nonnegative. Monotonicity of sum k[i]*(r/n)^i then
 * reduces the exact minimum to two integer comparisons. */
static int fits(const Envelope *a,unsigned n)
{
    REQUIRE(n && n<=1000000 && a->order<=MAX_ORDER);
    Big total=nat(0);
    FOR(i,a->order+1) {
        Big v=product(power(a->r,i),power(n,a->order-i));
        total=plus(total,times(v,a->k[i]));
    }
    return compare(total,times(power(n,a->order),BUDGET))<=0;
}

static void threshold(const Envelope *a)
{
    unsigned lo=0,hi=1000000;
    REQUIRE(a->work<=MAX_WORK && a->terms<=20000 && a->steps>1);
    REQUIRE(a->steps<=a->r && a->r<=hi && fits(a,a->r));
    while (lo+1<hi) {
        const unsigned trial=(lo+hi)/2;
        if (fits(a,trial)) hi=trial;
        else lo=trial;
    }
    REQUIRE(hi==a->steps && fits(a,hi) && !fits(a,lo));
}

/* The premise on each independently priced object is the disjunction
 * 2^(t+2) delta^2 >= 1 or 22 delta >= 7 gap/10^15. Check a common
 * supporting line t + price*delta >= origin/10^7 on both branches,
 * then round up after using the entire available slack. */
static void tangent(Line a)
{
    const U scale=10000000;
    const Big p=times(nat(a.price),scale);
    const Big b=times(nat(a.origin),UINT64_C(100000000000));
    const Big limit=times(nat(a.price),a.slack);
    const Big target=times(b,a.n);
    REQUIRE(a.price && a.origin && a.origin<150*scale && a.gap && a.lower);
    REQUIRE(compare(times(times(p,a.gap),7),times(times(nat(a.origin),22),BUDGET))>=0);
    for (unsigned i=0;i*scale<a.origin;++i) {
        const U diff=a.origin-i*scale;
        REQUIRE(compare(times(times(power(2,i+2),diff),diff),product(p,p))<=0);
    }
    REQUIRE(compare(plus(limit,times(nat(a.lower-1),UNIT)),target)<0);
    REQUIRE(compare(plus(limit,times(nat(a.lower),UNIT)),target)>=0);
}

static U uniform(U gap,unsigned q,U n)
{
    REQUIRE(q>1 && q<64 && n<UINT64_MAX/128);
    REQUIRE(compare(times(times(power(2,q),gap),7),times(nat(BUDGET),22))>0);
    return (2*q-2)*n;
}

static void inequalities(void)
{
    const unsigned precision[3]={34,31,34},cost[3]={66,60,66};
    arithmetic();
    FOR(j,LENGTH(families)) threshold(&families[j]);
    FOR(i,LENGTH(prices)) {
        const Line a=prices[i];
        const Envelope *f=&families[i];
        tangent(a);
        REQUIRE(a.n==(U)f->r*f->terms && a.slack<BUDGET);
        REQUIRE(uniform(a.gap,precision[i],a.n)==cost[i]*a.n);
        U total=a.slack;
        FOR(j,f->order+1) total+=f->k[j];
        REQUIRE(total>=BUDGET && total-BUDGET<=f->order+1);
    }
    REQUIRE(uniform(747945833329,14,130)==3380);
    REQUIRE(families[3].work==55942690+3*14164449);
    REQUIRE((MAX_WORK-families[3].work)/(32+8192)==2622);
}

/* Bounded, ASCII-only readers for the submitted circuit dialects. This
 * checks discrete resources. A floating-point accuracy verdict belongs to
 * the suite verifier and is deliberately never emitted by this program. */
enum { LINE_LENGTH=131072, GATE_LIMIT=400000, LOCAL=10, MAX_BLOCKS=128,
       MAX_LOCAL_TERMS=64, AUX_LIMIT=50, MAX_WIRES=WIDTH+AUX_LIMIT };
typedef struct { char text[LINE_LENGTH]; char *p; } Row;
typedef struct { FILE *file; Row *row; } Reader;

static Reader open_reader(const char *path)
{
    Reader r={NULL,NULL};
    r.file=fopen(path,"rb");
    REQUIRE(r.file != NULL);
    r.row=allocate(1,sizeof(Row));
    return r;
}

static void close_reader(Reader r)
{
    REQUIRE(!ferror(r.file) && fclose(r.file)==0);
    free(r.row);
}

static int read_row(Reader r)
{
    unsigned n=0;
    for (;;) {
        const int c=fgetc(r.file);
        if (c==EOF || c=='\n') {
            if (c==EOF && !n) return 0;
            break;
        }
        REQUIRE((c>=32 && c<127) || c=='\t' || c=='\r');
        REQUIRE(n+1<LINE_LENGTH);
        r.row->text[n++]=(char)c;
    }
    r.row->text[n]='\0';
    r.row->p=r.row->text;
    return 1;
}

static char *token(Reader r)
{
    char *start=r.row->p;
    start+=strspn(start," \t\r");
    if (!*start) return NULL;
    r.row->p=start+strcspn(start," \t\r");
    if (*r.row->p) *r.row->p++='\0';
    return start;
}

static char *take(Reader r)
{
    char *s=token(r);
    REQUIRE(s != NULL);
    return s;
}

static int is(const char *s,const char *pattern)
{
    return strcmp(s,pattern)==0;
}

static unsigned get_digits(const char **s,unsigned limit)
{
    unsigned n=0;
    REQUIRE(**s>='0' && **s<='9' && limit<=100000000);
    do {
        n=n*10+(unsigned)(**s-'0');
        REQUIRE(n<=limit);
        ++*s;
    } while (**s>='0' && **s<='9');
    return n;
}

static unsigned number(const char *s,unsigned limit)
{
    const unsigned n=get_digits(&s,limit);
    REQUIRE(!*s);
    return n;
}

static char *head(Reader r,const char *key)
{
    REQUIRE(read_row(r) && is(take(r),key));
    char *s=take(r);
    REQUIRE(!token(r));
    return s;
}

static unsigned letters(const char *s)
{
    unsigned count=0;
    for (;*s;++s) {
        REQUIRE(strchr("HTtSsXYZ",*s) != NULL);
        if (*s=='T' || *s=='t') ++count;
    }
    return count;
}

/* Fixed one-wire transfer columns modulo sqrt(2), packed one bit per
 * column. A nonzero entry certifies the exact minimum T-count of that
 * word between fixed two-wire gates, up to global phase. */
typedef struct { unsigned x,y,z,t,d,lower; } Wire;
typedef struct { unsigned gates,t,lower,segments,unresolved,depth,ld; } Counts;

static void reset(Wire *w)
{
    w->x=1;
    w->y=2;
    w->z=4;
    w->t=0;
}

static void chain(Wire *w,const char *s,Counts *m)
{
    REQUIRE(letters(s)<=GATE_LIMIT);
    for (;*s;++s) {
        const unsigned x=w->x;
        ++m->gates;
        REQUIRE(m->gates<=GATE_LIMIT);
        if (*s=='T' || *s=='t') {
            w->x=x^w->y;
            w->y=w->x;
            w->z=0;
            ++w->t;
        } else if (*s=='H') {
            w->x=w->z;
            w->z=x;
        } else if (*s=='S' || *s=='s') {
            w->x=w->y;
            w->y=x;
        }
    }
}

static void flush_wire(Wire *w,Counts *m)
{
    if (w->t) {
        ++m->segments;
        m->t+=w->t;
        w->d+=w->t;
        if (w->x|w->y|w->z) {
            w->lower+=w->t;
            m->lower+=w->t;
        } else ++m->unresolved;
        m->depth=maximum(m->depth,w->d);
        m->ld=maximum(m->ld,w->lower);
    }
    reset(w);
}

static const char nmr_id[]="molecular-evolution.nmr-difluoroheptane-1t-10q-uncontrolled-t7.3-eps1e-3";
static const char kagome_id[]="lattice-evolution.hubbard-kagome-open-96q-t12.8-eps1e-3";

/* Parse exactly the one-record-per-line coefficient tables of the two
 * reference tasks. No binary floating point or tolerance is used. */
static int signed_units(const char *s)
{
    const int neg=*s=='-';
    if (neg) ++s;
    const unsigned integer=get_digits(&s,1);
    REQUIRE(*s=='.');
    ++s;
    const char *start=s;
    unsigned digits=0,n=integer;
    while (*s>='0' && *s<='9') {
        REQUIRE(digits<9);
        n=10*n+(unsigned)(*s++-'0');
        ++digits;
    }
    REQUIRE(s!=start && !*s);
    while (digits++<9) n*=10;
    REQUIRE(n && n<=1000000000);
    return neg ? -(int)n : (int)n;
}

static void exact_record(Reader r,const Hamiltonian *h,unsigned *seen,unsigned index)
{
    char *a=take(r),*b=take(r);
    const char *suffix=index+1==h->n ? "]" : "],";
    const size_t n=strlen(b),k=strlen(suffix);
    REQUIRE(!token(r) && strlen(a)==h->w+4 && n>k && is(b+n-k,suffix));
    REQUIRE(strncmp(a,"[\"",2)==0 && is(a+2+h->w,"\","));
    b[n-k]='\0';
    Key p=empty();
    FOR(i,h->w) {
        const char *alphabet="IXZY";
        const char *ch=strchr(alphabet,a[i+2]);
        REQUIRE(ch != NULL);
        set(&p,i,(unsigned)(ch-alphabet));
    }
    unsigned matches=0;
    FOR(j,h->n) if (same(h->t[j].key,p)) {
        REQUIRE(!seen[j] && h->t[j].coefficient==signed_units(b));
        ++seen[j];
        ++matches;
    }
    REQUIRE(matches==1);
}

static void exact_table(const char *file,const Hamiltonian *h,const char *id)
{
    Reader r=open_reader(file);
    unsigned seen[KTERMS]={0},ids=0,tables=0;
    REQUIRE(read_row(r) && is(take(r),"{") && !token(r));
    while (read_row(r)) {
        const char *a=take(r);
        if (is(a,"\"id\":")) {
            const char *name=take(r);
            const size_t n=strlen(id);
            REQUIRE(!ids && strlen(name)==n+3 && *name=='"' && !token(r));
            REQUIRE(strncmp(name+1,id,n)==0 && is(name+1+n,"\","));
            ++ids;
        }
        if (is(a,"\"terms\":")) {
            REQUIRE(!tables && ids && is(take(r),"[") && !token(r));
            FOR(i,h->n) {
                REQUIRE(read_row(r));
                exact_record(r,h,seen,i);
            }
            REQUIRE(read_row(r));
            const char *close=take(r);
            REQUIRE((is(close,"]") || is(close,"],")) && !token(r));
            ++tables;
        }
    }
    close_reader(r);
    REQUIRE(ids==1 && tables==1);
    FOR(i,h->n) REQUIRE(seen[i]==1);
}

static Counts read_nmr(const char *path)
{
    Reader r=open_reader(path);
    Counts m={0};
    Wire lines[10]={{0}};
    FOR(i,10) reset(lines+i);
    REQUIRE(is(head(r,"synthesis-circuit"),"2") && is(head(r,"task"),nmr_id));
    REQUIRE(is(head(r,"qubits"),"10"));
    while (read_row(r)) {
        const char *name=take(r);
        if (is(name,"CNOT") || is(name,"CZ")) {
            const unsigned p=number(take(r),9);
            const unsigned q=number(take(r),9);
            REQUIRE(p!=q && m.gates<GATE_LIMIT);
            ++m.gates;
            flush_wire(lines+p,&m);
            flush_wire(lines+q,&m);
            lines[p].d=lines[q].d=maximum(lines[p].d,lines[q].d);
            lines[p].lower=lines[q].lower=maximum(lines[p].lower,lines[q].lower);
        } else chain(lines+number(name,9),take(r),&m);
        REQUIRE(!token(r));
    }
    close_reader(r);
    FOR(i,10) flush_wire(lines+i,&m);
    REQUIRE(m.gates && m.lower<=m.t && m.ld<=m.depth && m.depth<=m.t);
    return m;
}

static void nmr_report(Counts m)
{
    printf("{\"task\":\"nmr10\",\"gates\":%u,\"T\":%u,\"D\":%u,\"T_fixed_lower\":%u,"
           "\"D_fixed_lower\":%u,\"segments\":%u,\"unresolved\":%u}\n",
           m.gates,m.t,m.depth,m.lower,m.ld,m.segments,m.unresolved);
}

/* A path through wires 0,2,4. The spectators 1 and 3 supply the two
 * Jordan-Wigner signs. Matrices below act on all 32 basis states. */
enum { NPATH=32 };
typedef struct { int v[NPATH][NPATH]; } Matrix;

static void hop_matrix(Matrix *m,unsigned i,unsigned j)
{
    REQUIRE(i<5 && j<5 && i!=j);
    const unsigned endpoints=(1u<<i)|(1u<<j);
    unsigned between=0;
    FOR(k,5) if ((i<k && k<j) || (j<k && k<i)) between|=1u<<k;
    FOR(x,NPATH) if (((x>>i)^(x>>j))&1u) {
        const unsigned y=x^endpoints;
        m->v[y][x]=2*sign_of(count64(x&between));
    }
}

static void multiply_matrix(Matrix *out,const Matrix *a,const Matrix *b)
{
    FOR(i,NPATH) FOR(j,NPATH) {
        int value=0;
        FOR(k,NPATH) value+=a->v[i][k]*b->v[k][j];
        out->v[i][j]=value;
    }
}

static void path_spectrum(unsigned l,unsigned m,unsigned r)
{
    const unsigned left=1u<<l,mid=1u<<m,right=1u<<r;
    Matrix a={0},b={0},h,square,cube,ab,ba,bracket,positive,squared;
    int trace=0,bracket_trace=0;
    hop_matrix(&a,l,m);
    hop_matrix(&b,m,r);
    multiply_matrix(&ab,&a,&b);
    multiply_matrix(&ba,&b,&a);
    FOR(i,NPATH) FOR(j,NPATH) {
        h.v[i][j]=a.v[i][j]+b.v[i][j];
        bracket.v[i][j]=ab.v[i][j]-ba.v[i][j];
    }
    multiply_matrix(&square,&h,&h);
    multiply_matrix(&cube,&square,&h);
    multiply_matrix(&positive,&bracket,&bracket);
    multiply_matrix(&squared,&positive,&positive);
    FOR(i,NPATH) {
        REQUIRE(!h.v[i][i]);
        trace+=square.v[i][i];
        bracket_trace-=positive.v[i][i];
        FOR(j,NPATH) {
            REQUIRE(h.v[i][j]==h.v[j][i] && cube.v[i][j]==8*h.v[i][j]);
            REQUIRE(bracket.v[i][j]==-bracket.v[j][i]);
            REQUIRE(squared.v[i][j]==-16*positive.v[i][j]);
        }
        /* The two eigenvectors have unnormalised amplitudes (1, +/-sqrt(2), 1)
         * on the three one-particle states. Compare the rational and radical parts. */
        REQUIRE(h.v[i][left]+h.v[i][right]==4*(int)(i==mid));
        REQUIRE(h.v[i][mid]==2*(int)(i==left || i==right));
    }
    REQUIRE(trace==128 && bracket_trace==256);
    /* In coordinates 00,10,11 -> middle,left,right, an affine isometry followed
     * backwards by a controlled H suffices. For R=Ry(pi/4),
     * R Z R^*=(Z+X)/sqrt(2) and R is Clifford-conjugate to one T.
     * Charge 2 T for the preparation and 2 T for its inverse. */
    const unsigned labels[4]={mid,left,mid^left^right,right};
    REQUIRE((labels[0]^labels[1]^labels[2]^labels[3])==0);
    FOR(i,4) FOR(j,i) REQUIRE(labels[i]!=labels[j]);
}

/* Each local target has either independent commuting terms or a
 * verified equal-coefficient five-wire path. Only the latter needs
 * a conjugation charge, booked per placement. */
typedef struct {
    unsigned n,m,count,gates,slow,t,depth,path;
    Key terms[MAX_LOCAL_TERMS];
    U gap;
    Counts local;
} Block;
typedef struct { Key data; U aux; unsigned depth,block; } Job;
typedef struct {
    Key keys[KTERMS];
    Job jobs[KTERMS];
    unsigned n,j,has_path;
} Factor;
typedef struct {
    unsigned steps,order,defined,used[MAX_BLOCKS],anc,factors,terms;
    U direct,blocks,rotations,places,block_gates,work,expansion,depth,lower;
    U direct_gap,block_gap,parity_layers,paths;
    U fixed,segments,unresolved;
} Figures;

static U minimum_gap(U a,U b)
{
    REQUIRE(b>0);
    return (!a || b<a) ? b : a;
}

/* Return a conservative 10^(-15) gap, rounding the unsigned decimal
 * coefficient down before doubling and subtracting two further units. */
static U read_gap(const char *s)
{
    if (*s=='-' || *s=='+') ++s;
    const char *start=s;
    U units=0;
    int index=0,after=0,have=0;
    while (*s && *s!='E' && *s!='e') {
        if (*s=='.') {
            REQUIRE(!after);
            after=1;
        } else {
            REQUIRE(*s>='0' && *s<='9' && have<128);
            ++have;
            if (after) ++index;
        }
        ++s;
    }
    REQUIRE(have);
    const char *end=s;
    if (*s) {
        ++s;
        const int negative=(*s=='-');
        if (*s=='-' || *s=='+') ++s;
        const int e=(int)number(s,128);
        index+=negative ? e : -e;
    }
    const int keep=have+15-index;
    REQUIRE(keep>0 && keep<=144);
    s=start;
    for (int j=0;j<keep;++j) {
        if (s!=end && *s=='.') ++s;
        REQUIRE(units<BUDGET);
        units=units*10+(s==end ? 0u : (unsigned)(*s++-'0'));
    }
    REQUIRE(units>2 && units<187499999999999ULL);
    return 2*units-2;
}

static Key pauli(const char *s,unsigned max_wire)
{
    Key p=empty();
    REQUIRE(max_wire && max_wire<=WIDTH);
    while (*s) {
        const unsigned k=*s=='X' ? 1u : *s=='Y' ? 3u : *s=='Z' ? 2u : 0u;
        REQUIRE(k);
        ++s;
        const unsigned v=get_digits(&s,max_wire-1);
        set(&p,v,k);
    }
    REQUIRE(nonzero(p));
    return p;
}

typedef struct {
    unsigned depth[LOCAL];
    Wire w[LOCAL];
    Counts count;
} LocalWord;

static void gate(Block *b,char *text,LocalWord *state)
{
    char *arg=strchr(text,':');
    REQUIRE(arg != NULL);
    *arg++='\0';
    const char *s=arg;
    const unsigned i=get_digits(&s,b->n+b->m-1);
    unsigned *d=state->depth;
    Wire *w=state->w;
    if (is(text,"CNOT") || is(text,"CZ")) {
        REQUIRE(*s==':');
        const unsigned j=number(s+1,b->n+b->m-1);
        REQUIRE(i!=j);
        d[i]=d[j]=maximum(d[i],d[j]);
        ++state->count.gates;
        flush_wire(w+i,&state->count);
        flush_wire(w+j,&state->count);
        w[i].d=w[j].d=maximum(w[i].d,w[j].d);
        w[i].lower=w[j].lower=maximum(w[i].lower,w[j].lower);
    } else {
        const int costly=is(text,"T") || is(text,"Tdg");
        REQUIRE(!*s && (costly || is(text,"H") || is(text,"X") || is(text,"Y") ||
                        is(text,"Z") || is(text,"S") || is(text,"Sdg")));
        if (costly || is(text,"H")) ++b->slow;
        if (costly) { ++b->t; ++d[i]; }
        chain(w+i,is(text,"Tdg") ? "t" : is(text,"Sdg") ? "s" : text,&state->count);
    }
    REQUIRE(b->gates<GATE_LIMIT);
    ++b->gates;
}

static void local_circuit(Reader r,Block *b)
{
    LocalWord state={0};
    FOR(i,b->n+b->m) reset(state.w+i);
    char *part=NULL;
    while ((part=token(r)) != NULL) gate(b,part,&state);
    FOR(i,b->n+b->m) {
        flush_wire(state.w+i,&state.count);
        b->depth=maximum(b->depth,state.depth[i]);
    }
    REQUIRE(b->gates==state.count.gates && b->t==state.count.t);
    REQUIRE(b->depth==state.count.depth && state.count.ld<=b->depth);
    b->local=state.count;
}

static U block_cost(const Block *b)
{
    const U N=bit64(b->n),K=bit64(b->n+b->m);
    const U n3=N*N*N,kn=K*N;
    const U eigen=(12*n3+6*kn*N+28*(22*n3+8*kn*N))/16;
    return 32*(U)b->gates+2*b->slow*kn+eigen+22*kn+256*N+b->count*N/2+1;
}

static Block read_block(Reader r)
{
    Block b={0};
    Basis basis={0};
    unsigned anticommutes=0;
    char first[160]={0};
    int equal=1;
    b.n=number(take(r),LOCAL);
    b.m=number(take(r),LOCAL);
    REQUIRE(!token(r) && b.n && b.n+b.m<=LOCAL);
    for (;;) {
        REQUIRE(read_row(r));
        char *type=take(r);
        if (is(type,"gates")) break;
        REQUIRE(is(type,"term") && b.count<MAX_LOCAL_TERMS);
        const Key p=pauli(take(r),b.n);
        FOR(i,b.count) if (odd(b.terms[i],p)) ++anticommutes;
        insert(&basis,p);
        b.terms[b.count++]=p;
        const char *angle=take(r);
        const size_t len=strlen(angle);
        REQUIRE(len<sizeof(first));
        if (b.count==1) memmove(first,angle,len+1);
        else if (!is(angle,first)) equal=0;
        b.gap=minimum_gap(b.gap,read_gap(angle));
        REQUIRE(!token(r));
    }
    REQUIRE(b.count && basis.n==b.count);
    if (anticommutes) {
        const Edge possible[3]={{0,2},{2,4},{0,4}};
        unsigned present=0;
        REQUIRE(b.n==5 && b.count==4 && equal && anticommutes==2);
        FOR(i,3) {
            unsigned matches=0;
            FOR(axis,2) {
                const Key key=hopping(possible[i].a,possible[i].b,1+2*axis);
                FOR(j,4) if (same(key,b.terms[j])) ++matches;
            }
            REQUIRE(matches==0 || matches==2);
            if (matches) ++present;
        }
        REQUIRE(present==2);
        REQUIRE(b.gap<124999999999995ULL);
        b.path=1;
    }
    local_circuit(r,&b);
    return b;
}

static void wire_list(const char *s,unsigned *list,unsigned n,unsigned a,unsigned b)
{
    REQUIRE(n<=LOCAL && a<b);
    if (!n) { REQUIRE(is(s,"-")); return; }
    FOR(i,n) {
        if (i) { REQUIRE(*s==','); ++s; }
        list[i]=get_digits(&s,b-1);
        REQUIRE(list[i]>=a);
        FOR(j,i) REQUIRE(list[j]!=list[i]);
    }
    REQUIRE(!*s);
}

static void put_term(Factor *f,Key p,const Hamiltonian *h,unsigned start)
{
    unsigned matches=0;
    FOR(k,h->n) if (same(h->t[k].key,p)) ++matches;
    REQUIRE(matches==1 && f->n<KTERMS);
    FOR(k,f->n) REQUIRE(!same(f->keys[k],p) && (k>=start || !odd(f->keys[k],p)));
    f->keys[f->n++]=p;
}

static void placement(Reader r,Figures *v,Factor *f,const Block *blocks,const Hamiltonian *h)
{
    REQUIRE(v->defined && f->j<KTERMS);
    const unsigned id=number(take(r),v->defined-1);
    const Block *b=&blocks[id];
    unsigned data[LOCAL],anc[LOCAL];
    wire_list(take(r),data,b->n,0,WIDTH);
    wire_list(take(r),anc,b->m,WIDTH,MAX_WIRES);
    REQUIRE(!token(r));
    Job job={empty(),0,b->depth,1};
    FOR(i,b->n) set(&job.data,data[i],1);
    FOR(i,b->m) {
        job.aux|=bit64(anc[i]-WIDTH);
        v->anc=maximum(v->anc,anc[i]+1-WIDTH);
    }
    const unsigned start=f->n;
    if (b->path) {
        f->has_path=1;
        ++v->paths;
    }
    FOR(i,b->count) {
        Key p=empty();
        FOR(j,b->n) set(&p,data[j],at(b->terms[i],j));
        put_term(f,p,h,start);
    }
    f->jobs[f->j++]=job;
    ++v->used[id];
    ++v->places;
    v->blocks+=b->t;
    v->fixed+=b->local.lower;
    v->unresolved+=b->local.unresolved;
    v->segments+=b->local.segments;
    v->block_gates+=b->gates;
    v->block_gap=minimum_gap(v->block_gap,b->gap);
}

static void direct(Reader r,Figures *v,Factor *f,const char *name,const Hamiltonian *h)
{
    REQUIRE(f->j<KTERMS);
    const Key p=pauli(name,WIDTH);
    put_term(f,p,h,f->n);
    v->direct_gap=minimum_gap(v->direct_gap,read_gap(take(r)));
    const char *word=take(r);
    const unsigned cost=letters(word);
    Wire w={0};
    Counts m={0};
    reset(&w);
    chain(&w,word,&m);
    flush_wire(&w,&m);
    REQUIRE(m.t==cost);
    v->fixed+=m.lower;
    v->segments+=m.segments;
    v->unresolved+=m.unresolved;
    REQUIRE(!token(r));
    const Job job={p,0,cost,0};
    f->jobs[f->j++]=job;
    ++v->rotations;
    v->direct+=cost;
}

/* Each ranked layer pays the longest job in that layer. At height h each
 * used data wire admits only one job. Each job using at least k ancillas
 * occupies one of at most floor(width/k) slots. Integrate the maximum
 * of these lower bounds over all nonzero height intervals. */
static unsigned layer_bound(const Factor *f,unsigned height,unsigned width)
{
    unsigned busy[WIDTH]={0},hist[LOCAL+1]={0},total=0,l=0;
    FOR(j,f->j) {
        const Job *a=&f->jobs[j];
        if (a->depth<height) continue;
        FOR(k,WIDTH) if (at(a->data,k)) {
            ++busy[k];
            l=maximum(l,busy[k]);
        }
        const unsigned n=count64(a->aux);
        REQUIRE(n<=LOCAL && n<=width);
        ++hist[n];
        total+=n;
    }
    if (total) {
        REQUIRE(width);
        l=maximum(l,(total+width-1)/width);
        unsigned count=0;
        for (unsigned k=LOCAL;k>0;--k) {
            count+=hist[k];
            if (count) {
                const unsigned cap=width/k;
                REQUIRE(cap);
                l=maximum(l,(count+cap-1)/cap);
            }
        }
    }
    return l;
}

static U minimum_depth(const Factor *f,unsigned width)
{
    U bound=0;
    unsigned previous=0;
    for (;;) {
        unsigned next=0;
        FOR(j,f->j) {
            const unsigned v=f->jobs[j].depth;
            if (v>previous && (!next || v<next)) next=v;
        }
        if (!next) return bound;
        bound+=(U)(next-previous)*layer_bound(f,next,width);
        previous=next;
    }
}

static U layout_cost(const Factor *f)
{
    unsigned last[MAX_WIRES]={0},layer[KTERMS]={0};
    U actual=0;
    FOR(type,2) FOR(i,f->j) {
        const Job *a=&f->jobs[i];
        if (a->block!=type) continue;
        unsigned level=0;
        FOR(k,WIDTH) if (at(a->data,k)) level=maximum(level,last[k]);
        FOR(k,AUX_LIMIT) if (a->aux&bit64(k)) level=maximum(level,last[WIDTH+k]);
        REQUIRE(level<f->j);
        FOR(k,WIDTH) if (at(a->data,k)) last[k]=level+1;
        FOR(k,AUX_LIMIT) if (a->aux&bit64(k)) last[WIDTH+k]=level+1;
        layer[level]=maximum(layer[level],a->depth);
    }
    FOR(i,f->j) actual+=layer[i];
    return actual;
}

/* Exact dictionary recurrence of the commutator work counter. Rows
 * descend so that the inputs are the unchanged previous factor's rows.
 * Every touching pair is billed, including those that commute. */
enum { AUDIT_ORDER=6 };
typedef struct { Set row[AUDIT_ORDER],temp[AUDIT_ORDER+1]; } Expansion;

static Expansion allocate_rows(unsigned p)
{
    const unsigned limit[7]={372,1476,6722,30200,146876,731576,4194304};
    Expansion a;
    REQUIRE(p && p<=AUDIT_ORDER);
    memset(&a,0,sizeof(a));
    FOR(i,p) {
        a.row[i]=make_set(limit[i]);
        a.temp[i+1]=make_set(limit[i+1]);
    }
    return a;
}

static void release_rows(Expansion *a,unsigned p)
{
    FOR(i,p) {
        release_set(a->row+i);
        release_set(a->temp+i+1);
    }
}

static U expand_step(const Set *current,const Factor *f,Set *out)
{
    U cost=(U)current->n+f->n;
    out->n=0;
    memset(out->buckets,0,(out->mask+1)*sizeof(W));
    FOR(i,current->n) {
        const Key a=current->list[i];
        FOR(j,f->n) {
            const Key b=f->keys[j];
            if (!touches(a,b)) continue;
            ++cost;
            if (odd(a,b)) remember(out,add(a,b));
        }
    }
    return cost+out->n;
}

static U expand_factor(Expansion *a,unsigned p,const Factor *f)
{
    U count=0;
    for (unsigned d=p;d>0;--d) {
        const Set *current=a->row+d-1;
        count+=current->n;
        for (unsigned q=d;q<=p && current->n;++q) {
            Set *out=a->temp+q;
            count+=expand_step(current,f,out);
            if (q<p) FOR(k,out->n) remember(a->row+q,out->list[k]);
            current=out;
        }
    }
    FOR(k,f->n) remember(a->row,f->keys[k]);
    return count;
}

static void bill(Figures *v,Expansion *a,const Factor *f,unsigned width)
{
    REQUIRE(f->j && f->n && v->terms+f->n<=20000);
    ++v->factors;
    v->terms+=f->n;
    const U actual=layout_cost(f),bound=minimum_depth(f,width);
    REQUIRE(bound<=actual);
    v->lower+=bound;
    v->depth+=actual;
    Basis rank={0};
    FOR(i,f->n) insert(&rank,f->keys[i]);
    REQUIRE(rank.n);
    v->parity_layers+=maximum(1+f->has_path,(f->n+rank.n-1)/rank.n);
    v->expansion+=expand_factor(a,v->order,f);
}

static Figures read_kagome(const char *file,const Hamiltonian *h,unsigned width,int capped)
{
    Reader r=open_reader(file);
    Figures v={0};
    const unsigned version=number(head(r,"synthesis-formula"),2);
    REQUIRE(version>=1 && is(head(r,"task"),kagome_id));
    v.steps=number(head(r,"steps"),1000000);
    v.order=number(head(r,"order"),AUDIT_ORDER);
    REQUIRE(v.steps && v.order && width<=AUX_LIMIT);
    Expansion a=allocate_rows(v.order);
    Block *blocks=allocate(MAX_BLOCKS,sizeof(Block));
    Factor *f=allocate(1,sizeof(Factor));
    unsigned active=0;
    while (read_row(r)) {
        const char *type=take(r);
        if (is(type,"block")) {
            REQUIRE(version==2 && !active && v.defined<MAX_BLOCKS);
            blocks[v.defined]=read_block(r);
            v.work+=block_cost(blocks+v.defined);
            ++v.defined;
        } else if (is(type,"factor")) {
            REQUIRE(!token(r));
            if (active) bill(&v,&a,f,width);
            f->n=0;
            f->j=0;
            f->has_path=0;
            active=1;
        } else {
            REQUIRE(active);
            if (is(type,"place")) placement(r,&v,f,blocks,h);
            else direct(r,&v,f,type,h);
        }
    }
    close_reader(r);
    REQUIRE(active && v.anc<=width);
    bill(&v,&a,f,width);
    REQUIRE(a.row[0].n==h->n);
    FOR(i,v.defined) REQUIRE(v.used[i]);
    REQUIRE(!capped || v.expansion+v.work<=MAX_WORK);
    free(f);
    free(blocks);
    release_rows(&a,v.order);
    return v;
}

static void kagome_report(Figures v)
{
    const U n=v.steps;
    printf("{\"task\":\"kagome96\",\"steps\":%u,\"p\":%u,\"ancillas\":%u,\"factors\":%u,"
           "\"terms\":%u,\"blocks\":%u,\"expansion\":%" PRIu64 ",\"block_work\":%" PRIu64
           ",\"work\":%" PRIu64 ",\"direct_T\":%" PRIu64 ",\"block_T\":%" PRIu64
           ",\"T\":%" PRIu64 ",\"D\":%" PRIu64 ",\"D_lower\":%" PRIu64
           ",\"rotations\":%" PRIu64 ",\"placements\":%" PRIu64 ",\"block_gates\":%" PRIu64
           ",\"gap_direct_e15\":%" PRIu64 ",\"gap_block_e15\":%" PRIu64
           ",\"path_placements\":%" PRIu64 ",\"independent_parity_layers_per_step_lower\":%" PRIu64
           ",\"segments\":%" PRIu64 ",\"unresolved\":%" PRIu64 ",\"T_fixed_lower\":%" PRIu64 "}\n",
           v.steps,v.order,v.anc,v.factors,v.terms,v.defined,v.expansion,v.work,
           v.work+v.expansion,n*v.direct,n*v.blocks,n*(v.direct+v.blocks),n*v.depth,
           n*v.lower,n*v.rotations,n*v.places,n*v.block_gates,v.direct_gap,v.block_gap,n*v.paths,v.parity_layers,
           n*v.segments,n*v.unresolved,n*v.fixed);
}

/* Each reported reference carries all integer parameters of the frozen
 * envelope, two separate prices and one joint price. The joint price uses
 * the residual budget only once. The overhead for the path is subtracted
 * from the lower bound. It is not a gate in the measured circuit. */
typedef struct {
    Envelope rule;
    Line words,blocks,joint;
    unsigned width,anc,definitions,factors,q;
    U expansion,block_work,block_gates,direct_t,block_t,depth,depth_floor;
    U paths,parity,word_floor,block_floor,total_floor,segments;
} Reference;

static const Reference entries[]={
    {
        {"K0",4,539,4618,527,118401877,{231297112,47676763,55608794566036,4270822377893,854213830532816}},
        {453838,85906273549383,1477596264272,14663935821,654142136,28427732},
        {633864,85906273549383,1454036579352,20737936214,664142135,40316061},
        {1087702,85906273549383,1454036579352,41475863923,684142128,70851240},
        0,0,34,65,32,
        71112899,47288978,211932644,40195386,63336812,19074132,17714774,
        383768,106,28427732,38780989,69316168,3256638
    },
    {
        {"K50",4,539,4618,521,119995297,{232251150,47700974,18149576638870,1116949751715,854872781410165}},
        {473242,125860412247128,1454425219948,10368968458,644142136,29178469},
        {624162,125860412247128,1454036579352,14663934466,654142133,38983458},
        {1097404,125860412247128,1454036579352,29327839725,674142099,70289410},
        50,3,30,65,30,
        71112899,48882398,201650680,42205856,62293308,17925523,17572478,
        383768,106,29178469,37448386,68754338,3256638
    }
};
static const Counts dense={3548,1162,1162,304,0,351,351};

/* Binary64 inputs from the independent local replays, represented
 * exactly by numerator/2^exponent. No floating-point evaluation in C.
 * Recompute every outward coefficient, the residual budgets, and
 * the final comparisons from these inputs by clearing denominators. */
typedef struct { U number; unsigned exponent; } Dyadic;
typedef struct { Dyadic term,margin; } Sample;
typedef struct {
    Dyadic f,w,b,observed,multiplier;
    Sample row[5];
} Rounding;

static const Rounding bounds[]={
    {
        {526939157225563,59}, {2722818546517347,66}, {3591351870175541,66}, {2305074454423905,61}, {281474976992131,48},
        {
            {{45,56},{1060910046849083,92}},
            {{2845,66},{7006528819792533,96}},
            {{1461612045793727,72},{195433569838487,87}},
            {{1195523197812331,75},{3805047922143651,87}},
            {{584629681535987,66},{8238728309129375,84}}
        }
    },
    {
        {4031257314993801,62}, {5734219322078353,66}, {1775331767453021,65}, {4611562493555325,62}, {281474976992131,48},
        {
            {{345,57},{8487292197207989,95}},
            {{1331,65},{3505092928568647,95}},
            {{7632517155987049,76},{1564898416049355,90}},
            {{1245165346229459,77},{7619347923764555,88}},
            {{4680644990047237,69},{8251399507062423,84}}
        }
    }
};
static const Dyadic phase[]={{4509816190734511,62},{7737125245533627,86},{4509816651903113,62}};

static Big numerator(Dyadic a,unsigned e)
{
    REQUIRE(a.exponent<=e && e<=160);
    return times(power(2,e-a.exponent),a.number);
}

static void coefficient(Sample s,Dyadic m,unsigned r,unsigned i,U tick)
{
    const unsigned e=maximum(s.term.exponent,s.margin.exponent);
    const Big x=numerator(s.term,e),t=numerator(s.margin,e);
    const Big num=times(times(times(plus(x,times(t,2)),m.number),r),UNIT);
    const Big den=times(power(2,e+m.exponent),i+1);
    REQUIRE(tick && m.exponent<64 && m.number>bit64(m.exponent));
    REQUIRE(compare(times(den,tick-1),num)<0 && compare(num,times(den,tick))<=0);
}

static void rounding_check(const Reference *ref,const Rounding *a)
{
    const unsigned e=96;
    const Big f=numerator(a->f,e),w=numerator(a->w,e),b=numerator(a->b,e);
    const Big observed=numerator(a->observed,e),sum=plus(plus(f,w),b);
    const Big den=power(2,e),z=times(f,UNIT);
    const Big unit=power(2,e-61);
    const U floor=BUDGET-ref->words.slack;
    REQUIRE(ref->rule.order+1==LENGTH(a->row));
    FOR(i,LENGTH(a->row)) coefficient(a->row[i],a->multiplier,ref->rule.r,i,ref->rule.k[i]);
    REQUIRE(compare(times(den,floor),z)<=0 && compare(z,times(den,floor+1))<0);
    REQUIRE(compare(times(sum,1000),den)<0 && compare(times(observed,1000),den)<0);
    REQUIRE(compare(observed,plus(sum,unit))<=0 && compare(sum,plus(observed,unit))<=0);
}

static Big decimal(const char *s)
{
    Big a=nat(0);
    REQUIRE(*s);
    while (*s) {
        REQUIRE(*s>='0' && *s<='9');
        a=plus(times(a,10),nat((unsigned)(*s++-'0')));
    }
    return a;
}

static void dense_accuracy(void)
{
    const unsigned e=96;
    const Big den=power(2,e),unit=power(2,e-62);
    const Big sum=plus(numerator(phase[0],e),numerator(phase[1],e));
    const Big reported=numerator(phase[2],e);
    REQUIRE(compare(times(sum,1000),den)<0 && compare(times(reported,1000),den)<0);
    REQUIRE(compare(sum,plus(reported,unit))<=0 && compare(reported,plus(sum,unit))<=0);
    /* Independent rational check at a fixed phase, supplied by the
     * ten-wire integer computation. Only the comparison is replayed. */
    const Big p=decimal("101001783308232937870839342256591555099309");
    const Big q=decimal("102831816690513969049412564020101120000000000");
    REQUIRE(compare(nat(0),p)<0 && compare(times(p,1000),q)<0);
}

static void inspect_reference(const Reference *ref)
{
    const Envelope *a=&ref->rule;
    const Line x=ref->words,y=ref->blocks,z=ref->joint;
    const U allowance=4*ref->paths;
    threshold(a);
    REQUIRE(LENGTH(entries)==LENGTH(bounds));
    FOR(i,LENGTH(entries)) if (ref==entries+i) rounding_check(ref,bounds+i);
    tangent(x);
    tangent(y);
    tangent(z);
    REQUIRE(a->work==ref->expansion+ref->block_work);
    REQUIRE(x.slack==y.slack && y.slack==z.slack && z.slack<BUDGET);
    REQUIRE(x.n+y.n==z.n && z.gap==minimum_gap(x.gap,y.gap));
    REQUIRE(!(x.n%a->r) && !(y.n%a->r) && !(ref->paths%a->r));
    REQUIRE(ref->anc<=ref->width && ref->width<=AUX_LIMIT);
    REQUIRE(ref->paths<=y.n && ref->depth_floor<=ref->depth);
    REQUIRE(!(ref->depth%a->r) && !(ref->depth_floor%a->r));
    REQUIRE(ref->depth<=ref->direct_t+ref->block_t && ref->parity>=ref->factors);
    REQUIRE(x.lower==ref->word_floor && x.lower<=ref->direct_t);
    REQUIRE(y.lower==allowance+ref->block_floor && ref->block_floor<=ref->block_t);
    REQUIRE(z.lower==allowance+ref->total_floor && ref->total_floor<=ref->direct_t+ref->block_t);
    REQUIRE(ref->total_floor>=ref->word_floor+ref->block_floor);
    REQUIRE(uniform(x.gap,ref->q,x.n)<=ref->direct_t);
    U total=x.slack;
    FOR(j,a->order+1) total+=a->k[j];
    REQUIRE(total>=BUDGET && total-BUDGET<=a->order+1);
}

static void inspect_dense(Counts m)
{
    dense_accuracy();
    REQUIRE(m.t==dense.t && m.depth==dense.depth && m.gates==dense.gates);
    REQUIRE(m.segments==dense.segments && m.unresolved==0 && m.segments<=m.t);
    REQUIRE(m.lower==m.t && m.ld==m.depth && m.depth<=m.t && m.t<=10*m.depth);
}

static void match(const char *id,const char *path,const Hamiltonian *h)
{
    if (is(id,"N10")) {
        const Counts m=read_nmr(path);
        inspect_dense(m);
        nmr_report(m);
        return;
    }
    const Reference *ref=NULL;
    FOR(i,LENGTH(entries)) if (is(id,entries[i].rule.name)) ref=entries+i;
    REQUIRE(ref != NULL);
    inspect_reference(ref);
    const Figures v=read_kagome(path,h,ref->width,1);
    const U n=v.steps;
    REQUIRE(n==ref->rule.r && v.order==ref->rule.order && v.terms==ref->rule.terms);
    REQUIRE(v.anc==ref->anc && v.factors==ref->factors && v.defined==ref->definitions);
    REQUIRE(v.expansion==ref->expansion && v.work==ref->block_work);
    REQUIRE(n*v.direct==ref->direct_t && n*v.blocks==ref->block_t);
    REQUIRE(n*v.places==ref->blocks.n && n*v.rotations==ref->words.n);
    REQUIRE(n*v.paths==ref->paths && n*v.block_gates==ref->block_gates);
    REQUIRE(n*v.depth==ref->depth && n*v.lower==ref->depth_floor);
    REQUIRE(v.direct_gap==ref->words.gap && v.block_gap==ref->blocks.gap);
    REQUIRE(v.parity_layers==ref->parity && n*v.segments==ref->segments);
    REQUIRE(!v.unresolved && v.fixed==v.direct+v.blocks);
    kagome_report(v);
}

static void measured(void)
{
    printf(",\"measured\":{");
    FOR(i,LENGTH(entries)) {
        const Reference *a=entries+i;
        inspect_reference(a);
        printf("\"%s\":{\"steps\":[%u,%u],\"work\":%" PRIu64
               ",\"block_T\":[%" PRIu64 ",%" PRIu64 "],\"direct_T\":[%" PRIu64 ",%" PRIu64
               "],\"joint_T\":[%" PRIu64 ",%" PRIu64 "],\"depth\":[%" PRIu64 ",%" PRIu64 "],"
               "\"ancillas\":%u,\"parity_floor\":%" PRIu64 "},",
               a->rule.name,a->rule.steps,a->rule.r,a->rule.work,
               a->block_floor,a->block_t,a->word_floor,a->direct_t,a->total_floor,
               a->block_t+a->direct_t,a->depth_floor,a->depth,a->anc,a->parity);
    }
    inspect_dense(dense);
    printf("\"N10\":{\"T\":[%u,%u],\"depth\":[%u,%u],\"segments\":%u}}}\n",
           dense.lower,dense.t,dense.ld,dense.depth,dense.segments);
}

static void standard(U checked,Powers p)
{
    REQUIRE(checked==50508);
    const U floor=sweep_bound(p);
    printf("{\"passed\":true,\"kagome\":{\"sites\":48,\"bonds\":81,\"colors\":4,"
           "\"terms\":372,\"short\":288,\"charges\":2,\"min_Z\":0,\"anticommuting\":1476,"
           "\"JW_disjoint\":%" PRIu64 ",\"degree_key_counts\":[",checked);
    FOR(i,6) printf("%s%u",i ? "," : "",p.size[i]);
    printf("],\"touching_pairs\":[");
    FOR(i,6) printf("%s%" PRIu64,i ? "," : "",p.touches[i]);
    printf("],\"work_lower_12_sweeps_p6\":%" PRIu64 ",\"formula_thresholds\":{",floor);
    FOR(i,LENGTH(families)) printf("%s\"%s\":%u",i ? "," : "",families[i].name,families[i].steps);
    printf("},\"direct_T_conditional\":[");
    FOR(i,LENGTH(prices)) printf("%s%" PRIu64,i ? "," : "",prices[i].lower);
    printf("]},\"nmr\":{\"terms\":54,\"charges\":[8,2],\"min_Z\":6,\"xy_width\":2,"
           "\"colors\":4,\"anticommuting\":252,\"orbits\":30,\"magnitudes\":16,"
           "\"ranks\":[10,8,8],\"parity_layers\":[3,2,2],\"pair_T_conditional\":3380},"
           "\"AND\":{\"three\":1,\"four\":3,\"split_six\":2,\"flags\":0,\"joint\":3}");
    measured();
}

int main(int argc,char **argv)
{
    Hamiltonian h={0},m={0};
    capacity_test();
    const U checked=kagome(&h);
    molecular(&m);
    path_spectrum(0,2,4);
    path_spectrum(2,0,4);
    path_spectrum(0,4,2);
    if (argc==1) {
        weights();
        inequalities();
        standard(checked,powers(&h));
    } else if (argc==2 && is(argv[1],"--tables")) {
        emit(&h,'K');
        emit(&m,'N');
    } else if (argc==4 && is(argv[1],"--hamiltonians")) {
        exact_table(argv[2],&h,kagome_id);
        exact_table(argv[3],&m,nmr_id);
        printf("{\"passed\":true,\"kagome96\":%u,\"nmr10\":%u,\"scale\":1000000000}\n",h.n,m.n);
    } else if (argc==4 && is(argv[1],"--match")) {
        match(argv[2],argv[3],&h);
    } else if (argc==3 && is(argv[1],"--nmr")) {
        nmr_report(read_nmr(argv[2]));
    } else if (argc==4 && (is(argv[1],"--kagome") || is(argv[1],"--work"))) {
        const unsigned width=number(argv[2],AUX_LIMIT);
        kagome_report(read_kagome(argv[3],&h,width,is(argv[1],"--kagome")));
    } else {
        fprintf(stderr,"usage: check [--tables | --nmr FILE | --kagome WIDTH FILE | --work WIDTH FILE |\n"
                       "              --match K0|K50|N10 FILE | --hamiltonians K.json N.json]\n");
        return EXIT_FAILURE;
    }
    REQUIRE(!ferror(stdout) && fflush(stdout)==0);
    return EXIT_SUCCESS;
}
