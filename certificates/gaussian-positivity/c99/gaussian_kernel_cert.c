/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi, Copull
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Academic, non-commercial use only. No patent license is granted.
 *
 * Gaussian moments on log coordinates, probabilists' Hermite polynomials,
 * oriented squares and a bounded observer. All test arithmetic is integral.
 * Compile and link the companion gaussian_kernel_scalar.c.
 * The default GAUSSIAN_STEP is the exported four-word function.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <inttypes.h>
#include <errno.h>

#define LIMIT UINT64_C(4294967296)
#define RADIX UINT64_C(65536)
#define COUNT(x) (sizeof(x)/sizeof((x)[0]))
enum { DEGREE=10, DIM=DEGREE+1, COEFFS=7 };

static void check(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr,"Gaussian certificate failed at %s\n",why);
        exit(EXIT_FAILURE);
    }
}

#ifndef GAUSSIAN_STEP
#define GAUSSIAN_STEP l_GaussianKernel_observe
#endif
extern uint64_t GAUSSIAN_STEP(uint64_t,uint64_t,uint64_t,uint64_t);
#define observe GAUSSIAN_STEP

/* Independent division-based oracle. It never forms an oversized product. */
static uint64_t reference(uint64_t state, uint64_t w, uint64_t a, uint64_t b) {
    uint64_t room, d;
    if (state>=LIMIT) return LIMIT;
    if (a==b) return state;
    d=a>b ? a-b : b-a;
    room=LIMIT-1u-state;
    if (d>room/d || w>=room/(d*d)) return LIMIT;
    return state+d*d*(w+1u);
}

static uint64_t sample(uint64_t *seed) {
    uint64_t x=*seed;
    x^=x<<13;
    x^=x>>7;
    x^=x<<17;
    *seed=x;
    return x;
}

static uint64_t word_tests(uint64_t *seed) {
    const uint64_t v[]={0,1,2,3,7,255,256,32767,32768,65534,65535,65536,65537,
        LIMIT-2u,LIMIT-1u,LIMIT,LIMIT+1u,UINT64_MAX/2u,UINT64_MAX-1u,UINT64_MAX};
    size_t i,j,k,l;
    uint64_t count=0;
    for (i=0;i<COUNT(v);++i) for (j=0;j<COUNT(v);++j)
        for (k=0;k<COUNT(v);++k) for (l=0;l<COUNT(v);++l) {
            uint64_t z=observe(v[i],v[j],v[k],v[l]);
            check(z==reference(v[i],v[j],v[k],v[l]),"boundary words");
            ++count;
        }
    for (i=0;i<4096;++i) {
        uint64_t s=sample(seed)%(LIMIT/2u), target=s;
        for (j=0;j<128;++j) {
            uint64_t a=sample(seed), b, w=sample(seed);
            uint64_t d=sample(seed)%(j<120?128u:RADIX+1u);
            if (j<120) w%=32u;
            if (i%2u) a%=RADIX+1u;
            b=(j==127 && i%3u==0) ? sample(seed) : (a>=d ? a-d : a+d);
            if (i%7u==0) b=a;
            target=reference(target,w,a,b);
            s=observe(s,w,a,b);
            check(s==target,"stream prefix");
            ++count;
        }
    }
    return count;
}

typedef struct {
    int64_t raw[2*DEGREE+1], weight[DIM];
    int64_t hermite[DIM][DIM], monomial[DIM][DIM];
} Forms;

/* Each mixed product is checked before signed arithmetic. */
static int64_t add(int64_t x, int64_t y) {
    check(y>=0 ? x<=INT64_MAX-y : x>=INT64_MIN-y,"signed sum bound");
    return x+y;
}
static int64_t mul(int64_t x, int64_t y) {
    int64_t u,v;
    check(x!=INT64_MIN && y!=INT64_MIN,"signed magnitude");
    u=x<0?-x:x; v=y<0?-y:y;
    check(!v || u<=INT64_MAX/v,"signed product bound");
    return x*y;
}

static void build_forms(Forms *f) {
    int i,j;
    memset(f,0,sizeof *f);
    f->raw[0]=1; f->weight[0]=1;
    f->hermite[0][0]=1; f->monomial[0][0]=1;
    for (i=2;i<=2*DEGREE;++i) f->raw[i]=mul(i-1,f->raw[i-2]);
    for (i=1;i<=DEGREE;++i) {
        f->weight[i]=mul(i,f->weight[i-1]);
        for (j=0;j<=i;++j) {
            int64_t x=j ? f->hermite[i-1][j-1] : 0;
            int64_t y=j ? f->monomial[i-1][j-1] : 0;
            if (i>1) x=add(x,mul(1-i,f->hermite[i-2][j]));
            if (j<DEGREE) y=add(y,mul(j+1,f->monomial[i-1][j+1]));
            f->hermite[i][j]=x; f->monomial[i][j]=y;
        }
    }
}

static int64_t pairing(const Forms *f, const int64_t *a, const int64_t *b, int n) {
    int i,j;
    int64_t q=0;
    for (i=0;i<n;++i) for (j=0;j<n;++j)
        q=add(q,mul(mul(a[i],b[j]),f->raw[i+j]));
    return q;
}

static unsigned moment_tests(const Forms *f) {
    int i,j,k;
    unsigned n=0;
    for (i=0;i<DIM;++i) for (j=0;j<DIM;++j) {
        int64_t h=0,inv=0;
        for (k=0;k<DIM;++k) {
            h=add(h,mul(f->weight[k],mul(f->monomial[i][k],f->monomial[j][k])));
            inv=add(inv,mul(f->hermite[i][k],f->monomial[k][j]));
        }
        check(h==f->raw[i+j],"Gaussian factorization");
        check(inv==(i==j),"unit triangular inverse");
        check(pairing(f,f->hermite[i],f->hermite[j],DIM)==(i==j?f->weight[i]:0),
              "Hermite orthogonality");
        check((i+j)%2==0 || h==0,"odd reflection");
        ++n;
    }
    return n;
}

static int64_t transform(const Forms *f, const int64_t *a, int k) {
    int i;
    int64_t sum=0;
    for (i=k;i<COEFFS;++i) sum=add(sum,mul(a[i],f->monomial[i][k]));
    return sum;
}

/* z = a + i b, w = -c + i d. Translate both arguments of each
 * difference equally before embedding small signed inputs in uint64_t. */
static unsigned gram_tests(const Forms *f, uint64_t *seed) {
    unsigned t;
    for (t=0;t<32768;++t) {
        int64_t a[COEFFS],b[COEFFS],c[COEFFS],d[COEFFS];
        int64_t norm,twice,energy=0;
        int k,equal=1;
        uint64_t state=0;
        for (k=0;k<COEFFS;++k) {
            a[k]=(int64_t)(sample(seed)%2001u)-1000;
            b[k]=(int64_t)(sample(seed)%2001u)-1000;
            c[k]=(t%5u) ? (int64_t)(sample(seed)%2001u)-1000 : b[k];
            d[k]=(t%5u) ? (int64_t)(sample(seed)%2001u)-1000 : a[k];
            if (a[k]!=d[k] || b[k]!=c[k]) equal=0;
        }
        norm=add(add(pairing(f,a,a,COEFFS),pairing(f,b,b,COEFFS)),
                 add(pairing(f,c,c,COEFFS),pairing(f,d,d,COEFFS)));
        twice=mul(2,add(pairing(f,a,d,COEFFS),pairing(f,b,c,COEFFS)));
        for (k=0;k<COEFFS;++k) {
            const int64_t shift=INT64_C(10000000);
            int64_t x=transform(f,a,k), y=transform(f,b,k);
            int64_t u=transform(f,c,k), v=transform(f,d,k);
            int64_t p=add(x,mul(-1,v)), q=add(y,mul(-1,u));
            uint64_t w=(uint64_t)f->weight[k]-1u;
            check(x>=-shift && y>=-shift && u>=-shift && v>=-shift,"translation");
            energy=add(energy,mul(f->weight[k],add(mul(p,p),mul(q,q))));
            state=observe(state,w,(uint64_t)add(x,shift),(uint64_t)add(v,shift));
            state=observe(state,w,(uint64_t)add(y,shift),(uint64_t)add(u,shift));
            check(state==((uint64_t)energy<LIMIT?(uint64_t)energy:LIMIT),"modal observer");
        }
        check(norm==add(twice,energy) && energy>=0,"oriented Gram identity");
        check((energy==0)==equal,"strict positivity");
    }
    return t;
}

static unsigned reflection_tests(void) {
    int64_t scale;
    unsigned count=0;
    for (scale=1;scale<=256;scale*=2) {
        int64_t a;
        for (a=0;a<=scale;++a) {
            int64_t y;
            for (y=-64;y<=64;++y) {
                int64_t d=scale-a;
                int64_t norm=a*a+2*y*y+d*d, det=a*d+y*y;
                int64_t e=norm-2*det;
                check(e==(2*a-scale)*(2*a-scale) && (e==0)==(2*a==scale),
                    "reflected pair");
                check(observe(0,0,(uint64_t)a,(uint64_t)d)==(uint64_t)e,"degree zero");
                ++count;
            }
        }
    }
    return count;
}

/* Truth-table CNF. A Boolean pair represents each signed coefficient.
 * Retain only nonzero polynomials whose quadratic form is not positive. */
static int keep(unsigned row, int fourth) {
    int c[3],k;
    for (k=0;k<3;++k) {
        c[k]=(int)(row&1u)-(int)((row>>1)&1u); row>>=2;
    }
    return (c[0] || c[1] || c[2]) &&
       c[0]*c[0]+c[1]*c[1]+2*c[0]*c[2]+fourth*c[2]*c[2]<=0;
}

static void counterexample_cnf(int fourth) {
    unsigned row,k,clauses=0;
    for (row=0;row<64;++row) if (!keep(row,fourth)) ++clauses;
    printf("c signed coefficients in order a+ a- b+ b- c+ c-, moment4=%d\n",fourth);
    printf("p cnf 6 %u\n",clauses);
    for (row=0;row<64;++row) if (!keep(row,fourth)) {
        for (k=0;k<6;++k) printf("%s%u ",(row>>k)&1u?"-":"",k+1u);
        puts("0");
    }
}

static uint64_t parse_word(const char *s) {
    char *end=NULL;
    uintmax_t n;
    check(*s>='0' && *s<='9',"unsigned decimal argument");
    errno=0; n=strtoumax(s,&end,10);
    check(!errno && end && !*end && n<=UINT64_MAX,"unsigned decimal range");
    return (uint64_t)n;
}

/* Signed power columns on -3,...,3. Magnitudes are at most 729.
 * Every dot product is bounded by 7*5*729. Both routes to the
 * quadratic form are bounded in absolute value by 7*720*(7*5*729)^2.
 * For the independent null-vector test replace 5 by 20. */
enum { NODES=7 };
typedef struct {
    int64_t column[NODES][NODES], kernel[NODES][NODES], weight[NODES];
} Lattice;

typedef struct {
    uint64_t nonzero, minimum, minimizers;
    int witness[NODES];
} Survey;

static void make_lattice(Lattice *l, int mellin) {
    int i,j,r;
    l->weight[NODES-1]=1;
    for (r=NODES-1;r>0;--r) l->weight[r-1]=(mellin?r:2)*l->weight[r];
    for (i=0;i<NODES;++i) {
        l->column[i][0]=1;
        for (r=1;r<NODES;++r) l->column[i][r]=(i-3)*l->column[i][r-1];
    }
    for (i=0;i<NODES;++i) for (j=0;j<NODES;++j) {
        int64_t z=0;
        for (r=0;r<NODES;++r)
            z+=l->weight[r]*l->column[i][r]*l->column[j][r];
        l->kernel[i][j]=z;
    }
}

static int64_t column_value(const Lattice *l, const int *v, int r) {
    int i;
    int64_t value=0;
    for (i=0;i<NODES;++i) value+=v[i]*l->column[i][r];
    return value;
}

static uint64_t lattice_energy(const Lattice *l, const int *v) {
    int i,j;
    int64_t q=0, e=0;
    uint64_t s=0;
    for (i=0;i<NODES;++i) {
        int64_t z=column_value(l,v,i), w=l->weight[i];
        for (j=0;j<NODES;++j) q+=v[i]*l->kernel[i][j]*v[j];
        e+=w*z*z;
        s=observe(s,(uint64_t)w-1u,(uint64_t)(z<0?-z:z),0);
    }
    check(e==q && q>=0,"sampled kernel expansion");
    check(s==((uint64_t)q<LIMIT?(uint64_t)q:LIMIT),"sampled kernel readout");
    return (uint64_t)q;
}

static void survey(Survey *t, const Lattice *l, int *v, int i, int nonzero) {
    if (i<NODES) {
        int a;
        for (a=-5;a<=5;++a) {
            v[i]=a;
            survey(t,l,v,i+1,nonzero || a);
        }
    } else {
        uint64_t q=lattice_energy(l,v);
        check((q>0)==nonzero,"sampled strict positivity");
        if (!nonzero) return;
        ++t->nonzero;
        if (q<t->minimum) {
            t->minimum=q;
            t->minimizers=0;
            memcpy(t->witness,v,sizeof t->witness);
        }
        if (q==t->minimum) ++t->minimizers;
    }
}

static Survey lattice_tests(int mellin) {
    const int difference[NODES]={1,-6,15,-20,15,-6,1};
    Lattice l;
    Survey t={0,UINT64_MAX,0,{0}};
    int v[NODES],i;
    make_lattice(&l,mellin);
    if (mellin) {
        int factorial=1;
        for (i=0;i<NODES;++i) {
            if (i) factorial*=i;
            check(factorial*l.weight[i]==720,"Hermite duality");
        }
    }
    for (i=0;i<NODES-1;++i)
        check(!column_value(&l,difference,i),"six modes have a null vector");
    check(lattice_energy(&l,difference)==UINT64_C(518400),"seventh mode separates");
    survey(&t,&l,v,0,0);
    check(t.nonzero==UINT64_C(19487170),"lattice cardinality");
    return t;
}

static void report_lattice(const Survey *t, int mellin) {
    int i;
    printf("\"%s\":{\"nodes\":[-3,-2,-1,0,1,2,3],"
           "\"weights\":[%s],\"box_radius\":5,"
           "\"nonzero\":%" PRIu64 ",\"minimum\":%" PRIu64 ","
           "\"minimizers\":%" PRIu64 ",\"first\":[",mellin?"mellin":"sampled",
           mellin?"720,720,360,120,30,6,1":"64,32,16,8,4,2,1",
           t->nonzero,t->minimum,t->minimizers);
    for (i=0;i<NODES;++i) printf("%s%d",i?",":"",t->witness[i]);
    printf("],\"degree_five_null\":[1,-6,15,-20,15,-6,1]}%s",mellin?"}\n":",");
}

/* Independent four-point test. Each signed coefficient is in [-60,60].
 * Packing squares into four base-65536 digits is exact, with no lane carry. */
static void parseval_point(int a, int b, int c, int d) {
    int m[4]={a+b+c+d,a+b-c-d,a-b+c-d,a-b-c+d};
    uint64_t expected=(uint64_t)(4*(a*a+b*b+c*c+d*d));
    uint64_t digits=0, energy=0;
    int i;
    for (i=0;i<4;++i) {
        uint64_t x=(uint64_t)(m[i]<0?-m[i]:m[i]);
        uint64_t lane=observe(0,0,x,0);
        check(lane==x*x && lane<RADIX,"Hadamard lane");
        digits=RADIX*digits+lane;
        energy=observe(energy,0,x,0);
    }
    check(energy==expected && energy<=3600,"Hadamard Parseval");
    for (i=3;i>=0;--i) {
        check(digits%RADIX==(uint64_t)(m[i]*m[i]),"lane recovery");
        digits/=RADIX;
    }
    check(!digits,"packing width");
}

static unsigned parseval_tests(void) {
    int a,b,c,d;
    unsigned count=0;
    for (a=-15;a<=15;++a) for (b=-15;b<=15;++b)
        for (c=-15;c<=15;++c) for (d=-15;d<=15;++d) {
            parseval_point(a,b,c,d);
            ++count;
        }
    return count;
}

int main(int argc, char **argv) {
    if (argc==2 && !strcmp(argv[1],"--cnf")) counterexample_cnf(3);
    else if (argc==2 && !strcmp(argv[1],"--control-cnf")) counterexample_cnf(1);
    else if (argc==6 && !strcmp(argv[1],"--step")) {
        uint64_t s=parse_word(argv[2]), w=parse_word(argv[3]);
        uint64_t a=parse_word(argv[4]), b=parse_word(argv[5]);
        uint64_t z=observe(s,w,a,b);
        check(z==reference(s,w,a,b),"requested step");
        printf("{\"reading\":%" PRIu64 ",\"at_or_above_limit\":%s}\n",
               z,z==LIMIT?"true":"false");
    } else if (argc==1) {
        Forms f;
        Survey t=lattice_tests(0), u=lattice_tests(1);
        uint64_t seed=UINT64_C(0x56728ca98bf36a9d), words;
        unsigned entries,polynomials,reflected;
        build_forms(&f);
        entries=moment_tests(&f);
        polynomials=gram_tests(&f,&seed);
        reflected=reflection_tests();
        words=word_tests(&seed);
        printf("{\"schema\":\"copull.gaussian-check/1\",\"ok\":true,"
               "\"max_degree\":%d,\"gram_entries\":%u,\"polynomial_quads\":%u,"
               "\"reflected_pairs\":%u,\"word_steps\":%" PRIu64 ","
               "\"modal_steps\":%u,\"limit\":%" PRIu64 ",",
               DEGREE,entries,polynomials,reflected,words,polynomials*2u*COEFFS,LIMIT);
        printf("\"hadamard_points\":%u,",parseval_tests());
        report_lattice(&t,0);
        report_lattice(&u,1);
    } else {
        fputs("usage: gaussian_kernel_cert [--step STATE WEIGHT_MINUS_ONE A B | --cnf | --control-cnf]\n",stderr);
        return EXIT_FAILURE;
    }
    return fflush(stdout) || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
