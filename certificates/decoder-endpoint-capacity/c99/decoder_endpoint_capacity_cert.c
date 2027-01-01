/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Finite rational cross-checks and fixed-grid certificate verifier.
 * Run with a five-column sample on standard input, or with "test".
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include "retention.h"

typedef struct {
    uint64_t slices,quotes,checks,sharp,cases;
} Counts;

static void require(int ok,const char *reason) {
    if (!ok) {
        fprintf(stderr,"Rejected %s\n",reason);
        exit(EXIT_FAILURE);
    }
}

static int space_byte(int c) {
    return c==' ' || c=='\n' || c=='\t' || c=='\r' || c=='\v' || c=='\f';
}

static int numeric(uint64_t *v) {
    uint64_t a=0;
    int c;
    do { c=getchar(); } while (space_byte(c));
    if (c==EOF) return 0;
    require(c>='0' && c<='9',"unsigned field");
    do {
        uint64_t t=(uint64_t)(c-'0');
        require(a<=(UINT64_MAX-t)/10u,"field overflow");
        a=a*10u+t;
        c=getchar();
    } while (c>='0' && c<='9');
    require(c==EOF || space_byte(c),"field separator");
    *v=a;
    return 1;
}

static uint64_t field(void) {
    uint64_t v=0;
    require(numeric(&v),"missing field");
    return v;
}

/* On the fixed grid, even the sum of the two left products on
 * the linear side is bounded by 15 times the squared unit. */
static uint64_t direct(uint64_t c,uint64_t t,uint64_t u,uint64_t r) {
    const uint64_t b=SCALE_UNIT;
    uint64_t limit;
    if (c>b || t>UINT32_MAX || r>b || u>c+t) return 2;
    if (t*t>b*c) return r*(b+t)<=b*b;
    limit=b+c+2u*t;
    return b*u<=(b-r)*limit;
}

static void evaluate(Counts *count,uint64_t c,uint64_t t,uint64_t u,uint64_t r) {
    uint64_t truth=direct(c,t,u,r);
    uint64_t word=l_EndpointCapacity_screen(c,t,u,r);
    require(truth==word,"word disagreement");
    ++count->checks;
}

/* The rational mean is (a*x + d*y)/(a+d). At each point the
 * reciprocal is b/(b + max(0,load-c)). No floating point is used. */
static void pair_trials(Counts *count,uint64_t b,uint64_t c,uint64_t x,uint64_t y) {
    uint64_t a,d;
    uint64_t f=x<c ? b : b+(x-c);
    uint64_t g=y<c ? b : b+(y-c);
    for (a=0;a<8;++a) for (d=0;d<8;++d) {
        uint64_t n=a+d;
        if (n) {
            uint64_t m=(a*x+d*y+n-1u)/n;
            Quotation q=offer(b,c,m);
            uint64_t paid=q.value*n*f*g;
            uint64_t allowed=b*b*(a*g+d*f);
            require(paid<=allowed,"rational pair");
            ++count->cases;
        }
    }
}

/* The tangent is exact when c*b=t*t. For u below contact put
 * u parts at contact and c+t-u parts at zero. Otherwise the
 * extremal distribution is constant. */
static void sharp_trials(Counts *count,uint64_t b,uint64_t c,uint64_t u) {
    Quotation a=offer(b,c,u);
    uint64_t t=a.witness,d=1,n=1;
    if (a.high) {
        d=b+t;
        n=b*b;
    } else if (t*t==b*c && t) {
        d=(c+t)*(b+t);
        n=b*((c+t-u)*(b+t)+u*b);
    } else if (!u) {
        n=b;
    } else return;
    require(d*a.value<=n && n<d*(a.value+1u),"sharp floor");
    ++count->sharp;
}

static void enumerate(Counts *count) {
    uint64_t b,c,x,y;
    for (b=1;b<=16;++b) {
        for (c=0;c<=b;++c) {
            for (x=0;x<=2u*b;++x) {
                sharp_trials(count,b,c,x);
                for (y=0;y<=x;++y) pair_trials(count,b,c,x,y);
            }
        }
    }
}

static uint64_t advance(uint64_t a) {
    return a*UINT64_C(6364136223846793005)+UINT64_C(1442695040888963407);
}

static void check_quote(Counts *count,uint64_t c,uint64_t u) {
    Quotation a=offer(SCALE_UNIT,c,u);
    uint64_t t=floor_contact(SCALE_UNIT,c);
    uint64_t d=SCALE_UNIT+c+2u*t;
    require(t*t<=c*SCALE_UNIT && c*SCALE_UNIT<(t+1u)*(t+1u),"square bracket");
    require(a.value<=SCALE_UNIT && certifies(c,u,a),"maximal quote");
    if (a.high) {
        uint64_t v=u-c;
        if (v>UINT64_MAX-SCALE_UNIT) require(!a.value,"large exposure");
        else require(a.value==SCALE_UNIT*SCALE_UNIT/(SCALE_UNIT+v),"curve");
    } else {
        require(a.value==SCALE_UNIT-(SCALE_UNIT*u+d-1u)/d,"line");
    }
    evaluate(count,c,a.witness,u,a.value);
    evaluate(count,c,a.witness,u,a.value+1u);
    ++count->quotes;
}

static void random_trials(Counts *count) {
    const uint64_t b=SCALE_UNIT;
    uint64_t i,key=UINT64_C(84617325);
    for (i=0;i<65536u;++i) {
        uint64_t c,t,u,r;
        key=advance(key); c=key%(b+1u);
        key=advance(key); t=key%((uint64_t)UINT32_MAX+1u);
        key=advance(key); u=key%(c+t+1u);
        key=advance(key); r=key%(b+1u);
        evaluate(count,c,t,u,r);
        check_quote(count,c,u);
        u=c+floor_contact(b,c);
        check_quote(count,c,u);
        check_quote(count,c,u+1u);
    }
}

static void boundary_trials(Counts *count) {
    const uint64_t b=SCALE_UNIT;
    const uint64_t v[]={0,1,2,b/2u,b-1u,b,b+1u,UINT32_MAX,4u*b,5u*b,
                        UINT64_MAX-b,UINT64_MAX-1u,UINT64_MAX};
    const size_t n=sizeof v/sizeof v[0];
    size_t i,j,k,m;
    for (i=0;i<n;++i) for (j=0;j<n;++j) {
        if (v[i]<=b) check_quote(count,v[i],v[j]);
        for (k=0;k<n;++k) for (m=0;m<n;++m)
            evaluate(count,v[i],v[j],v[k],v[m]);
    }
}

/* The first field is a strictly increasing observation number.
 * The sample can include explicit width rejections. */
static void read_sample(Counts *count) {
    uint64_t id,past=0;
    while (numeric(&id)) {
        uint64_t c=field();
        uint64_t t=field();
        uint64_t u=field();
        uint64_t r=field();
        Quotation a;
        require(id>past,"row order");
        require(c<=SCALE_UNIT,"slack");
        a=offer(SCALE_UNIT,c,u);
        require(t==a.witness && r==a.value,"recorded quote");
        check_quote(count,c,u);
        ++count->slices;
        past=id;
    }
    require(!ferror(stdin) && past,"input");
}

int main(int argc,char **argv) {
    Counts count={0,0,0,0,0};
    if (argc==2 && !strcmp(argv[1],"test")) {
        enumerate(&count);
        boundary_trials(&count);
        random_trials(&count);
    } else {
        require(argc==1,"arguments");
        read_sample(&count);
    }
    printf("rows=%" PRIu64 " quotes=%" PRIu64 " checks=%" PRIu64
           " sharp=%" PRIu64 " pairs=%" PRIu64 "\n",
           count.slices,count.quotes,count.checks,count.sharp,count.cases);
    return fflush(stdout) || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
