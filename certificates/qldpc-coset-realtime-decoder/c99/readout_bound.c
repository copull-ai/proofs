/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Finite low-weight readout census. Each entry describes a data qubit
 * and its final detector and logical effects. Multiple rounds may use
 * different outward-rounded odds on the same detector support.
 * Every outcome of the specified weights is visited exactly once.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <ctype.h>
#include <string.h>

enum { DATA = 130, LAYERS = 16, MAX_TERMS = 55000000, LABELS = 8192 };
typedef struct { uint64_t det, obs, odds[LAYERS]; } Readout;
typedef struct { uint64_t det, sites; } Outcome;
typedef struct { uint64_t obs, sum[LAYERS], best[LAYERS]; } Class;
typedef struct {
    unsigned n, rounds, weight, minimum;
    size_t size, count, ambiguous, terms;
    Readout data[DATA];
    Outcome *outcome;
    Class *cls;
    uint64_t loss[LAYERS], pair[LAYERS], excess[LAYERS];
} Sample;

static void check(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr,"Readout rejected %s\n",why);
        exit(EXIT_FAILURE);
    }
}
static void *storage(size_t n, size_t width) {
    void *p;
    check(n && width && n <= SIZE_MAX/width,"size");
    p = calloc(n,width);
    if (!p) check(0,"storage");
    return p;
}
static uint64_t get_uint(FILE *f) {
    uint64_t z = 0;
    int c;
    do { c=fgetc(f); } while (isspace(c));
    check(isdigit(c),"numeric token");
    while (isdigit(c)) {
        unsigned a=(unsigned)(c-'0');
        check(z <= (UINT64_MAX-a)/10u,"numeric range");
        z = 10u*z+a;
        c=fgetc(f);
    }
    check(isspace(c) || c==EOF,"separator");
    return z;
}
static unsigned bounded(FILE *f, unsigned limit) {
    uint64_t u=get_uint(f);
    check(u && u<=limit,"count");
    return (unsigned)u;
}
static void load(Sample *s, FILE *f) {
    unsigned i,j;
    uint64_t n=1, total=1;
    int c;
    s->n=bounded(f,DATA);
    s->weight=bounded(f,6u);
    s->rounds=bounded(f,LAYERS);
    check(s->weight<=s->n,"maximum weight");
    for (i=1; i<=s->weight; ++i) {
        n=n*(s->n+1u-i)/i;
        total+=n;
    }
    check(total<=MAX_TERMS,"enumeration limit");
    s->size=(size_t)total;
    s->outcome=storage(s->size,sizeof *s->outcome);
    s->cls=storage(LABELS,sizeof *s->cls);
    s->minimum=13u;
    for (i=0; i<s->n; ++i) {
        s->data[i].det=get_uint(f);
        s->data[i].obs=get_uint(f);
        for (j=0; j<s->rounds; ++j) s->data[i].odds[j]=get_uint(f);
    }
    do { c=fgetc(f); } while (isspace(c));
    check(c==EOF && !ferror(f),"extra data");
    check(!fclose(f),"file close");
}
/* An invertible permutation spreads the keys for the in-place sort.
 * All comparisons use complete detector keys. */
static uint64_t order_key(uint64_t x) {
    x^=x>>29u;
    x*=UINT64_C(0xe510839d674be7c1);
    x^=x>>31u;
    return x;
}
static void generate(Sample *s, unsigned lo, unsigned left, uint64_t bits, uint64_t sites) {
    unsigned i;
    check(s->count<s->size,"outcome capacity");
    s->outcome[s->count].det=order_key(bits);
    s->outcome[s->count++].sites=sites;
    if (left==0u) return;
    for (i=lo; i<s->n; ++i)
        generate(s,i+1u,left-1u,bits^s->data[i].det,(sites<<8u)|(i+1u));
}
static unsigned digit(Outcome e, unsigned shift) {
    return (unsigned)((e.det>>shift)&255u);
}
static void group(Outcome *a, size_t n, unsigned shift) {
    size_t begin[257]={0}, next[256];
    size_t j;
    unsigned i;
    if (n<=48u) {
        for (j=1u; j<n; ++j) {
            Outcome e=a[j];
            size_t k=j;
            while (k && a[k-1u].det>e.det) { a[k]=a[k-1u]; --k; }
            a[k]=e;
        }
        return;
    }
    for (j=0; j<n; ++j) ++begin[digit(a[j],shift)+1u];
    for (i=0; i<256u; ++i) {
        begin[i+1u]+=begin[i];
        next[i]=begin[i];
    }
    for (i=0; i<256u; ++i) {
        while (next[i]<begin[i+1u]) {
            Outcome e=a[next[i]];
            unsigned v=digit(e,shift);
            if (v!=i) {
                check(next[v]<begin[v+1u],"partition");
                a[next[i]]=a[next[v]];
                a[next[v]++]=e;
            } else ++next[i];
        }
    }
    if (shift) for (i=0; i<256u; ++i) {
        size_t span=begin[i+1u]-begin[i];
        if (span>1u) group(a+begin[i],span,shift-8u);
    }
}
/* Exact high half of a 64 by 64 bit unsigned product using four
 * 32 by 32 bit products. Dropping the low half rounds down. */
static uint64_t high(uint64_t x, uint64_t y) {
    uint64_t a=x>>32u, b=(uint32_t)x, c=y>>32u, d=(uint32_t)y;
    uint64_t u=a*d+((b*d)>>32u);
    uint64_t v=b*c+(uint32_t)u;
    return a*c+(u>>32u)+(v>>32u);
}
static void increase(uint64_t *a, uint64_t b) {
    check(UINT64_MAX-*a>=b,"mass arithmetic");
    *a+=b;
}
static uint64_t logical(const Sample *s, uint64_t e) {
    uint64_t t=0;
    while (e) {
        t^=s->data[(e&255u)-1u].obs;
        e>>=8u;
    }
    return t;
}
static unsigned distance(uint64_t a, uint64_t b) {
    unsigned n=0;
    while (a || b) {
        if ((a&255u)==(b&255u)) { a>>=8u; b>>=8u; }
        else if ((a&255u)>(b&255u)) { a>>=8u; ++n; }
        else { b>>=8u; ++n; }
    }
    return n;
}
static void add_term(Sample *s, Class *c, uint64_t e) {
    unsigned j;
    uint64_t t[LAYERS];
    for (j=0; j<s->rounds; ++j) t[j]=UINT64_C(1)<<60u;
    while (e) {
        const Readout *r=&s->data[(e&255u)-1u];
        for (j=0; j<s->rounds; ++j) t[j]=high(t[j],r->odds[j]);
        e>>=8u;
    }
    for (j=0; j<s->rounds; ++j) {
        increase(&c->sum[j],t[j]);
        if (t[j]>c->best[j]) c->best[j]=t[j];
    }
}
static void record(Sample *s, size_t lo, size_t hi) {
    uint64_t first=logical(s,s->outcome[lo].sites);
    size_t i;
    unsigned k=0, j, h;
    for (i=lo+1u; i<hi; ++i)
        if (first!=logical(s,s->outcome[i].sites)) break;
    if (i==hi) return;
    ++s->ambiguous;
    s->terms+=hi-lo;
    for (i=lo; i<hi; ++i) {
        uint64_t e=s->outcome[i].sites, label=logical(s,e);
        for (h=0; h<k && s->cls[h].obs!=label; ++h) {}
        if (h==k) {
            check(k<LABELS,"class count");
            memset(&s->cls[k],0,sizeof *s->cls);
            s->cls[k++].obs=label;
        }
        add_term(s,&s->cls[h],e);
        if (label!=first) {
            unsigned w=distance(e,s->outcome[lo].sites);
            if (w<s->minimum) s->minimum=w;
        }
    }
    for (j=0; j<s->rounds; ++j) {
        uint64_t sum=0, top=0, point=0, chosen=0, loss;
        for (h=0; h<k; ++h) {
            Class *c=&s->cls[h];
            increase(&sum,c->sum[j]);
            if (top<c->sum[j]) top=c->sum[j];
            if (point<c->best[j] || (point==c->best[j] && chosen<c->sum[j])) {
                point=c->best[j];
                chosen=c->sum[j];
            }
        }
        loss=sum-top;
        increase(&s->loss[j],loss);
        increase(&s->pair[j],loss<sum/2u ? loss : sum/2u);
        increase(&s->excess[j],top-chosen);
    }
}
static void report(const Sample *s) {
    unsigned j;
    printf("{\"tested\":%zu,\"buckets\":%zu,\"terms\":%zu,\"witness\":%u,\"layers\":[",
           s->count,s->ambiguous,s->terms,s->minimum);
    for (j=0; j<s->rounds; ++j)
        printf("%s[%" PRIu64 ",%" PRIu64 ",%" PRIu64 "]",j ? ",":"",s->loss[j],s->pair[j],s->excess[j]);
    puts("]}");
}
int main(int argc, char **argv) {
    Sample s={0};
    FILE *f;
    size_t i=0;
    check(argc==2,"usage: readout table.txt");
    f=fopen(argv[1],"r");
    check(f!=NULL,"open");
    load(&s,f);
    generate(&s,0,s.weight,0,0);
    check(s.size==s.count,"count mismatch");
    group(s.outcome,s.count,56u);
    while (i<s.count) {
        size_t j=i+1u;
        while (j<s.count && s.outcome[i].det==s.outcome[j].det) ++j;
        check(j==s.count || s.outcome[j].det>s.outcome[i].det,"key order");
        if (j>i+1u) record(&s,i,j);
        i=j;
    }
    report(&s);
    free(s.cls);
    free(s.outcome);
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
