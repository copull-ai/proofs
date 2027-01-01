/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Read a sparse binary detector matrix with finite decimal priors and
 * its witness file. Exact integer arithmetic determines every decision.
 * Long double provides a separate log likelihood cross-check.
 * Rejected inputs include missing tokens and out-of-range indices.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <ctype.h>
#include <math.h>
#include <float.h>

enum { WORDS = 40, BITS = WORDS*64, GROUPS = 48, SITES = 9,
       ORANK = 10, BASE = 1000000000, LIMBS = 2688 };

static void check(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "Rejected %s\n", why);
        exit(EXIT_FAILURE);
    }
}
static void *space(size_t n, size_t size) {
    void *p;
    check(n && size && n <= SIZE_MAX / size, "allocation size");
    p = calloc(n, size);
    if (!p) check(0, "storage");
    return p;
}
static int first(FILE *f) {
    int c;
    do { c = fgetc(f); } while (c != EOF && isspace(c));
    return c;
}
static void finish(FILE *f) {
    check(first(f) == EOF && !ferror(f), "extra data or read error");
    check(fclose(f) == 0, "input close");
}
static uint64_t number(FILE *f, uint64_t limit) {
    uint64_t x = 0;
    int c = first(f);
    check(isdigit(c), "expected unsigned decimal");
    do {
        unsigned d = (unsigned)(c-'0');
        check(d <= limit && x <= (limit-d)/10u, "number out of range");
        x = 10u*x+d;
        c = fgetc(f);
    } while (isdigit(c));
    check(isspace(c) || c == EOF, "integer terminator");
    return x;
}
static unsigned small(FILE *f, unsigned limit) {
    return (unsigned)number(f, limit);
}
static uint64_t bit(unsigned i) {
    check(i < 64u, "bit position");
    return UINT64_C(1) << i;
}
static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a%b; a = b; b = t; }
    return a;
}

/* BASE digits in increasing order. Zero has length zero. All output
 * capacities are checked before writing. A product term including the
 * previous digit and carry is bounded by BASE squared minus one. */
typedef struct { unsigned n; uint32_t v[LIMBS]; } Mass;
static void set(Mass *a, uint64_t v) {
    a->n = 0;
    while (v) { a->v[a->n++] = (uint32_t)(v%BASE); v /= BASE; }
}
static void copy(Mass *a, const Mass *b) {
    if (a == b) return;
    a->n = b->n;
    memcpy(a->v, b->v, b->n*sizeof *b->v);
}
static int compare(const Mass *a, const Mass *b) {
    unsigned i = a->n;
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    while (i) {
        --i;
        if (a->v[i] != b->v[i]) return a->v[i] < b->v[i] ? -1 : 1;
    }
    return 0;
}
static void add(Mass *a, const Mass *b) {
    unsigned i;
    uint32_t carry = 0;
    for (i = 0; i < b->n || carry; ++i) {
        uint32_t v;
        check(i < LIMBS, "sum capacity");
        if (i == a->n) a->v[a->n++] = 0;
        v = a->v[i] + (i < b->n ? b->v[i] : 0u) + carry;
        carry = (uint32_t)(v >= BASE);
        a->v[i] = v - carry*BASE;
    }
}
static void subtract(Mass *a, const Mass *b) {
    unsigned i;
    uint32_t borrow = 0;
    check(compare(a,b) >= 0, "negative mass");
    for (i = 0; i < a->n; ++i) {
        uint32_t v = (i < b->n ? b->v[i] : 0u) + borrow;
        borrow = (uint32_t)(a->v[i] < v);
        a->v[i] = a->v[i] + BASE*borrow - v;
    }
    check(!borrow, "borrow");
    while (a->n && !a->v[a->n-1u]) --a->n;
}
static void multiply(Mass *out, const Mass *a, const Mass *b) {
    unsigned i;
    check(out != a && out != b && a->n + b->n <= LIMBS, "product capacity");
    out->n = a->n + b->n;
    memset(out->v, 0, out->n*sizeof *out->v);
    for (i = 0; i < a->n; ++i) {
        unsigned j;
        uint64_t carry = 0;
        for (j = 0; j < b->n; ++j) {
            uint64_t x = (uint64_t)a->v[i]*b->v[j] + out->v[i+j] + carry;
            out->v[i+j] = (uint32_t)(x%BASE);
            carry = x/BASE;
        }
        out->v[i+b->n] = (uint32_t)carry;
    }
    while (out->n && !out->v[out->n-1u]) --out->n;
}
static void scale(Mass *a, uint64_t v) {
    Mass b, t;
    set(&b,v);
    multiply(&t,a,&b);
    copy(a,&t);
}
static void expect(FILE *f, const Mass *x, const char *why) {
    unsigned i = x->n;
    int c = first(f);
    if (i == 0u) { check(c == '0',why); c = fgetc(f); }
    while (i) {
        uint32_t v = x->v[--i];
        uint32_t p = BASE/10;
        if (i+1u == x->n) while (p > 1u && p > v) p /= 10u;
        while (p) {
            check(c == '0' + (int)(v/p),why);
            v %= p;
            p /= 10u;
            c = fgetc(f);
        }
    }
    check(isspace(c) || c == EOF,why);
}
static long double log_mass(const Mass *x) {
    long double t = 0.0L;
    unsigned i = x->n, start = i > 4u ? i-4u : 0u;
    check(i > 0u, "log of zero");
    while (i > start) t = t*BASE + x->v[--i];
    return logl(t) + start*logl((long double)BASE);
}

typedef struct { uint64_t w[WORDS], label; } Key;
typedef struct { Key key; uint64_t f[2]; } Column;
typedef struct { unsigned m, d, k, unique; Column *col; } Matrix;
static void toggle(Key *x, const Key *y) {
    unsigned i;
    x->label ^= y->label;
    for (i=0; i<WORDS; ++i) x->w[i] ^= y->w[i];
}
static int same(const Key *x, const Key *y) {
    return x->label == y->label && !memcmp(x->w,y->w,sizeof x->w);
}
static int empty(const Key *x) {
    unsigned i;
    for (i=0; i<WORDS; ++i) if (x->w[i]) return 0;
    return 1;
}
static void prior(FILE *f, Column *c) {
    uint64_t p = 0, d = 1, g;
    int ch;
    check(first(f) == '0' && fgetc(f) == '.', "prior format");
    ch = fgetc(f);
    while (isdigit(ch)) {
        check(d < UINT64_C(1000000000000000000), "prior precision");
        p = 10u*p+(unsigned)(ch-'0');
        d *= 10u;
        ch = fgetc(f);
    }
    check(isspace(ch) && p && p < d, "prior");
    g = gcd64(p,d);
    c->f[0] = (d-p)/g;
    c->f[1] = p/g;
}
static void detector_set(FILE *f, Key *x, unsigned d) {
    unsigned j, last = 0, n = small(f,d);
    for (j=0; j<n; ++j) {
        unsigned v = small(f,d-1u);
        check(!j || v > last, "detector order");
        x->w[v/64u] ^= bit(v%64u);
        last = v;
    }
}
static int cmp_key(const void *p, const void *q) {
    const Key *a = *(const Key *const *)p;
    const Key *b = *(const Key *const *)q;
    return memcmp(a->w,b->w,sizeof a->w);
}
static Matrix read_matrix(FILE *f) {
    Matrix h;
    const Key **index;
    unsigned i;
    h.m = small(f,65535u);
    h.d = small(f,BITS);
    h.k = small(f,64u);
    check(h.m && h.d && h.k, "matrix dimensions");
    h.unique = 0;
    h.col = space(h.m,sizeof *h.col);
    index = space(h.m,sizeof *index);
    for (i=0; i<h.m; ++i) {
        Column *c = &h.col[i];
        c->key.label = number(f,h.k == 64u ? UINT64_MAX : bit(h.k)-1u);
        prior(f,c);
        detector_set(f,&c->key,h.d);
        check(!empty(&c->key) || !c->key.label, "silent logical fault");
        index[i] = &c->key;
    }
    finish(f);
    qsort(index,h.m,sizeof *index,cmp_key);
    for (i=0; i<h.m; ++i) {
        if (i == 0u || cmp_key(&index[i-1u],&index[i])) ++h.unique;
        else check(index[i-1u]->label == index[i]->label,"incompatible single faults");
    }
    for (i=0; i<h.m; ++i) {
        const Key *k = &h.col[i].key;
        const Key *const *hit = bsearch(&k,index,h.m,sizeof *index,cmp_key);
        check(hit && same(*hit,k), "lookup");
    }
    free(index);
    return h;
}
static unsigned low_bit(uint64_t v) {
    unsigned k = 0;
    check(v != 0u, "zero pivot");
    while (!(v&1u)) { v >>= 1u; ++k; }
    return k;
}
/* Detector pivots precede logical pivots. A single elimination then
 * updates the ranks of the detector projection and the full image. */
typedef struct { unsigned h, hl; } Ranks;
static void insert(Key *basis, Key v, Ranks *r) {
    unsigned i = 0;
    for (;;) {
        unsigned j;
        while (i < WORDS && !v.w[i]) ++i;
        if (i == WORDS && !v.label) return;
        j = i*64u + low_bit(i < WORDS ? v.w[i] : v.label);
        if (!basis[j].label && empty(&basis[j])) {
            basis[j] = v;
            ++r->hl;
            if (i < WORDS) ++r->h;
            return;
        }
        toggle(&v,&basis[j]);
    }
}
static void profiles(const Matrix *h, FILE *in) {
    Key *basis = space(BITS+64u,sizeof *basis);
    Ranks *r = space(h->m+1u,sizeof *r);
    Ranks right = {0,0}, peak = {0,0};
    unsigned i;
    for (i=0; i<h->m; ++i) {
        r[i+1u] = r[i];
        insert(basis,h->col[i].key,&r[i+1u]);
    }
    memset(basis,0,(BITS+64u)*sizeof *basis);
    i = h->m;
    while (i) {
        unsigned x,y;
        --i;
        insert(basis,h->col[i].key,&right);
        x = r[i].h + right.h - r[h->m].h;
        y = r[i].hl + right.hl - r[h->m].hl;
        if (x > peak.h) peak.h = x;
        if (y > peak.hl) peak.hl = y;
    }
    check(right.h == r[h->m].h && right.hl == r[h->m].hl, "reverse rank");
    check(small(in,h->m) == h->unique && small(in,h->d) == right.h &&
          small(in,h->d+h->k) == right.hl && small(in,h->d) == peak.h &&
          small(in,h->d+h->k) == peak.hl, "rank or width");
    printf("{\"columns\":%u,\"recovered\":%u,\"keys\":%u,\"ranks\":[%u,%u],\"peak_bits\":[%u,%u]",
           h->m,h->m,h->unique,right.h,right.hl,peak.h,peak.hl);
    free(basis);
    free(r);
}

/* Each independent group has a logical loop of central columns.
 * Some centers are also the sum of two disjoint alternative columns.
 * The loop and the triples generate an explicitly checkable subspace. */
typedef struct {
    const Column *c[3];
    unsigned count, slot;
    uint64_t triple;
} Site;
typedef struct {
    unsigned d, k, n, panels;
    uint64_t loop, label;
    const Column *cols[3*SITES];
    Site site[SITES];
} Block;
typedef struct { Mass total[2], best[2]; } Scores;
typedef struct { Scores parity[2]; } Cell;
typedef struct {
    unsigned states, ties;
    Mass sum, loss, point_loss, disagree;
} Ledger;
typedef struct { uint64_t coordinate; Mass den, signed_sum; } Bias;

static Key effect(const Block *b, uint64_t faults) {
    Key s = {{0},0};
    unsigned i;
    for (i=0; i<b->n; ++i) if (faults & bit(i)) toggle(&s,&b->cols[i]->key);
    return s;
}
static void read_block(FILE *in, const Matrix *h, unsigned char *used, Block *b, Mass *den) {
    unsigned i, rank;
    Key *basis = space(BITS+64u,sizeof *basis);
    Ranks r = {0,0};
    Key s;
    memset(b,0,sizeof *b);
    b->d = small(in,SITES);
    check(b->d > 0u,"empty group");
    b->label = number(in,UINT64_MAX);
    rank = small(in,3u*SITES);
    b->panels = small(in,64u);
    set(den,1);
    for (i=0; i<b->d; ++i) {
        Site *site = &b->site[i];
        unsigned j;
        site->count = 1u+2u*small(in,1u);
        site->slot = b->n;
        b->loop |= bit(b->n);
        for (j=0; j<site->count; ++j) {
            unsigned id = small(in,h->m-1u);
            const Column *c = &h->col[id];
            check(!used[id], "shared column");
            used[id] = 1u;
            site->c[j] = c;
            site->triple |= bit(b->n);
            b->cols[b->n++] = c;
            scale(den,c->f[0]+c->f[1]);
            insert(basis,c->key,&r);
        }
        if (site->count == 3u) {
            ++b->k;
            s = effect(b,site->triple);
            check(empty(&s) && s.label == 0u, "non-neutral replacement");
        }
    }
    s = effect(b,b->loop);
    check(empty(&s) && s.label && s.label == b->label, "logical witness");
    check(r.h == rank && r.hl == r.h+1u && b->n-r.h == b->k+1u, "restricted kernel");
    free(basis);
    expect(in,den,"denominator");
}
static void build_cell(const Site *s, Cell *cell) {
    unsigned r, y;
    for (r=0; r<=(s->count==3u ? 1u:0u); ++r) {
        Scores *sc = &cell->parity[r];
        for (y=0; y<2u; ++y) {
            Mass other;
            Mass *a = &sc->total[y], *best = &sc->best[y];
            set(a,s->c[0]->f[y]);
            if (s->count == 1u) { copy(best,a); continue; }
            scale(a,s->c[1]->f[0]);
            scale(a,s->c[2]->f[r]);
            set(&other,s->c[0]->f[1u-y]);
            scale(&other,s->c[1]->f[1]);
            scale(&other,s->c[2]->f[1u-r]);
            copy(best,compare(a,&other) >= 0 ? a : &other);
            add(a,&other);
        }
    }
}
static void record(Ledger *book, const Scores *v) {
    int a = compare(&v->total[0],&v->total[1]);
    int b = compare(&v->best[0],&v->best[1]);
    ++book->states;
    if (!a || !b) ++book->ties;
    add(&book->sum,&v->total[0]);
    add(&book->sum,&v->total[1]);
    add(&book->loss,&v->total[a<0 ? 0:1]);
    add(&book->point_loss,&v->total[b<0 ? 0:1]);
    if (a*b < 0) {
        add(&book->disagree,&v->total[0]);
        add(&book->disagree,&v->total[1]);
    }
}
static void enumerate(const Block *b, const Cell *cell, Ledger *book,
                      const Scores *v, unsigned i) {
    unsigned y, r;
    if (i == b->d) { record(book,v); return; }
    for (r=0; r<=(b->site[i].count==3u ? 1u:0u); ++r) {
        const Scores *cc = &cell[i].parity[r];
        /* Fix the last orientation to zero to quotient the logical flip. */
        for (y=0; y<=(i+1u==b->d ? 0u:1u); ++y) {
            Scores next;
            unsigned k;
            for (k=0; k<2u; ++k) {
                multiply(&next.total[k],&v->total[k],&cc->total[y^k]);
                multiply(&next.best[k],&v->best[k],&cc->best[y^k]);
            }
            enumerate(b,cell,book,&next,i+1u);
        }
    }
}
static void certify_loss(FILE *f, const Block *b, Bias *bias) {
    Cell *cells = space(b->d,sizeof *cells);
    Scores unit;
    Ledger *book = space(1,sizeof *book);
    unsigned i;
    for (i=0; i<b->d; ++i) build_cell(&b->site[i],&cells[i]);
    for (i=0; i<2u; ++i) { set(&unit.total[i],1); set(&unit.best[i],1); }
    enumerate(b,cells,book,&unit,0);
    check(bit(b->d+b->k-1u) == book->states && !compare(&book->sum,&bias->den),
          "group mass conservation");
    check(small(f,1u<<18u) == book->states && small(f,book->states) == book->ties,
          "observation counts");
    expect(f,&book->loss,"optimal loss");
    expect(f,&book->point_loss,"point loss");
    expect(f,&book->disagree,"disagreement");
    check(compare(&book->loss,&book->point_loss) <= 0,"optimality");
    copy(&bias->signed_sum,&bias->den);
    subtract(&bias->signed_sum,&book->loss);
    subtract(&bias->signed_sum,&book->loss);
    free(cells);
    free(book);
}

/* For selected syndromes, bypass the product-of-cells calculation.
 * Visit each underlying pattern. Sum in two independent number systems. */
static long double log_plus(long double a, long double b) {
    if (a < b) { long double tmp = a; a = b; b = tmp; }
    return a + log1pl(expl(b-a));
}
static uint64_t start_mask(const Block *b, uint64_t y, uint64_t r) {
    unsigned i;
    uint64_t mask = 0;
    for (i=0; i<b->d; ++i) {
        const Site *s = &b->site[i];
        if (y & bit(i)) mask |= bit(s->slot);
        if (r & bit(i)) {
            check(s->count == 3u, "parity without alternative");
            mask |= bit(s->slot+2u);
        }
    }
    return mask;
}
static long double check_panel(FILE *f, const Block *b, unsigned d) {
    uint64_t y = number(f,bit(b->d-1u)-1u);
    uint64_t r = number(f,bit(b->d)-1u);
    uint64_t base = start_mask(b,y,r);
    Key target = {{0},0};
    Scores v;
    unsigned k;
    long double worst = 0.0L;
    detector_set(f,&target,d);
    for (k=0; k<2u; ++k) {
        uint64_t t;
        long double ll = 0.0L, lbest = 0.0L, logden = 0.0L;
        unsigned j;
        set(&v.total[k],0);
        set(&v.best[k],0);
        target.label = number(f,UINT64_MAX);
        for (j=0; j<b->n; ++j)
            logden += logl((long double)(b->cols[j]->f[0]+b->cols[j]->f[1]));
        for (t=0; t<bit(b->k); ++t) {
            uint64_t mask = base ^ (k ? b->loop : 0u);
            unsigned i, a=0;
            Key s;
            Mass p;
            long double lw = 0.0L;
            for (i=0; i<b->d; ++i) if (b->site[i].count == 3u) {
                if (t & bit(a)) mask ^= b->site[i].triple;
                ++a;
            }
            s = effect(b,mask);
            check(same(&s,&target), "panel syndrome or logical effect");
            set(&p,1);
            for (i=0; i<b->n; ++i) {
                const uint64_t *u = b->cols[i]->f;
                unsigned value = (mask & bit(i)) ? 1u : 0u;
                scale(&p,u[value]);
                lw += logl((long double)u[0]/(long double)(u[0]+u[1]));
                if (value) lw += logl((long double)u[1]/(long double)u[0]);
            }
            add(&v.total[k],&p);
            if (compare(&v.best[k],&p)<0) copy(&v.best[k],&p);
            ll = t ? log_plus(ll,lw) : lw;
            if (!t || lw>lbest) lbest=lw;
        }
        expect(f,&v.total[k],"panel total");
        expect(f,&v.best[k],"panel point");
        {
            long double e = fabsl(log_mass(&v.total[k])-logden-ll);
            long double z = fabsl(log_mass(&v.best[k])-logden-lbest);
            check(isfinite(e) && isfinite(z), "finite logarithm");
            if (e>worst) worst=e;
            if (z>worst) worst=z;
        }
    }
    check(worst <= 2000000.0L*LDBL_EPSILON, "log likelihood");
    return worst;
}

typedef struct { uint64_t row[64], unit[64]; unsigned rank; } Basis;
static uint64_t express(Basis *space_in, uint64_t v) {
    uint64_t result = 0;
    while (v) {
        unsigned i = low_bit(v);
        if (!space_in->row[i]) {
            if (space_in->rank == ORANK) return 0;
            space_in->row[i] = v;
            space_in->unit[i] = bit(space_in->rank++);
        }
        v ^= space_in->row[i];
        result ^= space_in->unit[i];
    }
    return result;
}
static unsigned parity(uint64_t x) {
    unsigned v = 0;
    while (x) { x &= x-1u; v ^= 1u; }
    return v;
}
/* Sum all Fourier characters on the span of retained logical effects.
 * The input ledger uses a direct convolution to compute the same ratio. */
static void verify_global(FILE *f, const Bias *groups, unsigned n, unsigned rank) {
    Mass total, zero, prod, t, loss;
    unsigned i;
    uint64_t u;
    check(small(f,ORANK) == rank, "observable rank");
    set(&total,bit(rank));
    for (i=0; i<n; ++i) if (groups[i].coordinate) {
        multiply(&t,&total,&groups[i].den);
        copy(&total,&t);
    }
    set(&zero,0);
    for (u=0; u<bit(rank); ++u) {
        set(&prod,1);
        for (i=0; i<n; ++i) if (groups[i].coordinate) {
            const Bias *b = &groups[i];
            const Mass *v = parity(b->coordinate & u) ? &b->signed_sum : &b->den;
            multiply(&t,&prod,v);
            copy(&prod,&t);
        }
        add(&zero,&prod);
    }
    copy(&loss,&total);
    subtract(&loss,&zero);
    expect(f,&loss,"global loss");
    expect(f,&total,"global denominator");
    check(loss.n>0u,"nontrivial bound");
    printf(",\"span\":%u,\"risk\":%.15Le",rank,expl(log_mass(&loss)-log_mass(&total)));
}
static void certify(FILE *f, const Matrix *h) {
    Basis basis = {{0},{0},0};
    unsigned char *used = space(h->m,sizeof *used);
    unsigned n = small(f,GROUPS), i, panels=0, excluded=0;
    Bias *groups = space(n,sizeof *groups);
    long double error = 0.0L;
    check(n > 0u,"missing groups");
    for (i=0; i<n; ++i) {
        Block b;
        unsigned j;
        read_block(f,h,used,&b,&groups[i].den);
        groups[i].coordinate = express(&basis,b.label);
        if (!groups[i].coordinate) ++excluded;
        check(small(f,1u) == (unsigned)(groups[i].coordinate!=0u),"retained group");
        certify_loss(f,&b,&groups[i]);
        for (j=0; j<b.panels; ++j) {
            long double e = check_panel(f,&b,h->d);
            ++panels;
            if (e>error) error=e;
        }
    }
    check(panels > 0u,"missing panels");
    verify_global(f,groups,n,basis.rank);
    finish(f);
    printf(",\"groups\":%u,\"excluded\":%u,\"panels\":%u,\"max_log_error\":%.5Le,\"ok\":true}\n",
           n,excluded,panels,error);
    free(used);
    free(groups);
}
int main(int argc, char **argv) {
    Matrix matrix;
    FILE *model, *in;
    check(argc == 3, "usage: cert matrix.dat witness.case");
    model = fopen(argv[1],"r");
    check(model != NULL, "matrix file");
    matrix = read_matrix(model);
    in = fopen(argv[2],"r");
    check(in != NULL, "witness file");
    check(small(in,1u)==1u && small(in,65535u)==matrix.m &&
          small(in,BITS)==matrix.d && small(in,64u)==matrix.k, "header");
    profiles(&matrix,in);
    certify(in,&matrix);
    free(matrix.col);
    return EXIT_SUCCESS;
}
