/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/*
 * Prime-degree character products, finite subgroup accounting and a
 * single positive-weight residue test. Independent ISO C99 checker.
 * All group arithmetic below is exact and uses small finite groups.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { PASS = 0, REJECT = 1, INVALID = 2, FAULT = 3, LAST = 1024, FACTORS = 10 };
typedef struct {
    uint64_t n, d, phi, primitive, primes[FACTORS];
    unsigned used;
} Cyclic;
typedef struct { uint64_t tag, n, a, u, v, p; } Record;
typedef struct { uint64_t num, den; } Fraction;
typedef struct { uint64_t indices, images, subgroups, families; } Counts;

static uint64_t gcd(uint64_t a, uint64_t n)
{
    while (n != 0u) {
        uint64_t r = a % n;
        a = n;
        n = r;
    }
    return a;
}

/* Removing all powers of each prime makes the factors distinct.
 * The product of the first ten primes exceeds the largest allowed n. */
static int include_prime(Cyclic *c, uint64_t p)
{
    if (p < 2u || c->used >= FACTORS || c->d > c->n / p) return 0;
    c->primes[c->used++] = p;
    c->d *= p;
    c->phi = (c->phi / p) * (p - 1u);
    c->primitive *= p - 1u;
    return 1;
}

static int decompose(Cyclic *c, uint64_t n)
{
    uint64_t a = n, p;
    if (n == 0u || n > UINT32_MAX) return 0;
    c->used = 0;
    c->n = n;
    c->phi = n;
    c->d = 1;
    c->primitive = 1;
    for (p = 2; p <= a/p; ++p) {
        if (a%p != 0u) continue;
        if (!include_prime(c,p)) return 0;
        do { a /= p; } while (a%p == 0u);
    }
    if (a > 1u && !include_prime(c,a)) return 0;
    return n % c->d == 0u && c->d * c->phi == n * c->primitive;
}

/* Encode the product in the additive coordinates of the d-th roots.
 * Factor p contributes (a k mod p) times d/p for a nonzero k mod p.
 * The two conventions choose 1 and -1 independently at alternating p. */
static uint64_t exponent(const Cyclic *c, uint64_t a, unsigned twist)
{
    uint64_t sum = 0;
    unsigned i;
    for (i = 0; i < c->used; ++i) {
        uint64_t p = c->primes[i], k = ((twist >> i) & 1u) ? p - 1u : 1u;
        uint64_t term = (((a % p) * k) % p) * (c->d / p);
        sum += term;
        if (sum >= c->d) sum -= c->d;
    }
    return sum;
}

/* Tags 2 and 3 use only operands below 2^32. Even the product plus
 * one is at most (2^32-1)^2+1, strictly below 2^64. */
static uint64_t classify(Record r)
{
    if (r.tag == 0u) return 0;
    if (r.tag == 1u) return r.n != 0u && r.a == 0u ? 1u : 2u;
    if (r.n == 0u || r.n > UINT32_MAX || r.a > UINT32_MAX ||
        r.u > UINT32_MAX || r.v > UINT32_MAX) return 2;
    if (r.tag == 2u) return r.n == 1u || r.a*r.u == r.n*r.v+1u ? 1u : 2u;
    if (r.tag != 3u || r.p < 2u || r.p > UINT32_MAX) return 2;
    return r.p*r.u == r.n && r.p*r.v == r.a ? 1u : 2u;
}

#ifdef CHECK_SCALAR
extern uint64_t l_Report_update(uint64_t, uint64_t, uint64_t, uint64_t,
                                uint64_t, uint64_t, uint64_t);
#endif

static int step(uint64_t *s, Record r)
{
    uint64_t e = classify(r);
    uint64_t next = *s >= 2u ? 2u : (*s > e ? *s : e);
#ifdef CHECK_SCALAR
    if (l_Report_update(*s,r.tag,r.n,r.a,r.u,r.v,r.p) != next) return 0;
#endif
    *s = next;
    return 1;
}

/* Keep the Bezout coefficient modulo n. Each quotient and residue is
 * at most UINT32_MAX. The negative case supplies a common divisor. */
static Record certificate(uint64_t n, uint64_t a)
{
    Record out = {2,n,a,0,0,0};
    uint64_t x = n, y = a % n, u = 0, v = 1;
    if (n == 1u) return out;
    while (y != 0u) {
        uint64_t z = x % y;
        uint64_t t = (u + n - ((x/y)*v)%n) % n;
        x = y;
        y = z;
        u = v;
        v = t;
    }
    if (x != 1u) return (Record){3,n,a,n/x,a/x,x};
    out.u = u;
    if (a*u > 0u) out.v = (a*u-1u)/n;
    return out;
}

/* Direct returns by repeated addition, independent of the order formula. */
static uint64_t first_return(uint64_t d, uint64_t x)
{
    uint64_t t = 0, k = 0;
    do {
        t += x;
        if (t >= d) t -= d;
        ++k;
    } while (t != 0u && k < d);
    return t == 0u ? k : 0;
}

static int test_index(const Cyclic *c, uint64_t a, uint64_t *units)
{
    uint64_t s = 0;
    Record r = certificate(c->n,a);
    int expected = gcd(a,c->n) == 1u;
    unsigned twist;
    if (expected != (r.tag == 2u) || !step(&s,r) || s != 1u) return 0;
    if (r.tag == 2u && c->n > 1u && (r.u >= c->n || r.v >= a)) return 0;
    if (expected) ++*units;
    for (twist = 0; twist < (1u << c->used); ++twist) {
        uint64_t e = exponent(c,a,twist);
        uint64_t order = c->d / gcd(e,c->d);
        if (expected != (order == c->d)) return 0;
        if (c->d <= 64u && order != first_return(c->d,e)) return 0;
    }
    if (c->n > 1u) {
        ++r.v;
        if (!step(&s,r) || s != 2u) return 0;
        if (!step(&s,(Record){1,1,0,0,0,0}) || s != 2u) return 0;
    }
    return 1;
}

/* Each divisor b of d determines the subgroup of multiples of b.
 * Count members and primitive values directly in that subgroup. */
static int test_images(const Cyclic *c, Counts *counts)
{
    uint64_t b;
    for (b = 1; b <= c->d; ++b) {
        uint64_t i, members = 0, votes = 0;
        if (c->d % b != 0u) continue;
        for (i = 0; i < c->d; i += b) {
            ++members;
            if (gcd(i,c->d) == 1u) ++votes;
        }
        if (members != c->d/b || votes != (b == 1u ? c->primitive : 0u)) return 0;
        if (votes*c->n != members*(b == 1u ? c->phi : 0u)) return 0;
        ++counts->images;
    }
    return 1;
}

static int cyclic_checks(Counts *counts, unsigned table_limit)
{
    unsigned n;
    if (table_limit && puts("n\trad\tphi_n\tphi_rad\tfull_scaled") < 0) return 0;
    for (n = 1; n <= LAST; ++n) {
        Cyclic c;
        uint64_t a, units = 0;
        if (!decompose(&c,n)) return 0;
        for (a = 0; a < n; ++a) {
            if (!test_index(&c,a,&units)) return 0;
            ++counts->indices;
        }
        if (units != c.phi || !test_images(&c,counts)) return 0;
        if (n <= table_limit &&
            printf("%u\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                   n,c.d,c.phi,c.primitive,n*c.primitive/c.d) < 0) return 0;
    }
    return 1;
}

/* Elements of the dihedral group are r^a s^b encoded by a + n*b.
 * For n=3 this tests the six-element symmetric group. */
static unsigned multiply(unsigned n, unsigned x, unsigned y)
{
    unsigned a = x%n, b = y%n;
    unsigned sign = (x/n) ^ (y/n);
    return (a + (x >= n ? n-b : b)) % n + sign*n;
}

static uint32_t bit(unsigned x)
{
    return UINT32_C(1) << x;
}

static uint32_t span(unsigned n, unsigned x)
{
    uint32_t s = 0;
    unsigned y = 0;
    do {
        s |= bit(y);
        y = multiply(n,y,x);
    } while ((s & bit(y)) == 0u);
    return y == 0u ? s : 0u;
}

static int closed(unsigned n, uint32_t mask)
{
    unsigned i, j;
    if ((mask & 1u) == 0u) return 0;
    for (i = 0; i < 2u*n; ++i) if (mask & bit(i)) {
        for (j = 0; j < 2u*n; ++j) if (mask & bit(j)) {
            if ((mask & bit(multiply(n,i,j))) == 0u) return 0;
        }
    }
    return 1;
}

static unsigned size_of_set(uint32_t s)
{
    unsigned t = 0;
    while (s != 0u) {
        ++t;
        s &= s-1u;
    }
    return t;
}

/* Enumerate every subgroup. Check the intersection definition of the
 * generated subgroup against direct powers for each element. */
static int partition(unsigned n, Counts *counts)
{
    uint32_t mask, limit = bit(2u*n), least[16], powers[16];
    unsigned i, sum = 0, hits[16] = {0};
    for (i = 0; i < 2u*n; ++i) {
        least[i] = limit-1u;
        powers[i] = span(n,i);
    }
    for (mask = 1; mask < limit; mask += 2u) {
        Cyclic c;
        unsigned gen = 0;
        if (!closed(n,mask)) continue;
        ++counts->subgroups;
        for (i = 0; i < 2u*n; ++i) {
            if (mask & bit(i)) least[i] &= mask;
            if (powers[i] == mask) {
                ++gen;
                ++hits[i];
            }
        }
        if (!decompose(&c,size_of_set(mask)) || (gen != 0u && c.phi != gen)) return 0;
        sum += gen;
    }
    for (i = 0; i < 2u*n; ++i) if (hits[i] != 1u || least[i] != powers[i]) return 0;
    return sum == 2u*n;
}

/* For nonnegative rationals with positive denominators the sign tests
 * are exact, even if a common denominator would exceed a machine word. */
static int residue(uint64_t *s, Fraction w, Fraction r)
{
    if (w.den == 0u || r.den == 0u) return 0;
    return step(s,(Record){1,w.num,r.num,0,0,0});
}

static int families(Counts *counts)
{
    uint64_t pattern;
    /* Three terms. Four numerator choices and two denominator choices
     * per fraction give 8^6 exact families, including zero weights. */
    for (pattern = 0; pattern < UINT64_C(262144); ++pattern) {
        uint64_t x = pattern, s = 1, num = 0, den = 1;
        unsigned i;
        int valid = 1;
        for (i = 0; i < 3; ++i) {
            Fraction w = {x%4u,1u+(x/4u)%2u};
            Fraction r = {(x/8u)%4u,1u+(x/32u)%2u};
            x /= 64u;
            if (!residue(&s,w,r)) return 0;
            if (w.num == 0u) valid = 0;
            num = num*w.den*r.den + w.num*r.num*den;
            den *= w.den*r.den;
        }
        if ((s == 1u) != (valid && num == 0u)) return 0;
        ++counts->families;
    }
    return 1;
}

static int edges(void)
{
    const uint64_t cap = UINT32_MAX;
    const uint64_t words[] = {0,1,2,3,4,cap-1u,cap,cap+1u,UINT64_MAX};
    const size_t limit = sizeof words / sizeof words[0];
    size_t i,j,k,m;
    Cyclic c;
    uint64_t units = 0;
    if (decompose(&c,0) || decompose(&c,cap+1u)) return 0;
    if (!decompose(&c,cap) || !test_index(&c,cap-1u,&units) || units != 1u) return 0;
    if (!test_index(&c,cap,&units) || !test_index(&c,0,&units) || units != 1u) return 0;
    if (!decompose(&c,UINT64_C(4294967291)) || c.d != c.n || !test_index(&c,cap,&units)) return 0;
    if (!decompose(&c,UINT64_C(2147483648)) || c.d != 2u || !test_index(&c,cap,&units)) return 0;
    for (i = 0; i < limit; ++i) for (j = 0; j < limit; ++j)
        for (k = 0; k < limit; ++k) for (m = 0; m < limit; ++m) {
            uint64_t s = words[i], t = s;
            Record a = {words[j],words[k],words[m],words[m],words[k],words[k]};
            Record b = {words[j],cap,cap,words[k],words[m],words[m]};
            if (!step(&s,a) || !step(&t,b)) return 0;
        }
    return 1;
}

static int self_test(unsigned table_limit)
{
    Counts counts = {0,0,0,0};
    unsigned n;
    if (!cyclic_checks(&counts,table_limit)) return FAULT;
    if (table_limit != 0u) return PASS;
    for (n = 2; n <= 8; ++n) if (!partition(n,&counts)) return FAULT;
    if (!families(&counts) || !edges()) return FAULT;
    if (printf("PASS orders=%u indices=%" PRIu64 " images=%" PRIu64
               " subgroups=%" PRIu64 " families=%" PRIu64 "\n",
               (unsigned)LAST,counts.indices,counts.images,counts.subgroups,counts.families) < 0)
        return FAULT;
    return PASS;
}

static int digits(const char *s, const char *end, uint64_t *number)
{
    uint64_t x = 0;
    if (s == end) return 0;
    while (s != end) {
        unsigned d;
        if (*s < '0' || *s > '9') return 0;
        d = (unsigned)(*s-'0');
        if (x > (UINT64_MAX-d)/10u) return 0;
        x = 10u*x+d;
        ++s;
    }
    *number = x;
    return 1;
}

static int number(const char *s, uint64_t *value)
{
    return digits(s,s+strlen(s),value);
}

static int fraction(const char *s, Fraction *f)
{
    const char *slash = strchr(s,'/');
    f->den = 1;
    if (slash == NULL) return number(s,&f->num);
    return digits(s,slash,&f->num) && number(slash+1,&f->den) && f->den != 0u;
}

static int verdict(int valid)
{
    if (puts(valid ? "ACCEPT" : "REJECT") < 0) return FAULT;
    return valid ? PASS : REJECT;
}

static int landau(int argc, char **argv)
{
    int i;
    uint64_t s = 1;
    if (argc%2 != 0) return INVALID;
    for (i = 2; i < argc; i += 2) {
        Fraction w,r;
        if (!fraction(argv[i],&w) || !fraction(argv[i+1],&r)) return INVALID;
        if (!residue(&s,w,r)) return FAULT;
    }
    return verdict(s == 1u);
}

static int raw(char **argv)
{
    uint64_t words[7], s;
    unsigned i;
    Record r;
    for (i = 0; i < 7; ++i) if (!number(argv[2u+i],&words[i])) return INVALID;
    s = words[0];
    r = (Record){words[1],words[2],words[3],words[4],words[5],words[6]};
    if (!step(&s,r)) return FAULT;
    if (printf("%" PRIu64 "\n",s) < 0) return FAULT;
    return s == 2u ? REJECT : PASS;
}

static int image(const Cyclic *c, uint64_t step_size)
{
    uint64_t size = c->d / gcd(step_size,c->d);
    uint64_t votes = size == c->d ? c->primitive : 0u;
    uint64_t scaled = c->n*votes/size;
    if (scaled*size != c->n*votes) return FAULT;
    if (printf("rad=%" PRIu64 " size=%" PRIu64 " mask=%" PRIu64 "/%" PRIu64
               " scaled=%" PRIu64 "\n",c->d,size,votes,size,scaled) < 0) return FAULT;
    return PASS;
}

static int report(const Cyclic *c, uint64_t a, const char *claim)
{
    uint64_t e = exponent(c,a,0), s = 0;
    uint64_t order = c->d / gcd(e,c->d);
    Record r = certificate(c->n,a);
    int generator = order == c->d;
    if (!step(&s,r) || s != 1u || generator != (r.tag == 2u)) return FAULT;
    if (claim != NULL) {
        if (strcmp(claim,"yes") == 0) return verdict(generator);
        if (strcmp(claim,"no") == 0) return verdict(!generator);
        return INVALID;
    }
    if (printf("n=%" PRIu64 " a=%" PRIu64 " rad=%" PRIu64 " exponent=%" PRIu64
               " order=%" PRIu64 " generator=%s\n",c->n,a,c->d,e,order,generator?"yes":"no") < 0)
        return FAULT;
    if (printf("tag=%" PRIu64 " u=%" PRIu64 " v=%" PRIu64 " p=%" PRIu64 "\n",
               r.tag,r.u,r.v,r.p) < 0) return FAULT;
    return PASS;
}

static int command(int argc, char **argv)
{
    uint64_t n, a;
    Cyclic c;
    if (argc == 1 || (argc == 2 && strcmp(argv[1],"--self-test") == 0)) return self_test(0);
    if (argc < 2) return INVALID;
    if (strcmp(argv[1],"--landau") == 0) return landau(argc,argv);
    if (argc == 9 && strcmp(argv[1],"--step") == 0) return raw(argv);
    if (strcmp(argv[1],"--table") == 0) {
        n = LAST;
        if (argc == 3 && !number(argv[2],&n)) return INVALID;
        if (argc > 3 || n == 0u || n > LAST) return INVALID;
        return self_test((unsigned)n);
    }
    if (argc != 4 && argc != 5) return INVALID;
    if (!number(argv[2],&n) || n == 0u || n > UINT32_MAX ||
        !number(argv[3],&a) || a > UINT32_MAX) return INVALID;
    if (!decompose(&c,n)) return FAULT;
    if (argc == 4 && strcmp(argv[1],"--image") == 0) return image(&c,a);
    if (argc == 4 && strcmp(argv[1],"--cyclic") == 0) return report(&c,a,NULL);
    if (argc == 5 && strcmp(argv[1],"--claim") == 0) return report(&c,a,argv[4]);
    return INVALID;
}

int main(int argc, char **argv)
{
    int result = command(argc,argv);
    if (fflush(stdout) != 0) return FAULT;
    if (result == INVALID)
        fputs("Usage: cert [--self-test | --table [limit] | --cyclic n a | --claim n a yes|no\n"
              "             | --image n step | --landau [w r ...] | --step s tag n a u v p]\n",stderr);
    if (result == FAULT) fputs("Exact check or output failed.\n",stderr);
    return result;
}
