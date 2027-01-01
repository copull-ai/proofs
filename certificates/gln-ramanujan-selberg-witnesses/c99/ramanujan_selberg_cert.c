/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/*
 * Exact local checks for the weight-twelve discriminant, the constant
 * term obstruction and the two reflection actions. ISO C99, no floating
 * point, library integers or compiler-specific integer extensions.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { LAST = 997, DECIMAL = 40, DIM = 8, PASS = 0, REJECT = 1, INVALID = 2, FAULT = 3 };
typedef struct { uint64_t hi, lo; } Wide;
typedef struct { uint64_t tag, a, b, c, d; } Record;
typedef struct {
    int64_t tau[LAST + 1];
    uint64_t largest;
    unsigned primes, small, first;
} Book;

/* Schoolbook multiplication in base 2^32. The two middle accumulators
 * each have at most (2^32-1)^2 + (2^32-1). The high sum is exactly
 * floor(x*y/2^64) and is less than 2^64. */
static Wide product(uint64_t x, uint64_t y)
{
    const uint64_t xl = (uint32_t)x, yl = (uint32_t)y, xh = x >> 32, yh = y >> 32;
    const uint64_t ll = xl * yl;
    const uint64_t mid = xh * yl + (ll >> 32);
    const uint64_t other = xl * yh + (uint32_t)mid;
    Wide r;
    r.hi = xh * yh + (mid >> 32) + (other >> 32);
    r.lo = ((uint64_t)(uint32_t)other << 32) | (uint32_t)ll;
    return r;
}

static int less(Wide x, Wide y)
{
    return x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo);
}

static int same(Wide x, Wide y)
{
    return x.lo == y.lo && x.hi == y.hi;
}

/* Return failure before an out-of-range high limb can be written. */
static int accumulate(Wide *s, Wide a)
{
    uint64_t room = UINT64_MAX - s->lo;
    uint64_t carry = a.lo > room ? 1u : 0u;
    if (a.hi > UINT64_MAX - s->hi || carry > UINT64_MAX - s->hi - a.hi) return 0;
    s->lo = carry != 0u ? a.lo - room - 1u : s->lo + a.lo;
    s->hi += a.hi + carry;
    return 1;
}

static int difference(Wide a, Wide b, Wide *result)
{
    uint64_t borrow = a.lo < b.lo ? 1u : 0u;
    if (less(a, b)) return 0;
    result->hi = a.hi - b.hi - borrow;
    result->lo = borrow != 0u ? UINT64_MAX - (b.lo - a.lo - 1u) : a.lo - b.lo;
    return 1;
}

static char *decimal(Wide x, char text[DECIMAL])
{
    char *p = text + DECIMAL;
    *--p = '\0';
    do {
        uint64_t t = ((x.hi % 10u) << 32) | (x.lo >> 32);
        uint64_t bottom = ((t % 10u) << 32) | (uint32_t)x.lo;
        x.hi /= 10u;
        x.lo = ((t / 10u) << 32) | (bottom / 10u);
        *--p = (char)('0' + (int)(bottom % 10u));
    } while (x.hi != 0u || x.lo != 0u);
    return p;
}

static uint64_t absolute(int64_t v)
{
    return v < 0 ? (uint64_t)(-(v + 1)) + 1u : (uint64_t)v;
}

static int subtract(int64_t *a, int64_t b)
{
    if ((b < 0 && *a > INT64_MAX + b) || (b > 0 && *a < INT64_MIN + b)) return 0;
    *a -= b;
    return 1;
}

/* Multiply by (1-q^m) in descending degree. Complete one full Euler
 * product before the next pass. Guard all 11,916,144 subtractions. */
static int coefficients(Book *book)
{
    unsigned r, m, n;
    memset(book, 0, sizeof *book);
    book->tau[1] = 1;
    for (r = 0; r < 24u; ++r) {
        for (m = 1; m < LAST; ++m) {
            for (n = LAST; n > m; --n) {
                uint64_t a;
                if (!subtract(&book->tau[n], book->tau[n-m])) return 0;
                a = absolute(book->tau[n]);
                if (a > book->largest) book->largest = a;
            }
        }
    }
    return 1;
}

/* Independent coefficient test from the logarithmic derivative.
 * (n-1) tau(n) + 24 sum_{k=1}^{n-1} sigma_1(k) tau(n-k) = 0.
 * Accumulate the two signs separately without signed wide arithmetic. */
static int recurrence(const Book *book)
{
    uint64_t sigma[LAST+1] = {0};
    unsigned n, k;
    for (k = 1; k < LAST; ++k)
        for (n = k; n < LAST; n += k) sigma[n] += k;
    if (book->tau[0] != 0 || book->tau[1] != 1) return 0;
    for (n = 2; n <= LAST; ++n) {
        Wide sums[2] = {{0,0},{0,0}};
        for (k = 0; k < n; ++k) {
            int64_t t = book->tau[n-k];
            uint64_t w = k == 0u ? n - 1u : 24u * sigma[k];
            if (!accumulate(&sums[t < 0], product(absolute(t), w))) return 0;
        }
        if (!same(sums[0], sums[1])) return 0;
    }
    return 1;
}

static int prime(unsigned p)
{
    unsigned i;
    if (p < 2u) return 0;
    for (i = 2; i <= p/i; ++i) if (p % i == 0u) return 0;
    return 1;
}

/* For p <= 997 both p^5 and 4 p^6 fit in one word. */
static Wide four_power(uint64_t p)
{
    uint64_t p2 = p*p, p5 = p2*p2*p;
    return product(p5, 4u*p5*p);
}

static unsigned classify(Record r)
{
    Wide lhs = {r.a,r.b}, rhs = {r.c,r.d};
    switch (r.tag) {
    case 0: return 0;
    case 1: return r.a == 1u && r.b != 0u ? 1u : 2u;
    case 2:
        if (r.a < 2u || r.a > 29u || r.b >= UINT64_C(268435456)) return 2;
        return less(product(r.b, r.b), four_power(r.a)) ? 1u : 2u;
    case 3: return less(lhs, rhs) ? 1u : 2u;
    default: return 2;
    }
}

#ifdef CHECK_SCALAR
extern uint64_t l_Evidence_update(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
#endif

static int step(uint64_t *s, Record r)
{
    uint64_t e = classify(r);
    uint64_t t = *s > 2u ? 2u : *s;
    if (e > t) t = e;
#ifdef CHECK_SCALAR
    if (l_Evidence_update(*s, r.tag, r.a, r.b, r.c, r.d) != t) return 0;
#endif
    *s = t;
    return 1;
}

static int local_row(const Book *book, unsigned p, int print, uint64_t *state)
{
    uint64_t t = absolute(book->tau[p]);
    Wide a = product(t,t), d = four_power(p), gap;
    Record r = {3,a.hi,a.lo,d.hi,d.lo};
    if (!difference(d,a,&gap) || (gap.hi == 0 && gap.lo == 0)) return 0;
    if (!step(state,r) || *state != 1u) return 0;
    if (p <= 29u) {
        Record small = {2,p,t,0,0};
        if (d.hi != 0 || d.lo >= (UINT64_C(1) << 56)) return 0;
        if (!step(state,small) || *state != 1u) return 0;
    }
    if (print) {
        char power[DECIMAL], diff[DECIMAL];
        if (printf("%u\t%" PRId64 "\t%s\t%s\n", p,book->tau[p],
                   decimal(d,power),decimal(gap,diff)) < 0) return 0;
    }
    return 1;
}

static int local_factors(Book *book, unsigned limit)
{
    unsigned p;
    uint64_t state = 0;
    if (limit != 0u && puts("p\ttau\t4p^11\t4p^11-tau^2") < 0) return 0;
    for (p = 1; p <= LAST; ++p) {
        int isprime = prime(p);
        if (p <= 97u) {
            uint64_t t = absolute(book->tau[p]);
            if (!less(product(t,t),four_power(p))) return 0;
        }
        if (!isprime) continue;
        if (!local_row(book,p,p <= limit,&state)) return 0;
        ++book->primes;
        if (p <= 29u) ++book->small;
        if (p <= 97u) ++book->first;
    }
    return state == 1u && book->primes == 168u && book->first == 25u && book->small == 10u;
}

/* Each permutation must use every diagonal entry once. Compare the
 * cleared numerator and denominator, including a negative unit. */
static int scalings(unsigned n, unsigned j, unsigned used, int64_t num, int64_t den,
                    unsigned *count)
{
    unsigned i;
    if (j == n) {
        ++*count;
        return num == den;
    }
    for (i = 0; i < n; ++i) {
        unsigned mask = 1u << i;
        int di = i == 1u ? -2 : (int)(i+1u);
        int dj = j == 1u ? -2 : (int)(j+1u);
        if ((used & mask) == 0u &&
            !scalings(n,j+1u,used | mask,num*di,den*dj,count)) return 0;
    }
    return 1;
}

typedef struct { int x, y, z; } Chart;

static Chart point(int a, int b, int c, int d)
{
    int det = a*d - b*c;
    Chart z = {a*c+b*d, det < 0 ? -det : det, c*c+d*d};
    return z;
}

static int reflections(void)
{
    int a, b, c, d;
    unsigned seen = 0;
    for (a = -3; a <= 3; ++a) for (b = -3; b <= 3; ++b)
        for (c = -3; c <= 3; ++c) for (d = -3; d <= 3; ++d) {
            Chart z, l, r;
            if (a*d == b*c) continue;
            z = point(a,b,c,d);
            r = point(a,-b,c,-d);
            l = point(a,b,-c,-d);
            if (z.x != r.x || z.x != -l.x || z.y != r.y || z.y != l.y ||
                z.z != r.z || z.z != l.z || z.z <= 0 || z.y <= 0) return 0;
            ++seen;
        }
    return seen != 0u;
}

static int odd_mode(void)
{
    const int sine[4] = {0,1,0,-1};
    unsigned l, r, mask, x;
    /* Enumerate all second sheets, a choice of sign at each sample. */
    for (l = 0; l < 2; ++l) for (r = 0; r < 2; ++r) {
        unsigned found = 0;
        for (mask = 0; mask < 16; ++mask) {
            int ok = 1;
            for (x = 0; x < 4; ++x) {
                unsigned inv = (4u-x)%4u;
                int second = (mask & (1u << x)) != 0u ? -sine[x] : sine[x];
                if (sine[inv] != -sine[x] || sine[x]+sine[(x+2u)%4u] != 0) return 0;
                if ((r && second != sine[x]) || (l && second != sine[inv])) ok = 0;
            }
            if (ok) ++found;
        }
        if ((found == 0u) != (l && r)) return 0;
    }
    return sine[1] == 1;
}

/* Explicit products of I+B and I-B for upper right block B. */
static int unipotent(unsigned n, unsigned cut)
{
    int b[DIM][DIM] = {{0}};
    unsigned i, j, k, cells = 0;
    for (i = 0; i < cut; ++i) for (j = cut; j < n; ++j) {
        b[i][j] = (int)(i + 2u*j + 1u);
        ++cells;
    }
    if (cells != cut*(n-cut)) return 0;
    for (i = 0; i < n; ++i) for (j = 0; j < n; ++j) {
        int square = 0, plus = 0, minus = 0;
        for (k = 0; k < n; ++k) {
            int e = i == k, f = k == j;
            square += b[i][k]*b[k][j];
            plus += (e+b[i][k])*(f-b[k][j]);
            minus += (e-b[i][k])*(f+b[k][j]);
        }
        if (square != 0 || plus != (i == j) || minus != (i == j)) return 0;
    }
    return 1;
}

static int fiber(unsigned volume, unsigned dim)
{
    uint64_t count = 1, power = 1;
    unsigned i, j;
    for (i = 0; i < dim; ++i) {
        uint64_t next = 0;
        for (j = 0; j < volume; ++j) next += count;
        count = next;
        power *= volume;
    }
    return count == power && count > 0u;
}

static int ranks(void)
{
    unsigned n, i, factorial = 1;
    for (n = 1; n <= DIM; ++n) {
        unsigned count = 0;
        Record constant = {1,n,1,0,0};
        uint64_t s = 0;
        factorial *= n;
        if (!scalings(n,0,0,1,1,&count) || count != factorial) return 0;
        if (!step(&s,constant) || s != (n == 1u ? 1u : 2u)) return 0;
        for (i = 1; i < n; ++i) {
            unsigned d = i*(n-i);
            if (!unipotent(n,i) || !fiber(2,d) || !fiber(3,d)) return 0;
        }
        constant.b = 0;
        s = 0;
        if (!step(&s,constant) || s != 2u) return 0;
    }
    return 1;
}

static int boundaries(void)
{
    const uint64_t edge[] = {0,1,2,3,4,29,30,268435455,268435456,UINT64_MAX};
    const size_t count = sizeof edge / sizeof edge[0];
    size_t i, j, k, w;
    int64_t lo = INT64_MIN, hi = INT64_MAX;
    Wide all = {UINT64_MAX,UINT64_MAX}, one = {0,1}, z;
    Wide largest = {UINT64_MAX-1u,1};
    char buf[DECIMAL];
    if (subtract(&lo,1) || subtract(&hi,-1) || absolute(lo) != (UINT64_C(1)<<63)) return 0;
    if (!same(largest,product(UINT64_MAX,UINT64_MAX)) || accumulate(&all,one)) return 0;
    if (difference(one,all,&z) || !difference(largest,(Wide){0,2},&z) ||
        z.lo != UINT64_MAX || !accumulate(&z,(Wide){0,2}) || !same(z,largest)) return 0;
    if (strcmp(decimal(all,buf),"340282366920938463463374607431768211455") != 0) return 0;
    for (i = 0; i < count; ++i) for (j = 0; j < count; ++j)
        for (k = 0; k < count; ++k) for (w = 0; w < count; ++w) {
            uint64_t s = edge[i], t = edge[i];
            Record r = {edge[j],edge[k],edge[w],edge[w],edge[k]};
            if (!step(&s,r)) return 0;
            r.c = r.a;
            if (!step(&t,r)) return 0;
        }
    return 1;
}

static int claims(const Book *book, unsigned p, int64_t t)
{
    return p <= LAST && prime(p) && book->tau[p] == t;
}

static int checks(Book *book)
{
    int64_t v = book->tau[97];
    if (!claims(book,2,-24) || !claims(book,3,252) || !claims(book,97,INT64_C(75013568546)) ||
        claims(book,97,-v) || claims(book,4,book->tau[4]) || claims(book,1009,0)) return 0;
    book->tau[97] = v+1;
    if (recurrence(book)) return 0;
    book->tau[97] = v;
    return ranks() && reflections() && odd_mode() && boundaries();
}

static int number(const char *s, uint64_t *value)
{
    uint64_t v = 0;
    if (*s == '\0') return 0;
    for (; *s != '\0'; ++s) {
        unsigned d;
        if (*s < '0' || *s > '9') return 0;
        d = (unsigned)(*s-'0');
        if (v > (UINT64_MAX-d)/10u) return 0;
        v = 10u*v + d;
    }
    *value = v;
    return 1;
}

static int signed_number(const char *s, int64_t *value)
{
    int negative = *s == '-';
    uint64_t v;
    if (!number(s+negative,&v) || v > (uint64_t)INT64_MAX+(unsigned)negative) return 0;
    if (v > (uint64_t)INT64_MAX) *value = INT64_MIN;
    else *value = negative ? -(int64_t)v : (int64_t)v;
    return 1;
}

static int usage(void)
{
    fputs("Usage: cert [--self-test | --table [2..997] | --check p tau | --constant rank value]\n",stderr);
    return INVALID;
}

static int verdict(int valid)
{
    if (puts(valid ? "ACCEPT" : "REJECT") < 0) return FAULT;
    return valid ? PASS : REJECT;
}

static int command(int argc, char **argv)
{
    Book book;
    uint64_t a, b;
    unsigned limit = 0;
    int64_t t;
    int check = argc == 4 && strcmp(argv[1],"--check") == 0;
    if (argc == 4 && strcmp(argv[1],"--constant") == 0) {
        uint64_t s = 0;
        if (!number(argv[2],&a) || !number(argv[3],&b)) return usage();
        if (!step(&s,(Record){1,a,b,0,0})) return FAULT;
        return verdict(s == 1u);
    }
    if (check) {
        if (!number(argv[2],&a) || a < 2u || a > LAST || !signed_number(argv[3],&t)) return usage();
    } else if ((argc == 2 || argc == 3) && strcmp(argv[1],"--table") == 0) {
        a = LAST;
        if (argc == 3 && (!number(argv[2],&a) || a < 2u || a > LAST)) return usage();
        limit = (unsigned)a;
    } else if (argc != 1 && (argc != 2 || strcmp(argv[1],"--self-test") != 0)) return usage();
    if (!coefficients(&book) || !recurrence(&book) || !local_factors(&book,limit)) return FAULT;
    if (check) return verdict(claims(&book,(unsigned)a,t));
    if (limit != 0u) return PASS;
    if (!checks(&book)) return FAULT;
    if (printf("PASS coefficients=%u primes=%u through_97=%u through_29=%u peak=%" PRIu64 "\n",
               (unsigned)LAST,book.primes,book.first,book.small,book.largest) < 0) return FAULT;
    return PASS;
}

int main(int argc, char **argv)
{
    int result = command(argc,argv);
    if (fflush(stdout) != 0) return FAULT;
    if (result == FAULT) fputs("Exact check or output failed.\n",stderr);
    return result;
}
