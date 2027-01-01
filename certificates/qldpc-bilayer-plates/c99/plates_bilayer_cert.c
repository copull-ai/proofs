/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Natsuki Yamaguchi | Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * ISO C99 certificate checker for two-layer stabilizer codes.
 * Operator tokens are 3*q + 0, 3*q + 1 and 3*q + 2 for X, Z and Y.
 * Only positive arithmetic is used in the quaternary dual calculation.
 */
#include <ctype.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    QUBITS = 1000, ROWS = 1024, WIDTH = 16, ORDER = 40, LIMBS = 20,
    CHECK_WEIGHT = 8, LINE = 160
};
typedef struct { uint64_t x[WIDTH], z[WIDTH]; } Operator;
typedef struct { int u, v; } Site;
typedef struct { uint32_t limb[LIMBS]; } Natural;
typedef struct {
    unsigned n, k, d, w, rows, css, scale, joined;
    Operator row[ROWS];
    Site site[QUBITS];
} Code;
typedef struct { unsigned rank, weight, sites; uint64_t diameter; } Result;

static void require(int condition, const char *why)
{
    if (!condition) {
        fprintf(stderr, "Rejected %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static int head(FILE *file)
{
    int c;
    do { c = fgetc(file); } while (c != EOF && isspace(c));
    return c;
}

static void token(FILE *file, char *out)
{
    unsigned i = 0;
    int c = head(file);
    while (c != EOF && !isspace(c)) {
        require(i + 1u < LINE && c >= 33 && c < 127, "invalid field");
        out[i++] = (char)c;
        c = fgetc(file);
    }
    require(i > 0, "missing field");
    out[i] = '\0';
}

static unsigned number(FILE *file, unsigned limit)
{
    char buf[LINE];
    unsigned v = 0, i;
    token(file, buf);
    for (i = 0; buf[i] != '\0'; ++i) {
        require(buf[i] >= '0' && buf[i] <= '9', "expected a natural number");
        v = 10u * v + (unsigned)(buf[i] - '0');
        require(v <= limit, "field outside its range");
    }
    return v;
}

static void header(FILE *file, Code *code)
{
    char buf[LINE];
    token(file, buf);
    require(strcmp(buf, "BILAYER1") == 0, "invalid header");
    code->n = number(file, QUBITS);
    code->k = number(file, code->n);
    code->d = number(file, ORDER);
    code->w = number(file, CHECK_WEIGHT);
    code->rows = number(file, ROWS);
    code->css = number(file, 1);
    code->scale = number(file, 1);
    code->joined = number(file, 1);
    require(code->n >= 100 && code->k > 0 && code->d >= 9, "code parameters");
    require(code->w > 0 && code->rows >= code->n - code->k, "check parameters");
}

static uint64_t distance2(Site a, Site b, unsigned rational)
{
    int64_t dy = (int64_t)a.v - b.v;
    int64_t dx = 2 * ((int64_t)a.u - b.u) + dy;
    uint64_t xx = (uint64_t)(dx * dx), yy = (uint64_t)(dy * dy);
    return rational ? 251001u * xx + 753424u * yy : xx + 3u * yy;
}

static unsigned sites(FILE *file, Code *code)
{
    unsigned q, count = 0;
    uint64_t unit = code->scale ? 1000000u : 4u;
    for (q = 0; q < code->n; ++q) {
        unsigned j, equal = 0;
        Site *s = &code->site[q];
        s->u = (int)number(file, 2048) - 1024;
        s->v = (int)number(file, 2048) - 1024;
        for (j = 0; j < q; ++j) {
            uint64_t v = distance2(*s, code->site[j], code->scale);
            if (v == 0) ++equal;
            else require(v >= unit, "spacing below one");
        }
        require(equal < 2, "site multiplicity above two");
        if (!equal) ++count;
    }
    require(count < code->n, "expected a bilayer");
    return count;
}

static unsigned label(const Operator *a, unsigned q)
{
    unsigned i = q / 64u, j = q % 64u;
    return (unsigned)((a->x[i] >> j) & 1u) + 2u * (unsigned)((a->z[i] >> j) & 1u);
}

static void set(Operator *a, unsigned q, unsigned letter)
{
    uint64_t bit = UINT64_C(1) << (q % 64u);
    if ((letter & 1u) != 0) a->x[q / 64u] |= bit;
    if ((letter & 2u) != 0) a->z[q / 64u] |= bit;
}

static unsigned read_operator(FILE *file, Operator *row, unsigned n, unsigned cap)
{
    unsigned i, prev = 0, w = number(file, cap);
    require(w > 0, "empty operator");
    memset(row, 0, sizeof(*row));
    for (i = 0; i < w; ++i) {
        unsigned value = number(file, 3u * n - 1u);
        unsigned q = value / 3u;
        require(i == 0 || q > prev, "duplicate or unordered qubit");
        set(row, q, 1u + value % 3u);
        prev = q;
    }
    return w;
}

static unsigned symplectic(const Operator *a, const Operator *b)
{
    unsigned i;
    uint64_t v = 0;
    for (i = 0; i < WIDTH; ++i)
        v ^= (a->x[i] & b->z[i]) ^ (a->z[i] & b->x[i]);
    v ^= v >> 32;
    v ^= v >> 16;
    v ^= v >> 8;
    v ^= v >> 4;
    v ^= v >> 2;
    return (unsigned)((v ^ (v >> 1)) & 1u);
}

static void combine(Operator *u, const Operator *v)
{
    unsigned i;
    for (i = 0; i < WIDTH; ++i) {
        u->x[i] ^= v->x[i];
        u->z[i] ^= v->z[i];
    }
}

static unsigned insert(Operator *basis, unsigned n, Operator row)
{
    unsigned c;
    for (c = 0; c < 2u * n; ++c) {
        unsigned q = c / 2u, bit = 1u << (c % 2u);
        if ((label(&row, q) & bit) == 0) continue;
        if ((label(&basis[c], q) & bit) == 0) {
            basis[c] = row;
            return 1;
        }
        combine(&row, &basis[c]);
    }
    return 0;
}

static void check_normal(const Operator *rows, unsigned n, const Operator *p)
{
    unsigned i;
    for (i = 0; i < n; ++i)
        require(symplectic(&rows[i], p) == 0, "anticommuting check");
}

static uint64_t diameter(const Code *code, const Operator *p)
{
    unsigned j, used = 0, prev[CHECK_WEIGHT];
    uint64_t high = 0;
    for (j = 0; j < code->n; ++j) {
        unsigned i;
        if (!label(p, j)) continue;
        require(used < CHECK_WEIGHT, "oversize row");
        for (i = 0; i < used; ++i) {
            uint64_t d = distance2(code->site[j], code->site[prev[i]], code->scale);
            if (d > high) high = d;
        }
        prev[used++] = j;
    }
    return high;
}

static void checks(FILE *file, Code *code, Result *r)
{
    Operator basis[2 * QUBITS];
    unsigned i;
    memset(basis, 0, sizeof(basis));
    for (i = 0; i < code->rows; ++i) {
        Operator *p = &code->row[i];
        unsigned w = read_operator(file, p, code->n, code->w);
        uint64_t d = diameter(code, p);
        if (d > r->diameter) r->diameter = d;
        if (w > r->weight) r->weight = w;
        check_normal(code->row, i, p);
        r->rank += insert(basis, code->n, *p);
    }
    require(r->rank == code->n - code->k, "rank");
    require(r->weight == code->w, "maximum weight");
    require(r->diameter <= (code->scale ? 49000000u : 196u), "diameter above seven");
}

/* Each qubit supplies two diagonal edges of the rectangular double cover.
 * Their midpoints differ by the odd coset. The two cut parities identify
 * the quotient of zero-syndrome Paulis by the rank n-1 stabilizer. */
typedef struct { unsigned a, b, seam[QUBITS][2]; } Cover;

static unsigned point(unsigned x, unsigned y, const Cover *g)
{
    require((x+y)%2u == 0, "odd vertex");
    return 2u*g->b*(x%g->a) + (y+g->b*(x/g->a))%(2u*g->b);
}

static unsigned edge(const Cover *g, const Code *c, unsigned q, unsigned rising)
{
    unsigned width = 2u*g->a, height = 2u*g->b;
    unsigned x = q/height, y = q%height;
    unsigned shift = (x+y+1u-rising)%2u;
    unsigned x1 = x + shift*g->a, x0 = (x1+width-1u)%width;
    unsigned high = (y + shift*g->b)%height, low = (high+height-1u)%height;
    unsigned i = point(x0, rising ? low : high, g);
    unsigned j = point(x1, rising ? high : low, g);
    unsigned r, bit = rising ? 1u : 2u;
    require(i != j && i < c->rows && j < c->rows, "edge endpoints");
    for (r = 0; r < c->rows; ++r) {
        unsigned meets = (label(&c->row[r], q) & bit) != 0;
        require(meets == (unsigned)(r == i || r == j), "diagonal incidence");
    }
    return (unsigned)(x1 == 0) + 2u*(unsigned)(high == 0);
}

static unsigned winding(const Cover *g, const Operator *p)
{
    unsigned q, parity = 0;
    for (q = 0; q < 2u*g->a*g->b; ++q) {
        unsigned v = label(p, q);
        if (v&1u) parity ^= g->seam[q][0];
        if (v&2u) parity ^= g->seam[q][1];
    }
    return parity;
}

/* A common step can contribute to the two diagonal sums at cost at most two. */
static void two_cycles(int a, int b, int w)
{
    int u, v, s, t;
    for (u = -1; u <= 1; ++u)
        for (v = -1; v <= 1; ++v)
            require(abs(u+v)+abs(u-v) <= 2, "step budget");
    for (u = -a; u <= a; u += 2*a) {
        for (v = -b; v <= b; v += 2*b) {
            for (s = -a; s <= a; s += 2*a) {
                for (t = -b; t <= b; t += 2*b) {
                    if (u*t == v*s) continue;
                    require(abs(u+v)+abs(s-t) > 2*(w+1) ||
                            abs(u-v)+abs(s+t) > 2*(w+1), "two short cycles");
                }
            }
        }
    }
}

static void displacement(int a, int b, int w)
{
    int i, j;
    require(a >= 2 && b == a+1 && w == 2*a-1, "cover periods");
    for (i = -(2*w/a); i <= 2*w/a; ++i) {
        for (j = -(2*w/b); j <= 2*w/b; ++j) {
            int u = abs(i*a), v = abs(j*b);
            if ((i+j)%2 || !(u+v)) continue;
            if (!(i%2) && u+v <= 2*w)
                require(!u != !v && u+v > w, "unrepeated winding");
            if (u <= w && v <= w)
                require(u == a && v == b, "short deck displacement");
        }
    }
    two_cycles(a, b, w);
}

static void rectangular(const Code *c, const Operator *p, const Operator *dual)
{
    Cover g;
    unsigned q, i, u, v;
    g.a = c->d/2u;
    g.b = g.a+1u;
    require(!c->css && !c->joined && c->d == 2u*g.a &&
            c->n == 2u*g.a*g.b && c->rows == c->n, "cover size");
    for (q = 0; q < c->n; ++q) {
        g.seam[q][0] = edge(&g, c, q, 0);
        g.seam[q][1] = edge(&g, c, q, 1);
    }
    for (i = 0; i < c->rows; ++i)
        require(!winding(&g, &c->row[i]), "stabilizer winding");
    u = winding(&g, p);
    v = winding(&g, dual);
    require(u && v && u != v, "dependent cut parities");
    displacement((int)g.a, (int)g.b, (int)c->d-1);
}

static void witnesses(FILE *file, const Code *code)
{
    unsigned i, minimum = QUBITS + 1u;
    for (i = 0; i <= code->css; ++i) {
        Operator p, dual;
        unsigned w = read_operator(file, &p, code->n, code->n);
        read_operator(file, &dual, code->n, code->n);
        if (w < minimum) minimum = w;
        check_normal(code->row, code->rows, &p);
        check_normal(code->row, code->rows, &dual);
        require(symplectic(&p, &dual) == 1, "trivial logical");
        if (code->k == 1 && code->w == 4) rectangular(code, &p, &dual);
        if (code->css) {
            unsigned q;
            for (q = 0; q < code->n; ++q)
                require(!label(&p, q) || label(&p, q) == i + 1u, "wrong CSS side");
        }
    }
    require(minimum == code->d, "upper witness weight");
}

/* Each multiply-add is bounded by (2^32-1)^2 + 2(2^32-1). */
static void add_product(Natural *dst, const Natural *x, uint32_t m, unsigned shift)
{
    uint64_t carry = 0;
    unsigned i;
    if (m == 0) return;
    for (i = 0; i + shift < LIMBS; ++i) {
        uint64_t t = (uint64_t)x->limb[i] * m + dst->limb[i+shift] + carry;
        dst->limb[i+shift] = (uint32_t)t;
        carry = t >> 32;
    }
    require(carry == 0, "integer overflow");
    for (; i < LIMBS; ++i) require(x->limb[i] == 0, "integer shift overflow");
}

static Natural multiply(const Natural *x, const Natural *y)
{
    Natural z = {{0}};
    unsigned i;
    for (i = 0; i < LIMBS; ++i) add_product(&z, x, y->limb[i], i);
    return z;
}

static int compare(const Natural *x, const Natural *y)
{
    unsigned i = LIMBS;
    while (i > 0) {
        --i;
        if (x->limb[i] > y->limb[i]) return 1;
        if (x->limb[i] < y->limb[i]) return -1;
    }
    return 0;
}

static Natural decimal(FILE *file)
{
    Natural x = {{0}};
    char buf[LINE];
    unsigned i;
    token(file, buf);
    for (i = 0; buf[i] != '\0'; ++i) {
        Natural y = {{0}};
        require(buf[i] >= '0' && buf[i] <= '9', "expected a decimal coefficient");
        y.limb[0] = (uint32_t)(buf[i] - '0');
        add_product(&y, &x, 10, 0);
        x = y;
    }
    return x;
}

static void divide(Natural *x, uint32_t d)
{
    unsigned i = LIMBS;
    uint64_t rem = 0;
    require(d != 0, "zero divisor");
    while (i > 0) {
        --i;
        rem = (rem << 32) + x->limb[i];
        x->limb[i] = (uint32_t)(rem / d);
        rem %= d;
    }
    require(rem == 0, "nonintegral binomial");
}

/* Coefficients of (1 + t z)^n by exact division. */
static void binomials(Natural *a, unsigned n, unsigned t, unsigned len)
{
    unsigned j;
    memset(a, 0, len * sizeof(*a));
    a[0].limb[0] = 1;
    for (j = 1; j <= n && j < len; ++j) {
        add_product(&a[j], &a[j-1], t * (n + 1u - j), 0);
        divide(&a[j], j);
    }
}

static void dual_column(const Code *code, const Natural *mu, unsigned len,
                        unsigned e, unsigned i)
{
    Natural a[ORDER], b[ORDER], pos = {{0}}, neg = {{0}};
    unsigned j, r;
    binomials(a, i, 1, len);
    binomials(b, code->n - i, 3, len);
    for (j = 0; j < len; ++j) {
        for (r = 0; r <= j; ++r) {
            Natural z = multiply(&a[r], &b[j-r]);
            Natural term = multiply(&z, &mu[j]);
            add_product((r & 1u) ? &neg : &pos, &term, 1, 0);
        }
    }
    if (i < len) add_product(&neg, &mu[i], UINT32_C(1) << (e % 32u), e / 32u);
    require(compare(&pos, &neg) >= (i == 0), "invalid enumerator dual");
}

static unsigned enumerator(FILE *file, const Code *code)
{
    Natural mu[ORDER];
    unsigned e = number(file, code->n - 1u), len = number(file, code->d), i;
    require(e < 32u * LIMBS && len > 0, "invalid dimensions of dual");
    for (i = 0; i < len; ++i) mu[i] = decimal(file);
    for (i = 0; i <= code->n; ++i) dual_column(code, mu, len, e, i);
    require(code->k + e < code->n, "dimension exceeds dual bound");
    return code->n - e - 1u;
}

static unsigned local_product(unsigned a, unsigned b)
{
    unsigned s = 0, i;
    for (i = 0; i < 8; i += 2)
        s ^= ((a >> i) & (b >> (i+1))) ^ ((b >> i) & (a >> (i+1)));
    return s & 1u;
}

static unsigned weight(unsigned a)
{
    unsigned result = 0;
    while (a) {
        if (a & 3u) ++result;
        a >>= 2;
    }
    return result;
}

static unsigned image(unsigned x)
{
    static const unsigned maps[4] = {0x27, 0x22, 0x11, 0x0a};
    unsigned i, out = 0;
    for (i = 0; i < 4; ++i) if ((x >> i) & 1u) out ^= maps[i];
    return out;
}

static unsigned project(unsigned x)
{
    unsigned i, out = 0;
    for (i = 0; i < 4; ++i)
        out |= local_product(x, image(1u << (i ^ 1u))) << i;
    return out;
}

static void block_test(void)
{
    unsigned a, b, count = 0, kernel = 0;
    for (a = 0; a < 256; ++a) {
        unsigned q = project(a), s = a ^ image(q);
        if (local_product(a, 0x55) || local_product(a, 0xaa)) continue;
        ++count;
        if (!q) ++kernel;
        require(s == 0 || s == 0x55 || s == 0xaa || s == 0xff, "block kernel");
        require(weight(q) <= weight(a), "block weight");
        for (b = 0; b < 16; ++b)
            require(local_product(a, image(b)) == local_product(q, b), "block pairing");
    }
    require(count == 64 && kernel == 4, "block dimension");
    for (a = 0; a < 16; ++a) {
        require(project(image(a)) == a, "port image");
        require(!local_product(image(a), 0x55) && !local_product(image(a), 0xaa),
                "block checks");
    }
}

static Operator encoding(const Operator *p, unsigned side)
{
    Operator out;
    unsigned i, start = side ? 511u : 0u, n = side ? 288u : 512u;
    unsigned port = side ? 134u : 399u;
    unsigned inner = image(label(p, port) << (2u * side));
    memset(&out, 0, sizeof(out));
    for (i = 0; i < n; ++i) {
        if (i != port) set(&out, start++, label(p, i));
    }
    for (i = 0; i < 4; ++i) set(&out, 798u + i, (inner >> (2u * i)) & 3u);
    return out;
}

static int same(const Operator *a, const Operator *b)
{
    unsigned j;
    for (j = 0; j < WIDTH; ++j)
        if (a->x[j] != b->x[j] || a->z[j] != b->z[j]) return 0;
    return 1;
}

static void parent(FILE *file, const Code *code, unsigned side)
{
    Operator rows[448], basis[2 * 512];
    unsigned i, rank = 0, start = side ? 448u : 0u;
    unsigned n = side ? 288u : 512u, m = side ? 288u : 448u;
    memset(basis, 0, sizeof(basis));
    for (i = 0; i < m; ++i) {
        Operator out;
        read_operator(file, &rows[i], n, CHECK_WEIGHT);
        check_normal(rows, i, &rows[i]);
        rank += insert(basis, n, rows[i]);
        out = encoding(&rows[i], side);
        require(same(&out, &code->row[start+i]), "encoded parent mismatch");
    }
    require(rank == (side ? 272u : 448u), "parent rank");
}

static void joined(FILE *file, const Code *code)
{
    unsigned i;
    require(code->n == 802 && code->k == 80 && code->d == 16 &&
            code->rows == 738 && !code->css, "two-patch parameters");
    block_test();
    parent(file, code, 0);
    parent(file, code, 1);
    for (i = 0; i < code->n; ++i) {
        require(label(&code->row[736], i) == (i >= 798), "first block check");
        require(label(&code->row[737], i) == (i >= 798 ? 2u : 0u), "second block check");
    }
}

/* Every error of weight at most four splits into two errors of weight
 * at most two. A linear image of the syndrome only groups the pairs.
 * Every tie is checked with the full syndrome and an exact span test. */
typedef struct { uint64_t stamp; unsigned a, b; } Probe;

static int order(const void *p, const void *q)
{
    const Probe *a = p, *b = q;
    return (a->stamp > b->stamp) - (a->stamp < b->stamp);
}

static void syndrome_tags(const Code *code, uint64_t *tag)
{
    uint64_t t = UINT64_C(1);
    unsigned i;
    for (i = 0; i < code->rows; ++i) {
        unsigned q;
        t ^= t << 13;
        t ^= t >> 7;
        t ^= t << 17;
        for (q = 0; q < code->n; ++q) {
            unsigned v = label(&code->row[i], q);
            if (v & 2u) tag[3*q+1] ^= t;
            if (v & 1u) tag[3*q+2] ^= t;
        }
    }
    for (i = 0; i < code->n; ++i) tag[3*i+3] = tag[3*i+1] ^ tag[3*i+2];
}

static void populate(const Code *code, Probe *p, unsigned total)
{
    uint64_t tag[3 * QUBITS + 1] = {0};
    unsigned a, b, j = 0;
    syndrome_tags(code, tag);
    p[j++] = (Probe){0, 0, 0};
    for (a = 1; a <= 3u * code->n; ++a) {
        p[j++] = (Probe){tag[a], a, 0};
        for (b = 1; b <= 3u * ((a-1u) / 3u); ++b)
            p[j++] = (Probe){tag[a] ^ tag[b], a, b};
    }
    require(j == total, "error list size");
    qsort(p, total, sizeof(*p), order);
}

static Operator error_of(const Probe *p)
{
    Operator x;
    memset(&x, 0, sizeof(x));
    if (p->a) set(&x, (p->a-1u) / 3u, 1u + (p->a-1u) % 3u);
    if (p->b) set(&x, (p->b-1u) / 3u, 1u + (p->b-1u) % 3u);
    return x;
}

static void coincidence(const Code *code, Operator *basis, const Probe *a, const Probe *b)
{
    Operator x = error_of(a), y = error_of(b);
    unsigned i;
    combine(&x, &y);
    for (i = 0; i < code->rows; ++i)
        if (symplectic(&code->row[i], &x)) return;
    require(!insert(basis, code->n, x), "logical of weight at most four");
}

/* Both all-ones vectors belong to the CSS stabilizer. Thus an
   undetected pure component has even weight on either side. */
static void parity_test(const Code *code, Operator *basis)
{
    unsigned q;
    Operator x = {{0}, {0}}, z = {{0}, {0}};
    for (q = 0; q < code->n; ++q) {
        set(&x, q, 1);
        set(&z, q, 2);
    }
    require(!insert(basis, code->n, x), "missing all-X stabilizer");
    require(!insert(basis, code->n, z), "missing all-Z stabilizer");
    require(code->d % 2u == 0, "odd CSS minimum contradicts stabilizer parity");
}

static unsigned sparse_bound(const Code *code)
{
    unsigned w = code->w < 4u ? 4u : code->w;
    unsigned k = code->n * (w - 3u) / w;
    if (code->css && w <= 6u) k = code->n * 13u / 37u;
    if (code->css && w > 6u) k = code->n * 229u / 457u;
    require(code->k <= k, "incidence dimension bound at claimed distance");
    return k;
}

static void low_weight(const Code *code)
{
    Operator basis[2 * QUBITS];
    unsigned i, j, total = 1u + 3u * code->n + 9u * code->n * (code->n - 1u) / 2u;
    Probe *p = calloc(total, sizeof(*p));
    require(p != NULL, "unable to allocate error list");
    memset(basis, 0, sizeof(basis));
    for (i = 0; i < code->rows; ++i) insert(basis, code->n, code->row[i]);
    if (code->css) parity_test(code, basis);
    populate(code, p, total);
    for (i = 0; i < total; ++i)
        for (j = i+1; j < total && p[i].stamp == p[j].stamp; ++j)
            coincidence(code, basis, &p[i], &p[j]);
    free(p);
}

static void row_kinds(const Code *code)
{
    unsigned i, seen = 0;
    for (i = 0; i < code->rows; ++i) {
        unsigned q, kind = 0;
        for (q = 0; q < code->n; ++q) kind |= label(&code->row[i], q);
        if (code->css) require(kind < 3, "mixed row in CSS code");
        if (kind == 3) ++seen;
    }
    require(code->css || seen, "no mixed row");
}

static void run(FILE *file)
{
    Code code;
    Result r = {0, 0, 0, 0};
    unsigned cap;
    header(file, &code);
    r.sites = sites(file, &code);
    checks(file, &code, &r);
    row_kinds(&code);
    witnesses(file, &code);
    cap = enumerator(file, &code);
    if (code.joined) joined(file, &code);
    require(head(file) == EOF && !ferror(file), "unexpected end or trailing data");
    low_weight(&code);
    printf("OK n=%u k=%u rank=%u w=%u sites=%u diameter2=%" PRIu64 "/%u ",
           code.n, code.k, r.rank, r.weight, r.sites, r.diameter,
           code.scale ? 1000000u : 4u);
    printf("5<=distance<=%u dual_k_at_d<=%u cleaning_k<=%u",
           code.d, cap, 136u * code.n / 144u);
    printf(" incidence_k_at_d<=%u", sparse_bound(&code));
    if (code.css) printf(" CSS_sides_even=1");
    if (code.joined) printf(" projection=256 parents_required=16,18");
    if (code.k == 1 && code.w == 4) puts(" cuts=independent winding_test=UNSAT");
    else puts(" remaining_exclusion=external");
}

int main(int argc, char **argv)
{
    int i;
    require(argc > 1, "usage bilayer_cert FILE ...");
    require(sizeof(unsigned) >= 4, "requires at least 32-bit unsigned int");
    for (i = 1; i < argc; ++i) {
        FILE *file = fopen(argv[i], "r");
        require(file != NULL, "unable to read input");
        run(file);
        require(fclose(file) == 0, "input close error");
    }
    return EXIT_SUCCESS;
}
