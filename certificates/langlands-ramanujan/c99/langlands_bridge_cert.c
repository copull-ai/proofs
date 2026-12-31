/*
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi. "Copull"
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 * Academic noncommercial use only. No patent license is granted.
 */

/*
 * cc -O3 -std=c99 langlands_bridge_scalar.c langlands_bridge_cert.c -o bridge-cert
 * ./bridge-cert                     full finite checks
 * ./bridge-cert --quick             smaller word sweep
 * ./bridge-cert --cell W N A B Q D  inspect one packed conjugated cell
 * ./bridge-cert --orbit N W         read rows D U K Q Y, one per line
 *
 * Both modes call the exported Lean functions. Quotients and remainders
 * in this driver give an independent reference for the division-free core.
 * The finite checks below are examples of the laws in the companion proof.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef uint64_t Word;
typedef int64_t Z;

extern Word l_Bridge_Packet_step(Word, Word, Word, Word, Word, Word);
extern Word l_Bridge_UnitProduct_step(Word, Word, Word, Word, Word, Word, Word);

#ifdef BRIDGE_COMPARE_RUST
extern Word parity_packet(Word, Word, Word, Word, Word, Word);
extern Word parity_unit(Word, Word, Word, Word, Word, Word, Word);
#define MIRROR "true"
#else
#define MIRROR "false"
#endif

#define REJECT UINT64_C(4294967296)
#define SIGN (UINT64_C(1) << 63)

static int failure(const char *test, int line)
{
    (void)fprintf(stderr, "certificate failed on line %d (%s)\n", line, test);
    return 0;
}

#define REQUIRE(test) do { if (!(test)) return failure(#test, __LINE__); } while (0)

typedef struct {
    Word packets, products, lifts, streams, rows;
    Word tables, characters, pairs, samples, matrices, local_rows;
    unsigned fixed[2], norm_image[2], index_image;
} Report;

/* The reference splits the four lanes and uses the Legendre square test. */
static Word cell_reference(Word w, Word n, Word a, Word b, Word q, Word d)
{
    Word bit = w & SIGN;
    if (n == 0 || n > 255 || a >= n || d >= n || b >= n || q >= n) return bit;
    if (n == 5 && (d * d) % n == 4) bit ^= SIGN;
    return bit | a | (n << 8) | ((b * n) << 16) | ((q * n) << 32) | (d << 48);
}

static Word product_reference(Word w, Word n, Word d, Word u, Word k, Word q, Word y)
{
    if (!n || n >= REJECT || w >= n || d >= n || u >= n ||
        k >= n || q >= n || y >= n) return REJECT;
    if (d * u % n != 1 % n || (d * u + n - 1) / n != k) return REJECT;
    if (d * w / n != q || d * w % n != y) return REJECT;
    return y;
}

static int packet(Report *r, Word w, Word n, Word a, Word b, Word q, Word d, Word *value)
{
    const Word out = l_Bridge_Packet_step(w, n, a, b, q, d);
    REQUIRE(out == cell_reference(w, n, a, b, q, d));
#ifdef BRIDGE_COMPARE_RUST
    REQUIRE(out == parity_packet(w, n, a, b, q, d));
#endif
    ++r->packets;
    *value = out;
    return 1;
}

static int product(Report *r, Word w, Word n, Word d, Word u, Word k, Word q, Word y, Word *value)
{
    const Word out = l_Bridge_UnitProduct_step(w, n, d, u, k, q, y);
    REQUIRE(out == product_reference(w, n, d, u, k, q, y));
#ifdef BRIDGE_COMPARE_RUST
    REQUIRE(out == parity_unit(w, n, d, u, k, q, y));
#endif
    ++r->products;
    *value = out;
    return 1;
}

/* For u*d = 1+n*t the first row ((1-n*t)*u,-t^2) and lower
 * row (n^2,d) give a determinant-one lift. Level one has t = -1. */
static int lift_pair(Report *r, Word n, Word d, Word u)
{
    const Z t = ((Z)(d*u) - 1) / (Z)n;
    const Z a = (1 - (Z)n*t)*(Z)u;
    const Z b = -t*t;
    const Z c = (Z)n*(Z)n;
    const Z x = (Z)(n + 1);
    const Z y = 2 - (Z)d;
    const Z top = a*x + b*y;
    const Z bottom = c*x + (Z)d*y;
    const Z an = (Z)n;
    REQUIRE(a*(Z)d - b*c == 1);
    REQUIRE(an * top == a*(an*x) + an*b*y);
    REQUIRE(bottom == an*(an*x) + (Z)d*y);
    REQUIRE((a - (Z)u) % an == 0);
    REQUIRE((a - 1) % an == 0 || ((Z)d - 1) % an != 0);
    ++r->lifts;
    return 1;
}

/* All inverse pairs and all seeds. A corrupted quotient or remainder
 * must be rejected even when every digit is small. */
static int valid_cells(Report *r, Word bound)
{
    Word n, d, u, b, q, w, out;
    for (n = 1; n <= bound; ++n) {
        for (d = 0; d < n; ++d) for (u = 0; u < n; ++u) {
            Word k;
            if (d*u % n != 1 % n) continue;
            REQUIRE(lift_pair(r, n, d, u));
            k = (u*d + n - 1) / n;
            for (w = 0; w < n; ++w) {
                const Word carry = w*d/n, y = w*d%n;
                REQUIRE(product(r, w, n, d, u, k, carry, y, &out));
                REQUIRE(out == y);
                REQUIRE(product(r, w, n, d, u, k ^ 1, carry, y, &out));
                REQUIRE(out == REJECT);
                REQUIRE(product(r, w, n, d, u, k, carry ^ 1, y, &out));
                REQUIRE(out == REJECT);
                REQUIRE(product(r, w, n, d, u, k, carry, y ^ 1, &out));
                REQUIRE(out == REJECT);
            }
            for (b = 0; b < n; ++b) for (q = 0; q < n; ++q) {
                Word other;
                REQUIRE(packet(r, 0, n, u, b, q, d, &out));
                REQUIRE(packet(r, UINT64_MAX, n, u, b, q, d, &other));
                REQUIRE((out ^ other) == SIGN);
                REQUIRE(((out >> 8) & UINT64_C(255)) == n);
            }
        }
    }
    return 1;
}

static int boundaries(Report *r)
{
    static const Word edge[] = {
        0, 1, 2, 3, 5, 255, 256, REJECT-1, REJECT, SIGN-1, SIGN, UINT64_MAX
    };
    const Word radix = (Word)(sizeof edge / sizeof edge[0]);
    Word size = 1, index, out;
    unsigned i;
    for (i = 0; i < 7; ++i) size *= radix;
    for (index = 0; index < size; ++index) {
        Word x[7], v = index;
        for (i = 0; i < 7; ++i) {
            x[i] = edge[v % radix];
            v /= radix;
        }
        if (x[6] == 0)
            REQUIRE(packet(r, x[0], x[1], x[2], x[3], x[4], x[5], &out));
        REQUIRE(product(r, x[0], x[1], x[2], x[3], x[4], x[5], x[6], &out));
    }
    return 1;
}

static Word sample(Word *s)
{
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static int stream_tests(Report *r, unsigned count)
{
    Word noise = UINT64_C(0x753119dbd2402531);
    unsigned i, j;
    for (i = 0; i < count; ++i) {
        Word sign_state = sample(&noise), sign = sign_state & SIGN;
        Word n = 2 + sample(&noise) % (REJECT-2), w = sample(&noise) % n;
        Word truth = w;
        unsigned stop = i % 257u;
        for (j = 0; j < 256; ++j) {
            Word d = 1 + (sample(&noise) & 3);
            Word a = (d == 2 ? 3 : d == 3 ? 2 : d);
            Word m = (j % 17u == 0 ? 0 : 5);
            Word u = (sample(&noise) & 1) ? 1 : n-1;
            Word k = (u*u+n-1)/n, q = (truth*u)/n, y = (truth*u)%n;
            REQUIRE(packet(r, sign_state, m, a, sample(&noise)%5, sample(&noise)%5, d, &sign_state));
            if (m && (d == 2 || d == 3)) sign ^= SIGN;
            REQUIRE((sign_state & SIGN) == sign);
            if (j == stop) q ^= 1;
            REQUIRE(product(r, w, n, u, u, k, q, y, &w));
            truth = y;
            REQUIRE(w == (j >= stop ? REJECT : truth));
            ++r->rows;
        }
        ++r->streams;
    }
    return 1;
}

/* Part A. Enumerate the dual of the entire unit group, also at
 * imprimitive and noncyclic levels. Values are exponents modulo phi(n).
 * Adjoin g to H. Each character of H extends by all solutions of
 * k*e = chi(g^k), with k the order of g modulo H. */
enum { LEVEL = 64 };
typedef struct {
    unsigned n, m, units[LEVEL], inverse[LEVEL];
    unsigned chi[LEVEL][LEVEL];
} Dual;

static unsigned gcd_u(unsigned a, unsigned b)
{
    while (b != 0u) {
        const unsigned t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int extend_dual(Dual *t, unsigned *seen, unsigned old, unsigned g, unsigned *order)
{
    const unsigned n = t->n, m = t->m;
    unsigned k = 1u, x = g, h, c, e, j;
    while (!seen[x]) {
        x = (x*g) % n;
        ++k;
        REQUIRE(k <= m);
    }
    REQUIRE(old*k <= m);
    for (c = 0u; c < old; ++c) {
        unsigned count = 0u;
        for (e = 0u; e < m; ++e) if ((k*e) % m == t->chi[c][x]) {
            const unsigned row = c + old*count;
            REQUIRE(row < m);
            for (h = 0u; h < n; ++h) if (seen[h]) {
                unsigned v = h;
                const unsigned base = t->chi[c][h];
                for (j = 0u; j < k; ++j) {
                    t->chi[row][v] = (base + e*j) % m;
                    v = v*g % n;
                }
            }
            ++count;
        }
        REQUIRE(count == k);
    }
    for (h = 0u; h < n; ++h) if (seen[h] == 1u) {
        unsigned v = h;
        for (j = 1u; j < k; ++j) {
            v = v*g % n;
            REQUIRE(!seen[v]);
            seen[v] = 2u;
        }
    }
    for (h = 0u; h < n; ++h) if (seen[h]) seen[h] = 1u;
    *order = old*k;
    return 1;
}

static int make_dual(Dual *t, unsigned n)
{
    unsigned seen[LEVEL] = {0u};
    unsigned i, j, h = 1u;
    REQUIRE(n && n <= LEVEL);
    t->n = n;
    t->m = 0u;
    for (i = 0u; i < n; ++i) if (gcd_u(i,n) == 1u) {
        t->units[t->m++] = i;
        for (j = 0u; j < n && i*j % n != 1u % n; ++j) { }
        REQUIRE(j < n);
        t->inverse[i] = j;
    }
    seen[1u % n] = 1u;
    t->chi[0][1u % n] = 0u;
    for (i = 0u; i < t->m; ++i) {
        const unsigned g = t->units[i];
        if (!seen[g]) REQUIRE(extend_dual(t, seen, h, g, &h));
    }
    REQUIRE(h == t->m);
    for (i = 0u; i < n; ++i) REQUIRE((seen[i] != 0u) == (gcd_u(i,n) == 1u));
    return 1;
}

/* Find a small prime and a root of exact order m. The two
 * orthogonality tests are then exact in the finite coefficient field. */
static int root_table(unsigned m, unsigned *prime, unsigned *powers)
{
    unsigned p, u, v, j;
    for (p = m+1u; p < 8192u; p += m) {
        for (u = 2u; u*u <= p && p % u != 0u; ++u) { }
        if (u*u <= p) continue;
        for (u = 1u; u < p; ++u) {
            v = 1u;
            for (j = 0u; j < m; ++j) {
                powers[j] = v;
                v = v*u % p;
                if (v == 1u) break;
            }
            if (j+1u == m) {
                *prime = p;
                return 1;
            }
        }
    }
    return 0;
}

static int fourier(Report *report, unsigned n)
{
    Dual t;
    unsigned root[LEVEL], p = 0u, i, j, k, f[LEVEL], m;
    REQUIRE(make_dual(&t,n));
    m = t.m;
    REQUIRE(root_table(m,&p,root));
    for (i = 0u; i < m; ++i)
        f[t.units[i]] = (i*i + 3u*i + 1u) % p;
    for (i = 0u; i < m; ++i) {
        const unsigned a = t.units[i];
        unsigned reconstruction = 0u;
        for (j = 0u; j < m; ++j) {
            const unsigned b = t.units[j];
            const Word inv_b = t.inverse[b];
            const Word lift_q = (b*inv_b+n-1u)/n;
            const Word tmod = (lift_q+n-1u)%n;
            const Word lift_b = (n-tmod*tmod%n)%n;
            unsigned rows = 0u, columns = 0u, shifted = 0u, coeff = 0u;
            Word y, packed;
            REQUIRE(product(report,a,n,b,inv_b,lift_q,a*b/n,a*b%n,&y));
            REQUIRE(y < n);
            REQUIRE(packet(report,0,n,inv_b,lift_b,1u%n,b,&packed));
            REQUIRE(((packed>>16) & UINT64_C(65535)) == n*lift_b);
            REQUIRE(((packed>>32) & UINT64_C(65535)) == n*(1u%n));
            for (k = 0u; k < m; ++k) {
                const unsigned c = t.units[k], inv = t.inverse[c];
                const unsigned weight = root[t.chi[j][c]];
                REQUIRE(t.chi[k][y] == (t.chi[k][a] + t.chi[k][b])%m);
                rows += root[(t.chi[i][c] + m - t.chi[j][c])%m];
                columns += root[(t.chi[k][a] + m - t.chi[k][b])%m];
                coeff = (coeff + weight*f[inv]) % p;
                shifted = (shifted + weight*f[inv*a%n]) % p;
            }
            REQUIRE(rows % p == (i == j ? m : 0u));
            REQUIRE(columns % p == (i == j ? m : 0u));
            REQUIRE(shifted == root[t.chi[j][a]] * coeff % p);
            reconstruction = (reconstruction + shifted) % p;
            ++report->pairs;
        }
        REQUIRE(reconstruction == m * f[a] % p);
    }
    ++report->tables;
    report->characters += m;
    return 1;
}

static int conformal_tests(Report *r)
{
    Z a, b, q, t;
    for (a = -8; a <= 8; ++a) for (b = -8; b <= 8; ++b)
    for (q = -4; q <= 4; ++q) for (t = -4; t <= 4; ++t) {
        const Z x = a+b, y = q-2*t, xx = a*q-3, xy = 1-a*t, yy = b*t+2;
        const Z pxx = a*a*xx + b*b*yy + 2*a*b*xy + q*x + t*y;
        const Z pyy = b*b*xx + a*a*yy - 2*a*b*xy - q*x - t*y;
        const Z casimir = (yy+y) + xx + (xx-2*y) + (yy+y);
        const Z height2 = 9*(a*a+b*b);
        REQUIRE(-9*(pxx+pyy) == -height2*(xx+yy));
        REQUIRE(casimir == 2*(xx+yy));
        ++r->samples;
    }
    return 1;
}

/* At each cusp both diagonal changes split as an integral matrix
 * times an upper triangle with positive entries h, k and h*k = n. */
static int cusp_tests(Report *r)
{
    unsigned n, c, mode;
    for (n = 1u; n <= 255u; ++n) for (c = 0; c <= n; ++c) {
        for (mode = 0u; mode < 2u; ++mode) {
            /* Apply diag(n,1) or diag(1,n) to [[1,2],[c,1+2c]]. */
            const unsigned a = mode ? 1u : n;
            const unsigned b = mode ? n : 1u;
            const unsigned h = gcd_u(a,b*c);
            const Z x = (Z)(a/h), y = (Z)(b*c/h);
            const Z right = 2*(Z)a, bottom = (Z)b*(1+2*(Z)c);
            Z u = 0, v, k, shift;
            while ((u*y + 1) % x != 0 && u < x) ++u;
            REQUIRE(u < x);
            v = (u*y + 1)/x;
            k = x*bottom - y*right;
            shift = v*right - u*bottom;
            REQUIRE(k > 0 && (Z)h*k == (Z)n);
            REQUIRE(x*shift + u*k == right && y*shift + v*k == bottom);
            /* Forward interval n^2 gives h^2 periods of length n.
             * Reverse n^2 repetitions of length n give h^2 large periods. */
            if (mode == 0u)
                REQUIRE((Z)n*n*h == (Z)h*h*n*k);
            else
                REQUIRE((Z)n*n*n*h == (Z)h*h*n*n*k);
            ++r->samples;
        }
    }
    return 1;
}

/* Part B. Exact matrices, with coordinates (sum,x_1-x_0,...,x_4-x_0)
 * on the split side. The characteristic polynomials are computed by
 * exact convolution in the Leibniz expansion. */
enum { DIM = 5, VECTORS = 3125 };
typedef struct { Z x[DIM]; } Vector;
typedef struct { Z a[DIM][DIM]; } Matrix;

static int same_vector(Vector x, Vector y)
{
    size_t i;
    for (i = 0; i < DIM; ++i) if (x.x[i] != y.x[i]) return 0;
    return 1;
}

static Vector apply_matrix(Matrix a, Vector x)
{
    Vector y = {{0}};
    size_t i, j;
    for (i = 0; i < DIM; ++i)
        for (j = 0; j < DIM; ++j) y.x[i] += a.a[i][j]*x.x[j];
    return y;
}

static Matrix multiply(Matrix a, Matrix b)
{
    Matrix c = {{{0}}};
    size_t i, j, k;
    for (i = 0; i < DIM; ++i) for (j = 0; j < DIM; ++j)
        for (k = 0; k < DIM; ++k) c.a[i][j] += a.a[i][k]*b.a[k][j];
    return c;
}

static int same_matrix(Matrix a, Matrix b)
{
    size_t i, j;
    for (i = 0; i < DIM; ++i) for (j = 0; j < DIM; ++j)
        if (a.a[i][j] != b.a[i][j]) return 0;
    return 1;
}

static Matrix identity(void)
{
    Matrix m = {{{0}}};
    size_t i;
    for (i = 0; i < DIM; ++i) m.a[i][i] = 1;
    return m;
}

static Matrix comparison(void)
{
    Matrix m = identity();
    size_t i;
    for (i = 1; i < DIM; ++i) {
        m.a[0][i] = 1;
        m.a[i][0] = -1;
    }
    return m;
}

/* Return 5 times the inverse without denominators. */
static Matrix inverse_scaled(void)
{
    Matrix u = {{{0}}};
    size_t i, j;
    for (i = 0; i < DIM; ++i) {
        u.a[i][0] = 1;
        for (j = 1; j < DIM; ++j) u.a[i][j] = i == j ? 4 : -1;
    }
    return u;
}

static int next_permutation(unsigned *p)
{
    unsigned i = DIM-1u, j = DIM-1u, a;
    while (i > 0u && p[i-1u] > p[i]) --i;
    if (i == 0u) return 0;
    while (p[j] < p[i-1u]) --j;
    a = p[j]; p[j] = p[i-1u]; p[i-1u] = a;
    j = DIM-1u;
    while (i < j) {
        a = p[i]; p[i] = p[j]; p[j] = a;
        ++i;
        --j;
    }
    return 1;
}

static int polynomial(Matrix m, const Z *want)
{
    unsigned p[DIM] = {0,1,2,3,4};
    Z sum[DIM+1] = {0};
    unsigned i, j, terms = 0u;
    do {
        Z v[DIM+1] = {1};
        for (i = 0; i < DIM; ++i) {
            for (j = 0; j < i; ++j) if (p[j] > p[i]) {
                unsigned k;
                for (k = 0; k <= i; ++k) v[k] = -v[k];
            }
            for (j = i+1u; j > 0u; --j)
                v[j] = (p[i] == i ? v[j-1u] : 0) - m.a[i][p[i]]*v[j];
            v[0] *= -m.a[i][p[i]];
        }
        for (j = 0; j <= DIM; ++j) sum[j] += v[j];
        ++terms;
    } while (next_permutation(p));
    REQUIRE(terms == 120u);
    for (j = 0; j <= DIM; ++j) REQUIRE(sum[j] == want[j]);
    return 1;
}

static Matrix permuted(const unsigned *p)
{
    Matrix m = {{{0}}};
    size_t i;
    for (i = 0; i < DIM; ++i) m.a[p[i]][i] = 1;
    return m;
}

static Matrix quotient(Matrix f)
{
    Matrix g = {{{0}}};
    size_t i, j;
    g.a[0][0] = 1;
    for (i = 1; i < DIM; ++i) for (j = 1; j < DIM; ++j)
        g.a[i][j] = f.a[i][j] - f.a[0][j];
    return g;
}

/* Test the integral intertwiner on the full permutation group.
 * The inverses are verified in both orders after clearing 5. */
static int permutation_tests(Report *report)
{
    unsigned p[DIM] = {0,1,2,3,4};
    const Matrix m = comparison(), u = inverse_scaled();
    Matrix five = identity();
    size_t i;
    for (i = 0; i < DIM; ++i) five.a[i][i] = 5;
    REQUIRE(same_matrix(multiply(m,u),five));
    REQUIRE(same_matrix(multiply(u,m),five));
    do {
        Matrix f = permuted(p), g = quotient(f);
        Z delta = 0;
        REQUIRE(same_matrix(multiply(m,f),multiply(g,m)));
        for (i = 0; i < DIM; ++i) delta += f.a[i][i] - g.a[i][i];
        REQUIRE(delta == 0);
        ++report->matrices;
    } while (next_permutation(p));
    return report->matrices == 120;
}

static Z mod_five(Z x)
{
    const Z r = x % 5;
    return r < 0 ? r+5 : r;
}

static Vector decode(unsigned n)
{
    Vector v;
    size_t i;
    for (i = 0; i < DIM; ++i) {
        v.x[i] = (Z)(n % 5u);
        n /= 5u;
    }
    return v;
}

static unsigned encode(Vector x)
{
    unsigned s = 0u;
    size_t i = DIM;
    while (i > 0u) {
        --i;
        s = 5u*s + (unsigned)mod_five(x.x[i]);
    }
    return s;
}

static int norm_test(Matrix f, unsigned *fixed, unsigned *image)
{
    unsigned n;
    uint8_t seen[VECTORS] = {0};
    *fixed = 0u;
    *image = 0u;
    for (n = 0; n < VECTORS; ++n) {
        Vector x = decode(n), y = x, s = {{0}};
        unsigned i, j, code;
        if (encode(apply_matrix(f,x)) == n) ++*fixed;
        for (i = 0; i < DIM; ++i) {
            for (j = 0; j < DIM; ++j) s.x[j] += y.x[j];
            y = apply_matrix(f,y);
        }
        REQUIRE(same_vector(x,y));
        code = encode(s);
        if (!seen[code]) ++*image;
        seen[code] = 1u;
    }
    return 1;
}

static int lattice_tests(Report *r)
{
    const unsigned cycle[DIM] = {1,2,3,4,0};
    const Z target[DIM+1] = {-1,0,0,0,0,1};
    const Z mpoly[DIM+1] = {-5,17,-22,14,-5,1};
    const Matrix f = permuted(cycle), g = quotient(f), m = comparison();
    uint8_t seen[VECTORS] = {0};
    unsigned n;
    REQUIRE(polynomial(f,target));
    REQUIRE(polynomial(g,target));
    REQUIRE(polynomial(m,mpoly));
    REQUIRE(norm_test(f,r->fixed,r->norm_image));
    REQUIRE(norm_test(g,r->fixed+1,r->norm_image+1));
    REQUIRE(r->fixed[0] == 5u && r->fixed[1] == 25u);
    REQUIRE(r->norm_image[0] == 5u && r->norm_image[1] == 1u);
    for (n = 0; n < VECTORS; ++n) {
        const Vector v = decode(n);
        const unsigned j = encode(apply_matrix(m,v));
        const int diagonal = v.x[0] == v.x[1] && v.x[0] == v.x[2]
                          && v.x[0] == v.x[3] && v.x[0] == v.x[4];
        REQUIRE((j == 0u) == diagonal);
        if (!seen[j]) ++r->index_image;
        seen[j] = 1u;
    }
    for (n = 0; n < VECTORS; ++n) {
        const Vector v = decode(n);
        const Z obstruction = v.x[0]-v.x[1]-v.x[2]-v.x[3]-v.x[4];
        REQUIRE((seen[n] != 0u) == (mod_five(obstruction) == 0));
    }
    return r->index_image == 625u;
}

/* Multiplication modulo X^5-X-1. The multiplication matrix of 5X^4-1
 * has determinant equal to the discriminant since (-1)^10 = 1. */
static Vector polynomial_product(Vector a, Vector b)
{
    Z coeff[2*DIM-1] = {0};
    Vector out;
    int i, j;
    for (i = 0; i < DIM; ++i) for (j = 0; j < DIM; ++j)
        coeff[i+j] += a.x[i]*b.x[j];
    for (i = 2*DIM-2; i >= DIM; --i) {
        coeff[i-DIM] += coeff[i];
        coeff[i-DIM+1] += coeff[i];
    }
    for (i = 0; i < DIM; ++i) out.x[i] = coeff[i];
    return out;
}

static int quintic_tests(void)
{
    const Vector derivative = {{-1,0,0,0,5}};
    Matrix d = {{{0}}};
    unsigned i, j, roots = 0u;
    /* For D = 5X^4-1, X(D-4)=5. Compare (T+1)(T-4)^4 - 5^5. */
    const Z target[DIM+1] = {-2869,0,-160,80,-15,1};
    for (j = 0; j < DIM; ++j) {
        Vector basis = {{0}}, y;
        basis.x[j] = 1;
        y = polynomial_product(derivative,basis);
        for (i = 0; i < DIM; ++i) d.a[i][j] = y.x[i];
    }
    REQUIRE(polynomial(d,target));
    for (i = 0; i < VECTORS; ++i) {
        Vector v = decode(i);
        const Vector v2 = polynomial_product(v,v);
        const Vector v5 = polynomial_product(polynomial_product(v2,v2),v);
        const int translate = v.x[1] == 1 && v.x[2] == 0 && v.x[3] == 0 && v.x[4] == 0;
        ++v.x[0];
        REQUIRE((encode(v5) == encode(v)) == translate);
        if (translate) ++roots;
    }
    return roots == DIM;
}

/* Part C. The finite computations concern the algebraic identities.
 * The topological conclusions belong to the separate mathematical proof. */
enum { WALSH = 256 };

static int walsh(unsigned character, unsigned point)
{
    unsigned v = character & point;
    v ^= v >> 4;
    v ^= v >> 2;
    v ^= v >> 1;
    return (v & 1u) ? -1 : 1;
}

static int character_tests(void)
{
    int trace[WALSH] = {0};
    unsigned i, j, k;
    for (i = 0u; i < WALSH; ++i) {
        const int mult = (int)((i*i+3u*i+7u)%13u);
        for (j = 0u; j < WALSH; ++j) trace[j] += mult*walsh(i,j);
        /* The two characters agree on the coordinate hyperplane. */
        REQUIRE((walsh(0u,i) == walsh(128u,i)) == (i < 128u));
        for (j = 0u; j < WALSH; ++j) {
            int sum = 0;
            for (k = 0; k < WALSH; ++k) sum += walsh(i,k)*walsh(j,k);
            REQUIRE(sum == (i == j ? WALSH : 0));
        }
    }
    for (i = 0u; i < WALSH; ++i) {
        int scaled = 0;
        for (j = 0; j < WALSH; ++j) scaled += trace[j]*walsh(i,j);
        REQUIRE(scaled == WALSH*(int)((i*i+3u*i+7u)%13u));
    }
    return 1;
}

typedef struct { int a, b, c, d; } Two;

static Two two_product(Two m, Two n)
{
    const Two x = {m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
                   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d};
    return x;
}

static int determinant(Two m)
{
    return m.a*m.d - m.b*m.c;
}

static Two scale_two(Two m, int n)
{
    const Two x = {n*m.a,n*m.b,n*m.c,n*m.d};
    return x;
}

static int pencil(Two m, int t)
{
    const Two x = {1-t*m.a,-t*m.b,-t*m.c,1-t*m.d};
    return determinant(x);
}

static int total_trace(Two m)
{
    /* Three trivial, two sign and five standard constituents. */
    return 3 + 2*determinant(m) + 5*(m.a+m.d);
}

/* Recover all four entries of the standard representation of S_3 from
 * right translates of the total trace. The factor 15 is 5*|S_3|/2. */
static int recover_entries(void)
{
    static const Two group[6] = {
        {1,0,0,1}, {0,1,1,0}, {-1,0,-1,1},
        {1,-1,0,-1}, {0,-1,1,-1}, {-1,1,-1,0}
    };
    unsigned i, j;
    int trivial = 0, sign = 0, standard = 0;
    for (i = 0; i < 6u; ++i) {
        const Two g = group[i];
        Two sum = {0,0,0,0};
        trivial += total_trace(g);
        sign += determinant(g)*total_trace(g);
        standard += (g.a+g.d)*total_trace(g);
        for (j = 0; j < 6u; ++j) {
            const Two h = group[j], gh = two_product(g,h);
            const int z = total_trace(gh)*determinant(h);
            sum.a += z*h.d; sum.b -= z*h.b;
            sum.c -= z*h.c; sum.d += z*h.a;
        }
        REQUIRE(sum.a == 15*g.a && sum.b == 15*g.b);
        REQUIRE(sum.c == 15*g.c && sum.d == 15*g.d);
    }
    REQUIRE(trivial == 6*3 && sign == 6*2 && standard == 6*5);
    return 1;
}

static int shear_tests(void)
{
    int a, b, s, t;
    for (a = -24; a <= 24; ++a) for (b = -24; b <= 24; ++b) {
        const Two x = {1,a,0,1}, y = {1,b,0,1};
        const Two z = two_product(x,y);
        REQUIRE(z.a == 1 && z.d == 1 && z.c == 0 && z.b == a+b);
        for (s = -1; s <= 1; s += 2) for (t = -7; t <= 7; ++t) {
            REQUIRE(pencil(scale_two(z,s),t) == pencil(z,t*s));
            REQUIRE(pencil(z,t*s) == (1-t*s)*(1-t*s));
        }
    }
    return 1;
}

/* The unit reducing to 2 mod 5 and squaring to -1 lifts uniquely.
 * Through precision 13, even the square fits in an unsigned word. */
static int adic_tests(void)
{
    Word p = 5, a = 2;
    unsigned j;
    for (j = 1u; j < 13u; ++j) {
        Word u, y = 0, count = 0;
        for (u = 0; u < 5; ++u) {
            const Word x = a+u*p;
            if ((x*x+1) % (5*p) == 0) { y = x; ++count; }
        }
        REQUIRE(count == 1 && y % p == a);
        p *= 5;
        a = y;
        REQUIRE(a != p-a && a % 5 == 2 && (a*a+1) % p == 0);
    }
    return p == UINT64_C(1220703125);
}

/* Eight independent quadratic coordinates. At stage i impose square
 * congruences at 2, the first i odd primes and all earlier pivots. */
static int quadratic_layers(Report *report)
{
    static const Word primes[] = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59};
    Word rad[8], pivot[8], modulus = 8;
    unsigned i, j;
    for (i = 0; i < 8u; ++i) {
        Word p = 0, t;
        size_t k;
        if (i > 0u && modulus % primes[i-1u] != 0) {
            REQUIRE(modulus <= UINT64_MAX/primes[i-1u]);
            modulus *= primes[i-1u];
        }
        for (k = 0; k < sizeof primes/sizeof primes[0]; ++k) {
            if (modulus % primes[k] == 0) continue;
            for (j = 0; j < i && rad[j] % primes[k] != 0; ++j) { }
            if (j == i) { p = primes[k]; break; }
        }
        REQUIRE(p > 2 && modulus <= (UINT64_MAX-1)/(p*p));
        for (t = 0; t < p*p && (1+t*modulus)%(p*p) != p; ++t) { }
        REQUIRE(t < p*p);
        pivot[i] = p;
        rad[i] = 1 + t*modulus;
        REQUIRE(rad[i] % 8 == 1 && rad[i] % (p*p) == p);
        for (j = 0; j < i; ++j) {
            REQUIRE(rad[i] % primes[j] == 1 && rad[i] % pivot[j] == 1);
            REQUIRE(rad[j] % p != 0);
        }
        modulus *= p;
        ++report->local_rows;
    }
    return 1;
}

/* Each argument is one unsigned decimal word. No sign, truncation,
 * or wrapping is accepted. Row parsing also rejects embedded NULs. */
static int decimal(const char **s, Word *value)
{
    const char *p = *s;
    Word v = 0;
    if (*p < '0' || *p > '9') return 0;
    do {
        const Word digit = (Word)(*p - '0');
        if (v > (UINT64_MAX-digit)/10) return 0;
        v = 10*v + digit;
        ++p;
    } while (*p >= '0' && *p <= '9');
    *s = p;
    *value = v;
    return 1;
}

static int argument(const char *s, Word *out)
{
    return decimal(&s,out) && *s == '\0';
}

static int parse_row(const char *s, Word *digits)
{
    size_t i;
    for (i = 0; i < 5u; ++i) {
        while (*s == ' ' || *s == '\t') ++s;
        if (!decimal(&s,digits+i)) return 0;
        if (i < 4u && *s != ' ' && *s != '\t') return 0;
    }
    while (*s == ' ' || *s == '\t') ++s;
    if (*s == '\r') ++s;
    return *s == '\0';
}

static int read_row(Word *digits)
{
    char line[256];
    size_t used = 0u;
    int x;
    while ((x = getchar()) != EOF && x != '\n') {
        if (x == 0 || x > 127 || used + 1u >= sizeof line) return -1;
        line[used++] = (char)x;
    }
    if (ferror(stdin)) return -1;
    if (x == EOF && !used) return 0;
    line[used] = '\0';
    return parse_row(line,digits) ? 1 : -1;
}

static int orbit_mode(const char *modulus, const char *seed)
{
    Report r = {0};
    Word n, w, b[5], first = 0;
    int status;
    if (!argument(modulus,&n) || !argument(seed,&w) || n >= REJECT || w >= n) {
        (void)fputs("orbit requires 0 <= seed < modulus < 2^32\n",stderr);
        return 2;
    }
    while ((status = read_row(b)) == 1) {
        if (r.products == UINT64_MAX) return 2;
        if (!product(&r,w,n,b[0],b[1],b[2],b[3],b[4],&w)) return 1;
        if (w == REJECT && !first) first = r.products;
    }
    if (status < 0) {
        (void)fprintf(stderr,"malformed row or input error after %" PRIu64 " rows\n",r.products);
        return 2;
    }
    if (first) {
        (void)printf("{\"accepted\":false,\"rows\":%" PRIu64 ",\"first_bad_row\":%" PRIu64 "}\n",
                     r.products,first);
        return 1;
    }
    return printf("{\"accepted\":true,\"rows\":%" PRIu64 ",\"residue\":%" PRIu64 "}\n",
                  r.products,w) < 0 ? 2 : 0;
}

static int cell_mode(char **argv)
{
    Report r = {0};
    Word a[6], out;
    int i, valid;
    for (i = 0; i < 6; ++i) {
        if (!argument(argv[i+2],a+i)) {
            (void)fprintf(stderr,"invalid unsigned word at position %d\n",i+1);
            return 2;
        }
    }
    if (!packet(&r,a[0],a[1],a[2],a[3],a[4],a[5],&out)) return 1;
    valid = (out & UINT64_C(0xff00)) != 0;
    if (printf("{\"digits_in_range\":%s,\"word\":\"0x%016" PRIx64 "\",\"negative\":%s}\n",
               valid ? "true" : "false",out,(out & SIGN) ? "true" : "false") < 0) return 2;
    return valid ? 0 : 1;
}

static int certificate(Report *r, int quick)
{
    unsigned n;
    REQUIRE(valid_cells(r,quick ? 32u : 255u));
    REQUIRE(boundaries(r));
    REQUIRE(stream_tests(r,quick ? 257u : 8192u));
    for (n = 1u; n <= LEVEL; ++n) REQUIRE(fourier(r,n));
    REQUIRE(conformal_tests(r));
    REQUIRE(cusp_tests(r));
    REQUIRE(permutation_tests(r));
    REQUIRE(lattice_tests(r));
    REQUIRE(quintic_tests());
    REQUIRE(character_tests());
    REQUIRE(recover_entries());
    REQUIRE(shear_tests());
    REQUIRE(adic_tests());
    REQUIRE(quadratic_layers(r));
    return 1;
}

static int summary(const Report *r, int quick)
{
    return printf(
        "{\n  \"schema\":\"langlands-bridge-check/1\",\"pass\":true,"
        "\"quick\":%s,\"rust_compared\":%s,\n"
        "  \"word_checks\":{\"packets\":%" PRIu64 ",\"products\":%" PRIu64
        ",\"streams\":%" PRIu64 ",\"stream_steps\":%" PRIu64 ",\"boundary_radix\":12},\n"
        "  \"level\":{\"cell_max\":%u,\"unit_lifts\":%" PRIu64 ",\"character_tables\":%" PRIu64
        ",\"characters\":%" PRIu64 ",\"pairs\":%" PRIu64 ",\"jet_and_cusp_examples\":%" PRIu64 "},\n"
        "  \"lattice\":{\"permutations\":%" PRIu64 ",\"discriminant\":2869,\"determinant\":5,"
        "\"characteristic\":\"T^5-1\",\"vectors\":3125,\"fixed_counts\":[%u,%u],"
        "\"kernel_dimensions\":[1,2],\"norm_image_sizes\":[%u,%u],\"comparison_image_size\":%u},\n"
        "  \"trace\":{\"walsh_order\":256,\"restricted_collision\":true,\"S3_entries\":4,"
        "\"adic_precision\":13,\"quadratic_coordinates\":%" PRIu64 "}\n}\n",
        quick ? "true" : "false",MIRROR,r->packets,r->products,r->streams,r->rows,
        quick ? 32u : 255u,r->lifts,r->tables,r->characters,r->pairs,r->samples,r->matrices,
        r->fixed[0],r->fixed[1],r->norm_image[0],r->norm_image[1],r->index_image,r->local_rows);
}

int main(int argc, char **argv)
{
    Report r = {0};
    const int quick = argc == 2 && strcmp(argv[1],"--quick") == 0;
    if (argc == 4 && strcmp(argv[1],"--orbit") == 0) return orbit_mode(argv[2],argv[3]);
    if (argc == 8 && strcmp(argv[1],"--cell") == 0) return cell_mode(argv);
    if (argc != 1 && !quick) {
        (void)fputs("usage: bridge-cert [--quick | --cell W N A B Q D | --orbit N W]\n",stderr);
        return 2;
    }
    if (!certificate(&r,quick)) return 1;
    return summary(&r,quick) < 0 || fflush(stdout) == EOF ? 2 : 0;
}
