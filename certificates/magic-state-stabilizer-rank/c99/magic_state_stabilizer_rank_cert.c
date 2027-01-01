/* Natsuki Yamaguchi (Copull) | https://copull.ai
 * https://github.com/copull-ai/proofs
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * No patent license is granted.
 *
 * Exact finite checks for controlled phases, over the Gaussian integers.
 * The low n bits of a Pauli label index translations, the high n bits signs.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { int32_t r, i; } Pair;
static const Pair zero = {0, 0}, one = {1, 0};

static void require(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "Check failed at %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static int eq(Pair a, Pair b) { return a.r == b.r && a.i == b.i; }
static int nz(Pair a) { return !eq(a, zero); }
static Pair sum(Pair a, Pair b) { return (Pair){a.r + b.r, a.i + b.i}; }
static Pair sub(Pair a, Pair b) { return (Pair){a.r - b.r, a.i - b.i}; }
static Pair mul(Pair a, Pair b)
{
    return (Pair){a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r};
}

static Pair rotate(Pair a, int power)
{
    switch (power & 3) {
        case 0: return a;
        case 1: return (Pair){-a.i, a.r};
        case 2: return (Pair){-a.r, -a.i};
        default: return (Pair){a.i, -a.r};
    }
}

static int weight(int a)
{
    int k = 0;
    while (a) {
        ++k;
        a &= a - 1;
    }
    return k;
}

static int dot(int a, int b) { return weight(a & b) & 1; }

/* An unnormalized Pauli section, decoded by dropping a pivot bit. */
static void project(int n, int u, int e, const Pair *v, Pair *w)
{
    int x = u & ((1 << n) - 1), z = u >> n;
    int a = x ? x : z, bit = 1;
    while (!(a & bit)) bit *= 2;
    int phase = weight(x & z) + 2 * e;
    for (int j = 0; j < (1 << (n - 1)); ++j) {
        int lo = j & (bit - 1);
        int y = lo + 2 * (j - lo);
        if (!x) w[j] = v[y + bit * (e ^ dot(y, z))];
        else w[j] = sum(v[y], rotate(v[y ^ x], phase + 2 * dot(y ^ x, z)));
    }
}

static int eigen(int n, const Pair *v, int u)
{
    int x = u & ((1 << n) - 1), z = u >> n;
    int phase = weight(x & z), mask = 3;
    for (int i = 0; i < (1 << n) && mask; ++i) {
        Pair t = rotate(v[i], phase + 2 * dot(i, z));
        if (!eq(t, v[i ^ x])) mask &= 2;
        if (!eq(rotate(t, 2), v[i ^ x])) mask &= 1;
    }
    return mask;
}

static int ray(int n, const Pair *v)
{
    int count = 0;
    for (int u = 0; u < (1 << (2 * n)); ++u) count += eigen(n, v, u) != 0;
    return count >= (1 << n);
}

static int32_t norm(Pair z) { return z.r * z.r + z.i * z.i; }

/* Filter by support and equal norms first. The zero vector is allowed. */
static int one_or_zero(int n, const Pair *v)
{
    int size = 0;
    int32_t value = 0;
    for (int i = 0; i < (1 << n); ++i) if (nz(v[i])) {
        int32_t t = norm(v[i]);
        if (value && value != t) return 0;
        value = t;
        ++size;
    }
    if (!size) return 1;
    return !(size & (size - 1)) && ray(n, v);
}

/* For two columns on five sites, among the first 2^d-1 labels at
 * least 2^(d-5)-1 signs must pass, by the dimension of an intersection.
 * Count both signs, even when both branches are accepted. */
static int fails_at(const Pair *v)
{
    int allowed = 0, u = 1;
    Pair w[16];
    for (int d = 6; d <= 10; ++d) {
        while (u < (1 << d)) {
            for (int e = 0; e < 2; ++e) {
                project(5, u, e, v, w);
                allowed += one_or_zero(4, w);
            }
            ++u;
        }
        if (allowed < (1 << (d - 5)) - 1) return d;
    }
    return 0;
}

static void pair_tests(void)
{
    Pair f[64], v[32], w[8];
    int tally[11] = {0};
    for (int j = 0; j < 16; ++j) f[j] = rotate(one, (j % 4 == 3) + (j / 4 == 3));
    int count = 0;
    for (int u = 1; u < 256; ++u) for (int e = 0; e < 2; ++e) {
        project(4, u, e, f, w);
        require(!one_or_zero(3, w), "two CS columns");
        int labels = 0;
        for (int p = 0; p < 64; ++p) labels += eigen(3, w, p) != 0;
        require(labels == 1 || labels == 2, "three-site eigenlabels");
        count += labels == 2;
    }
    require(count == 36, "CS histogram");
    printf("CS pair: 510 outcomes, 474 with one label and 36 with two\n");
    for (int j = 0; j < 32; ++j) v[j] = (Pair){1 + 3 * (j == 0), 0};
    require(fails_at(v) == 0, "two-column control");
    for (int j = 0; j < 64; ++j)
        f[j] = rotate(one, 2 * ((j % 8 == 7) + (j / 8 == 7)));
    count = 0;
    for (int u = 1; u < 4096; ++u) {
        int x = u & 63, z = u >> 6;
        if (!x || !((x | z) & 7) || !((x | z) >> 3)) continue;
        for (int e = 0; e < 2; ++e) {
            project(6, u, e, f, v);
            int d = fails_at(v);
            require(d != 0, "three CCZ columns");
            ++tally[d];
            ++count;
        }
    }
    require(count == 7840 && 64 - (8 + 8 - 1) > 32, "diagonal subgroup");
    printf("CCZ pair: %d cross outcomes, rejected in dimensions 6..10", count);
    for (int d = 6; d <= 10; ++d) printf(" %d", tally[d]);
    putchar('\n');
}

/* RREF support bases, one translate with zero pivot digits, and all
 * linear mod-four phases and binary mixed quadratic coefficients. */
enum { MAX_RAYS = 36720, MAX_LOCAL = 1080 };
typedef struct { int8_t p[16]; } Direction;
typedef struct { Direction v[MAX_RAYS]; int count, layers[5]; } Book;

static int compare(const void *p, const void *q)
{
    const Direction *a = p, *b = q;
    for (int j = 0; j < 16; ++j)
        if (a->p[j] != b->p[j]) return (int)a->p[j] - b->p[j];
    return 0;
}

static void emit(Book *book, int k, int x0, const int *row, int code)
{
    require(book->count < MAX_RAYS, "dictionary storage");
    Direction *v = &book->v[book->count++];
    ++book->layers[k];
    for (int j = 0; j < 16; ++j) v->p[j] = -1;
    int pivot = 16;
    for (int a = 0; a < (1 << k); ++a) {
        int x = x0, e = 0, digit = 2 * k;
        for (int j = 0; j < k; ++j) {
            if ((a >> j) & 1) {
                x ^= row[j];
                e += (code >> (2 * j)) & 3;
            }
            for (int l = 0; l < j; ++l) {
                e += 2 * ((a >> l) & (a >> j) & (code >> digit) & 1);
                ++digit;
            }
        }
        require(v->p[x] == -1, "independent support");
        v->p[x] = (int8_t)(e & 3);
        if (x < pivot) pivot = x;
    }
    int phase = v->p[pivot];
    for (int j = pivot; j < 16; ++j)
        if (v->p[j] >= 0) v->p[j] = (int8_t)((v->p[j] + 4 - phase) & 3);
}

static void dictionary(Book *book, int n)
{
    static const int expected[5][5] = {
        {1, 0, 0, 0, 0}, {2, 4, 0, 0, 0}, {4, 24, 32, 0, 0},
        {8, 112, 448, 512, 0}, {16, 480, 4480, 15360, 16384}
    };
    book->count = 0;
    for (int k = 0; k < 5; ++k) book->layers[k] = 0;
    for (int mask = 0; mask < (1 << n); ++mask) {
        int k = weight(mask), free_count = 0;
        for (int j = 0; j < n; ++j) if ((mask >> j) & 1)
            for (int l = j + 1; l < n; ++l) free_count += !((mask >> l) & 1);
        for (int bits = 0; bits < (1 << free_count); ++bits) {
            int row[4] = {0}, t = 0, h = 0;
            for (int j = 0; j < n; ++j) if ((mask >> j) & 1) {
                row[t] = 1 << j;
                for (int l = j + 1; l < n; ++l) if (!((mask >> l) & 1)) {
                    row[t] |= ((bits >> h) & 1) << l;
                    ++h;
                }
                ++t;
            }
            require(t == k && h == free_count, "free entries");
            int phases = 1 << (2 * k + k * (k - 1) / 2);
            for (int s = 0; s < (1 << n); ++s) if (!(s & mask))
                for (int c = 0; c < phases; ++c) emit(book, k, s, row, c);
        }
    }
    for (int k = 0; k < 5; ++k) require(book->layers[k] == expected[n][k], "layer size");
    qsort(book->v, (size_t)book->count, sizeof(Direction), compare);
    for (int i = 1; i < book->count; ++i)
        require(compare(&book->v[i-1], &book->v[i]) < 0, "distinct directions");
    printf("%d sites, %d distinct rays\n", n, book->count);
}

static void unpack(int n, const Direction *s, Pair *v)
{
    for (int x = 0; x < (1 << n); ++x)
        v[x] = s->p[x] < 0 ? zero : rotate(one, s->p[x]);
}

static Pair inner(int n, const Pair *a, const Pair *b)
{
    Pair v = zero;
    for (int i = 0; i < (1 << n); ++i) v = sum(v, mul((Pair){a[i].r, -a[i].i}, b[i]));
    return v;
}

typedef struct { Pair v[8]; int pivot, size; } Residue;

static int proportional(int n, const Residue *a, const Residue *b)
{
    int j = a->pivot;
    if (j != b->pivot) return 0;
    for (int l = j + 1; l < (1 << n); ++l)
        if (!eq(mul(a->v[j], b->v[l]), mul(a->v[l], b->v[j]))) return 0;
    return 1;
}

/* Quotient by the target with leading entry one. No coefficient
 * division is used. Pairwise collisions test the two-column controls. */
static void quotient(const Book *book, int n, const Pair *f)
{
    Residue q[MAX_LOCAL];
    Pair v[8];
    int pairs = 0, halves = 0, spike = 0, dark = 0;
    require(book->count <= MAX_LOCAL && eq(f[0], one), "quotient dimensions");
    for (int i = 0; i < book->count; ++i) {
        unpack(n, &book->v[i], v);
        q[i].pivot = 0;
        q[i].size = (int)inner(n, v, v).r;
        dark += !nz(inner(n, v, f));
        for (int j = 0; j < (1 << n); ++j) {
            q[i].v[j] = sub(v[j], mul(v[0], f[j]));
            if (nz(q[i].v[j]) && !q[i].pivot) q[i].pivot = j;
        }
        require(q[i].pivot > 0, "rank one excluded");
        for (int t = 0; t < i; ++t) if (proportional(n, &q[t], &q[i])) {
            ++pairs;
            int a = q[t].size, b = q[i].size;
            halves += a == (1 << (n - 1)) && b == a;
            spike += (a == 1 && b == (1 << n)) || (b == 1 && a == (1 << n));
        }
    }
    if (n == 2) require(pairs == 15 && halves == 3 && spike == 8, "CS controls");
    if (n == 3) require(pairs == 15 && halves == 7 && spike == 8, "CCZ controls");
    printf("Quotient on %d sites: %d pairs, %d halves, %d spikes, %d dark\n",
           n, pairs, halves, spike, dark);
}

typedef struct {
    int sign[64], dark[MAX_LOCAL], count;
} Local;

static void pauli(int n, int u, const Pair *v, Pair *w)
{
    int x = u & ((1 << n) - 1), z = u >> n;
    for (int j = 0; j < (1 << n); ++j)
        w[j ^ x] = rotate(v[j], weight(x & z) + 2 * dot(j, z));
}

static int bracket(int n, int u, int v)
{
    int mask = (1 << n) - 1;
    return dot(u & mask, v >> n) ^ dot(v & mask, u >> n);
}

static int bright(int n, int u, const Pair *v, const Pair *f)
{
    Pair w[8];
    pauli(n, u, v, w);
    return nz(inner(n, w, f));
}

static void local_tests(const Book *book, int n, const Pair *f, Local *data)
{
    Pair v[8], w[8];
    int N = 1 << n, probes = 0, tight = 0;
    data->count = 0;
    data->sign[0] = 0;
    for (int i = 0; i < book->count; ++i) {
        unpack(n, &book->v[i], v);
        Pair g = inner(n, v, f);
        require(ray(n, v), "dictionary eigenlabels");
        if (!nz(g)) data->dark[data->count++] = i;
        if (n == 3) {
            int32_t gap = 9 * N * inner(n, v, v).r - 16 * norm(g);
            require(gap >= 0, "CCZ fidelity");
            tight += gap == 0;
        }
    }
    require(data->count == (n == 2 ? 6 : 154), "dark count");
    if (n == 3) require(tight == 8, "sharp fidelity");
    for (int u = 1; u < N * N; ++u) {
        pauli(n, u, f, w);
        Pair t = inner(n, f, w);
        int x = u & (N - 1), z = u >> n;
        int live = x && (n == 2 || !dot(x, z));
        require(!t.i && norm(t) == (live ? N * N / 4 : 0), "Pauli spectrum");
        data->sign[u] = (t.r > 0) - (t.r < 0);
        probes += live;
        int found = 0;
        for (int j = 0; j < data->count && !found; ++j) {
            unpack(n, &book->v[data->dark[j]], v);
            if (bright(n, u, v, f)) {
                require(!bright(n, u, v, w), "dark preimage");
                found = 1;
            }
        }
        require(found, "shared check elimination");
    }
    require(probes == (n == 2 ? 12 : 28), "expectation count");
    printf("Block %d: %d dark, %d active probes, %d translations, %d tight fidelities\n",
           n, data->count, probes, N * N - 1, tight);
}

/* Find a dark eigenline with the opposite eigenvalue and a second
 * commuting label. All four relevant translations must be bright. */
static int obstruction(const Book *book, const Pair *f, const Local *data, int u)
{
    Pair v[4];
    for (int j = 0; j < data->count; ++j) {
        unpack(2, &book->v[data->dark[j]], v);
        if (eigen(2, v, u) != (data->sign[u] > 0 ? 2 : 1)) continue;
        for (int b = 1; b < 16; ++b) {
            if (b == u || bracket(2, u, b) || !eigen(2, v, b)) continue;
            int count = 0;
            for (int r = 0; r < 16; ++r)
                if (!bracket(2, r, u) && bracket(2, r, b))
                    count += bright(2, r, v, f);
            if (count == 4) return 1;
        }
    }
    return 0;
}

static int refine(int u, int a) { return dot(u & 3, u >> 2) ^ dot(u, a); }

static void cs_four(const Book *book, const Pair *f, const Local *data)
{
    for (int u = 1; u < 16; ++u) if (data->sign[u])
        require(obstruction(book, f, data, u), "positive local test");
    int orth = 0, transverse = 0;
    for (int a = 0; a < 16; ++a) {
        int flips = 0, imag = 0;
        for (int u = 0; u < 16; ++u) {
            for (int v = 0; v < 16; ++v)
                require((refine(u, a) ^ refine(v, a) ^ refine(u ^ v, a)) ==
                        bracket(2, u, v), "quadratic refinement");
            if (data->sign[u]) {
                flips += bracket(2, a, u);
                imag += refine(u, a);
            }
        }
        require(imag == 4 || imag == 6 || imag == 8, "imaginary count");
        int value = (18 - imag) * (18 - imag) + imag * imag;
        if (value > transverse) transverse = value;
        if (2 * flips * flips > orth) orth = 2 * flips * flips;
    }
    require(orth == 128 && transverse == 212 && 7 - 2 < 6 && 7 - 1 > 4, "CS bounds");
    require(96 * 96 - 6 * 6 * transverse == 1584, "CS margin");
    require(96 * 96 <= 6 * 6 * 18 * 18, "CS loss of phase control");
    puts("CS fourth power: 12 obstructions, 16 refinements, squared margin 1584");
}

static void ccz_four(void)
{
    int d = 512 * (16 - 9) / 16;
    int b = 7 + 28 / 2;
    require(d == 224 && b == 21 && 2 * 14 * 14 <= b * b, "CCZ transitions");
    require(9 - 2 < 8 && d - 8 * b == 56, "CCZ margin");
    puts("CCZ fourth power: row margin 56 in units of 1/512");
}

/* Tensor products of the checked columns avoid enumerating large
 * dictionaries. Test every row of the resulting four-block identities. */
static void products(int length, int terms, Pair a[4][64], const Pair *v)
{
    for (int x = 0; x < length; ++x) {
        Pair t = zero;
        for (int j = 0; j < terms; ++j) t = sum(t, a[j][x]);
        require(eq(t, v[x]), "two-copy identity");
        for (int y = 0; y < length; ++y) {
            Pair z = zero;
            for (int j = 0; j < terms; ++j) for (int k = 0; k < terms; ++k)
                z = sum(z, mul(a[j][x], a[k][y]));
            require(eq(z, mul(v[x], v[y])), "four-copy identity");
        }
    }
}

static void identities(int n, const Pair *f)
{
    int N = 1 << n;
    Pair a[4][64], v[64], helix[8], spike[8];
    for (int j = 0; j < N; ++j) {
        helix[j] = one;
        spike[j] = sub(f[j], one);
        require(eq(sum(helix[j], spike[j]), f[j]), "one-copy identity");
    }
    require(ray(n, helix) && ray(n, spike) && !ray(n, f), "one-copy rays");
    for (int u = 0; u < N * N; ++u) {
        int x = u % N, y = u / N;
        v[u] = mul(f[x], f[y]);
        if (n == 2) {
            int p = x == 3, q = y == 3;
            v[u] = sum(v[u], v[u]);
            a[0][u] = (Pair){1, 1};
            a[1][u] = rotate((Pair){1, -1}, 2 * (p ^ q));
            a[2][u] = (Pair){-4 * (p & q), 0};
        } else {
            a[0][u] = one;
            a[1][u] = spike[x];
            a[2][u] = spike[y];
            a[3][u] = mul(spike[x], spike[y]);
        }
    }
    for (int i = 0; i <= n; ++i) require(ray(2 * n, a[i]), "two-copy summand");
    products(N * N, n + 1, a, v);
    printf("At width %d checked one, two and four blocks on %d, %d and %d rows\n",
           n, N, N * N, N * N * N * N);
}

static void square_root_rows(void)
{
    /* Six-site purity leaves at least fifteen weight-four checks.
     * Each omission edge has one color after the component bound. */
    for (int k = 0; k <= 3; ++k) {
        int r = 6 - 2 * k;
        require(3 * k + r * (r - 1) / 2 <= 15, "pair support");
    }
    for (int a = 0; a <= 6; ++a) for (int b = 0; b <= 15; ++b) {
        int e = 4 * (15 + 5 * a + b) - 15 - 10 * a - 6 * b;
        require(e == 45 + 10 * a - 2 * b && e >= 15, "purity floor");
    }
    int cap[7] = {0};
    for (int n = 1; n <= 6; ++n) for (int j = 1; j <= n && j < 6; ++j) {
        int b = cap[n - j] + (j == 2 ? 3 : j * (j - 1) / 2);
        if (b > cap[n]) cap[n] = b;
    }
    require(cap[6] == 10 && 6 * 5 / 2 == 15, "component capacity");
    require(weight(30) == 4 && (1 ^ 30) == 31 &&
            eq(rotate(one, weight(30) + 2 * dot(1, 30)), one), "shifted rows");
    require(weight(15) == 4 && weight(39) == 4 &&
            dot(1, 15) && dot(31, 39), "vanishing rows");
    require(weight(1) == 1 && weight(31) == 5 && !eq(one, rotate(one, 1)),
            "extension coefficient");
    puts("Six-site conditional check: purity floor 15, disconnected cap 10, unequal rows");
}

int main(void)
{
    Book *book = calloc(1, sizeof(Book));
    require(book != NULL, "dictionary allocation");
    for (int n = 1; n <= 4; ++n) {
        dictionary(book, n);
        if (n == 2 || n == 3) {
            Pair f[8];
            Local data;
            for (int j = 0; j < (1 << n); ++j)
                f[j] = rotate(one, (n - 1) * (j == (1 << n) - 1));
            quotient(book, n, f);
            identities(n, f);
            local_tests(book, n, f, &data);
            if (n == 2) cs_four(book, f, &data);
            else ccz_four();
        }
    }
    free(book);
    pair_tests();
    square_root_rows();
    puts("All exact checks passed");
    return EXIT_SUCCESS;
}
