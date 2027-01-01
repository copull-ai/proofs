/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Natsuki Yamaguchi | Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Expand sparse orbit representatives. A Pauli column is specified by
 * two lists of row indices. Each index seeds an orbit in its own band.
 * No check rows are stored in the input. The output is the complete
 * integer input to bilayer_cert. With --checks, emit just the checks
 * in QEC Challenge JSON format.
 */
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { QUBITS = 1000, ROWS = 1024, FIELD = 160, DEPTH = 40 };
typedef struct {
    unsigned n, m;
    unsigned char a[ROWS][QUBITS];
} Matrix;
typedef struct { unsigned n, k, d, w, m, css, scale, joined; } Spec;

static void require(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "Rejected %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static int head(FILE *f)
{
    int c;
    do { c = fgetc(f); } while (c != EOF && isspace(c));
    return c;
}

static void field(FILE *f, char *out)
{
    unsigned i = 0;
    int c = head(f);
    while (c != EOF && !isspace(c)) {
        require(i+1u < FIELD && c >= 33 && c < 127, "invalid field");
        out[i++] = (char)c;
        c = fgetc(f);
    }
    require(i > 0, "missing field");
    out[i] = '\0';
}

static unsigned number(FILE *f, unsigned limit)
{
    char buf[FIELD];
    unsigned v = 0, i;
    field(f, buf);
    for (i = 0; buf[i]; ++i) {
        require(isdigit((unsigned char)buf[i]), "expected digits");
        v = 10u*v + (unsigned)(buf[i]-'0');
        require(v <= limit, "field outside its range");
    }
    return v;
}

static Spec header(FILE *f)
{
    Spec s;
    char tag[FIELD];
    field(f, tag);
    require(!strcmp(tag, "ORBIT1"), "format");
    s.n = number(f, QUBITS);
    s.k = number(f, s.n);
    s.d = number(f, DEPTH);
    s.w = number(f, 8);
    s.m = number(f, ROWS);
    s.css = number(f, 1);
    s.scale = number(f, 1);
    s.joined = number(f, 1);
    require(s.n >= 100 && s.k && s.d >= 9 && s.w && s.m, "parameters");
    require(!s.joined || (s.n == 802 && s.m == 738 && !s.css), "joined size");
    return s;
}

static Matrix *create(unsigned n, unsigned m)
{
    Matrix *a = calloc(1, sizeof(*a));
    require(a != NULL && n <= QUBITS && m <= ROWS, "matrix allocation");
    a->n = n;
    a->m = m;
    return a;
}

static void orbit(FILE *f, Matrix *a, unsigned base, unsigned p, unsigned slope, unsigned letter)
{
    unsigned count = number(f, a->m), j;
    for (j = 0; j < count; ++j) {
        unsigned row = number(f, a->m-1u), t;
        for (t = 0; t < p; ++t) {
            unsigned i = p*(row/p) + (row+slope*t)%p;
            require(!(a->a[i][base+t] & letter), "repeated row within a bit");
            a->a[i][base+t] |= (unsigned char)letter;
        }
    }
}

static void cyclic(FILE *f, Matrix *a)
{
    unsigned p = number(f, QUBITS);
    unsigned z = number(f, p), j;
    require(p && z && a->n % p == 0 && a->m % p == 0, "invalid period");
    for (j = 0; j < a->n; j += p) {
        orbit(f, a, j, p, 1, 1);
        orbit(f, a, j, p, z, 2);
    }
}

static unsigned slot(unsigned band, unsigned index)
{
    return 24u*(band%12u) + index%24u;
}

static void affine(Matrix *a)
{
    unsigned i;
    for (i = 0; i < 288u; ++i) {
        unsigned h = i/24u, t = i%24u;
        unsigned r = (3u*h+8u*t)%12u, u = (8u*h+6u*(h%2u)+15u*t)%24u;
        a->a[i][i] = 1;
        a->a[slot(h+1u, 7u*t+7u)][i] = 1;
        a->a[slot(h+2u, t+2u)][i] = 1;
        a->a[slot(r, u)][i] |= 2;
        a->a[slot(r+1u, u+8u)][i] |= 2;
        a->a[slot(r+5u, u+22u+12u*(r%2u))][i] |= 2;
    }
}

static void attach(Matrix *dest, const Matrix *src, unsigned side)
{
    const unsigned char port[2][2][4] = {
        {{3,1,2,0}, {2,0,2,0}}, {{1,0,1,0}, {2,2,0,0}}
    };
    unsigned j, i, q = side ? 134u : 399u;
    for (i = 0; i < src->m; ++i) {
        unsigned char *out = dest->a[i+(side ? 448u : 0u)];
        unsigned bits = src->a[i][q];
        for (j = 0; j < src->n; ++j)
            if (j != q) out[(side ? 511u : 0u)+j-(j>q)] = src->a[i][j];
        for (j = 0; j < 4u; ++j) {
            if (bits & 1u) out[798u+j] ^= port[side][0][j];
            if (bits & 2u) out[798u+j] ^= port[side][1][j];
        }
    }
}

static void join(Matrix *out, const Matrix *a, const Matrix *b)
{
    unsigned i;
    attach(out, a, 0);
    attach(out, b, 1);
    for (i = 798; i < 802; ++i) {
        out->a[736][i] = 1;
        out->a[737][i] = 2;
    }
}

static void rows(const Matrix *a)
{
    unsigned i, q;
    for (i = 0; i < a->m; ++i) {
        unsigned len = 0;
        for (q = 0; q < a->n; ++q) len += a->a[i][q] != 0;
        printf("%u", len);
        for (q = 0; q < a->n; ++q)
            if (a->a[i][q]) printf(" %u", 3u*q+a->a[i][q]-1u);
        putchar('\n');
    }
}

static void positions(const Matrix *a, unsigned i, unsigned bit)
{
    unsigned q, count = 0;
    putchar('[');
    for (q = 0; q < a->n; ++q)
        if (a->a[i][q] & bit) printf("%s%u", count++ ? "," : "", q);
    putchar(']');
}

static void checks(const Matrix *a, unsigned css)
{
    unsigned i;
    if (css) {
        unsigned bit;
        for (bit = 1; bit <= 2; ++bit) {
            unsigned count = 0;
            fputs(bit == 1 ? "{\"X\":[" : "],\"Z\":[", stdout);
            for (i = 0; i < a->m; ++i) {
                unsigned q, kind = 0;
                for (q = 0; q < a->n; ++q) kind |= a->a[i][q];
                require(kind == 1 || kind == 2, "mixed CSS row");
                if (kind != bit) continue;
                if (count++) putchar(',');
                positions(a, i, bit);
            }
        }
    } else {
        fputs("{\"S\":[", stdout);
        for (i = 0; i < a->m; ++i) {
            if (i) putchar(',');
            fputs("{\"X\":", stdout);
            positions(a, i, 1);
            fputs(",\"Z\":", stdout);
            positions(a, i, 2);
            putchar('}');
        }
    }
    puts("]}");
}

static void evidence(FILE *f, const Matrix *a, Spec s, int json)
{
    unsigned i, len, exponent;
    if (!json) printf("BILAYER1 %u %u %u %u %u %u %u %u\n",
                      s.n, s.k, s.d, s.w, s.m, s.css, s.scale, s.joined);
    for (i = 0; i < a->n; ++i) {
        unsigned u = number(f, 2048), v = number(f, 2048);
        if (!json) printf("%u %u\n", u, v);
    }
    if (json) checks(a, s.css);
    else rows(a);
    for (i = 0; i < 2u+2u*s.css; ++i) {
        unsigned j;
        len = number(f, s.n);
        if (!json) printf("%u", len);
        for (j = 0; j < len; ++j) {
            unsigned t = number(f, 3u*s.n-1u);
            if (!json) printf(" %u", t);
        }
        if (!json) putchar('\n');
    }
    exponent = number(f, s.n);
    len = number(f, DEPTH);
    if (!json) printf("%u %u", exponent, len);
    for (i = 0; i < len; ++i) {
        unsigned j;
        char buf[FIELD];
        field(f, buf);
        for (j = 0; buf[j]; ++j)
            require(isdigit((unsigned char)buf[j]), "invalid coefficient");
        if (!json) printf(" %s", buf);
    }
    if (!json) putchar('\n');
}

int main(int argc, char **argv)
{
    FILE *f;
    Matrix *a, *left = NULL, *right = NULL;
    Spec s;
    int json = argc == 3 && !strcmp(argv[1], "--checks");
    require(argc == 2 || json, "usage bilayer_generate [--checks] file.orbit");
    f = fopen(argv[argc-1], "rb");
    require(f != NULL, "input");
    s = header(f);
    a = create(s.n, s.m);
    if (s.joined) {
        left = create(512, 448);
        right = create(288, 288);
        cyclic(f, left);
        affine(right);
        join(a, left, right);
    } else cyclic(f, a);
    evidence(f, a, s, json);
    require(head(f) == EOF && !ferror(f), "extra or unreadable data");
    if (s.joined && !json) {
        rows(left);
        rows(right);
    }
    free(a);
    free(left);
    free(right);
    require(!fclose(f) && !fflush(stdout) && !ferror(stdout), "I/O");
    return 0;
}
