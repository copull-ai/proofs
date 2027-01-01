/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi, https://copull.ai
 * https://github.com/copull-ai/proofs
 * Reconstruct a partially erased CSS logical from its surviving entries.
 * Reads one sector in the same format as css_cert.c.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <ctype.h>
#include <limits.h>
#include <string.h>

enum { WIDTH = 624, HEIGHT = 260, SMALL = 208, LEN = 5, DEP = 10 };
typedef struct { uint64_t bits[LEN]; } Vec;
typedef struct { Vec value, word; } Pair;
typedef struct {
    unsigned n, p, h, num;
    Vec col[WIDTH];
    unsigned sites[WIDTH];
} Data;
typedef struct {
    unsigned length, dim, rank;
    Pair pivot[HEIGHT];
    Vec kernel[DEP];
    unsigned local[WIDTH], original[SMALL];
} Basis;

static void ensure(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "rejected %s\n", why);
        exit(2);
    }
}
static unsigned number(void)
{
    int c;
    unsigned z = 0;
    do c = getchar(); while (isspace(c));
    ensure(c >= '0' && c <= '9', "expected a number");
    do {
        unsigned digit = (unsigned)(c - '0');
        ensure(z <= (UINT_MAX - digit) / 10u, "large input");
        z = z * 10u + digit;
        c = getchar();
    } while (c >= '0' && c <= '9');
    ensure(c == EOF || isspace(c), "separator");
    return z;
}
static void toggle(Vec *v, unsigned j)
{
    ensure(j < 64u * LEN, "bit position");
    v->bits[j / 64] ^= UINT64_C(1) << (j % 64);
}
static unsigned test(const Vec *v, unsigned j)
{
    return (unsigned)((v->bits[j / 64] >> (j % 64)) & 1u);
}
static void add(Vec *a, const Vec *b)
{
    unsigned i;
    for (i = 0; i < LEN; ++i) a->bits[i] ^= b->bits[i];
}
static unsigned weight(const Vec *v)
{
    unsigned i, s = 0;
    for (i = 0; i < LEN; ++i) {
        uint64_t w = v->bits[i];
        while (w) {
            w &= w - 1u;
            ++s;
        }
    }
    return s;
}
static void read_data(Data *d)
{
    unsigned g, k, i, j;
    int a;
    d->n = number();
    d->p = number();
    d->h = number();
    g = number();
    k = number();
    ensure((d->n == 576 && d->p == 48 && k == 100) ||
           (d->n == 624 && d->p == 52 && k == 104), "dimensions");
    ensure(d->h == 5 * d->p && g == d->h, "rows");
    for (i = 0; i <= d->h + g; ++i) {
        unsigned seen[WIDTH] = {0};
        unsigned size = number();
        if (i == d->h + g) {
            ensure(size == (d->n == 576 ? 24u : 26u), "upper word");
            d->num = size;
        } else ensure(size > 0 && size <= 8, "weight");
        for (j = 0; j < size; ++j) {
            unsigned x = number();
            ensure(x < d->n && !seen[x], "site");
            seen[x] = 1;
            if (i < d->h) toggle(&d->col[x], i);
            if (i == d->h + g) d->sites[j] = x;
        }
    }
    do a = getchar(); while (isspace(a));
    ensure(a == EOF && !ferror(stdin), "trailing input");
}
/* Subtract earlier pivot columns while recording the operation on
 * coefficients. A zero residual on a new column yields an independent
 * kernel vector because its final coefficient has not appeared before. */
static void reduce_pair(const Basis *b, Pair *pair, unsigned h)
{
    unsigned i;
    for (i = 0; i < h; ++i) {
        if (!test(&pair->value, i)) continue;
        if (!test(&b->pivot[i].value, i)) break;
        add(&pair->value, &b->pivot[i].value);
        add(&pair->word, &b->pivot[i].word);
    }
}
static void restrict_columns(const Data *d, Basis *b, unsigned a, unsigned z)
{
    unsigned q;
    memset(b, 0, sizeof *b);
    for (q = 0; q < d->n; ++q) {
        unsigned group = q / (2 * d->p), i;
        Pair v;
        b->local[q] = SMALL;
        if (group != a && group != z) continue;
        ensure(b->length < SMALL, "restricted width");
        b->local[q] = b->length;
        b->original[b->length] = q;
        v.value = d->col[q];
        memset(&v.word, 0, sizeof v.word);
        toggle(&v.word, b->length++);
        reduce_pair(b, &v, d->h);
        for (i = 0; i < d->h && !test(&v.value, i); ++i) { }
        if (i == d->h) {
            ensure(b->dim < DEP, "kernel dimension");
            b->kernel[b->dim++] = v.word;
        } else {
            ensure(!test(&b->pivot[i].value, i), "pivot conflict");
            b->pivot[i] = v;
            ++b->rank;
        }
    }
    ensure(b->length == 4 * d->p && b->length == b->rank + b->dim, "span");
}
static unsigned least_weight(const Data *d, const Basis *b)
{
    unsigned sel, least = b->length + 1;
    for (sel = 1; sel < (1u << b->dim); ++sel) {
        Vec v = {{0}}, s = {{0}};
        unsigned j, w;
        for (j = 0; j < b->dim; ++j)
            if ((sel >> j) & 1u) add(&v, &b->kernel[j]);
        w = weight(&v);
        ensure(w > 0, "dependent kernel basis");
        for (j = 0; j < b->length; ++j)
            if (test(&v, j)) add(&s, &d->col[b->original[j]]);
        ensure(weight(&s) == 0, "kernel mismatch");
        if (w < least) least = w;
    }
    return least;
}
static void recover(const Data *d, const Basis *b, unsigned t, unsigned gap)
{
    Pair v = {{{0}}, {{0}}};
    Vec original = {{0}};
    unsigned j, count = 0, sel, limit;
    for (j = 0; j < d->num; ++j) {
        unsigned q = d->sites[j], u = q - q % d->p + (q + t) % d->p;
        if (b->local[u] < SMALL) toggle(&original, b->local[u]);
        else add(&v.value, &d->col[u]);
    }
    limit = weight(&original);
    ensure(2u * limit < gap, "insufficient separation");
    reduce_pair(b, &v, d->h);
    ensure(weight(&v.value) == 0, "inconsistent residual");
    for (sel = 0; sel < (1u << b->dim); ++sel) {
        Vec answer = v.word;
        for (j = 0; j < b->dim; ++j)
            if ((sel >> j) & 1u) add(&answer, &b->kernel[j]);
        if (weight(&answer) > limit) continue;
        add(&answer, &original);
        ensure(weight(&answer) == 0, "different completion");
        ++count;
    }
    ensure(count == 1, "completion count");
}
int main(void)
{
    Data d;
    Basis b;
    unsigned a, z, t, total = 0, minimum = SMALL + 1;
    memset(&d, 0, sizeof d);
    read_data(&d);
    for (a = 0; a < 6; ++a) {
        for (z = a + 1; z < 6; ++z) {
            unsigned gap;
            restrict_columns(&d, &b, a, z);
            gap = least_weight(&d, &b);
            if (gap < minimum) minimum = gap;
            for (t = 0; t < d.p; ++t) {
                recover(&d, &b, t, gap);
                ++total;
            }
        }
    }
    ensure(minimum == (d.n == 576 ? 32u : 52u), "minimum separation");
    printf("length %u minimum %u completions %u\n", d.n, minimum, total);
    return 0;
}
