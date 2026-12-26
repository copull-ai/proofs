/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi (Copull)
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Finite checks for the three-scale polynomial. The accompanying proof
 * explains the passage from the finite checks to all coefficients.
 */
#include <stdio.h>
#include <stdlib.h>

typedef unsigned long long Word;
enum { DIGITS = 8, BASE = 10000, FIRST = 23, SECOND = 7 };
typedef struct { unsigned int v[DIGITS]; } Number;

static int space_byte(int x)
{
    return x == ' ' || x == '\t' || x == '\n' || x == '\r';
}

static int read_word(Word *out)
{
    Word x = 0;
    int c;
    unsigned digits = 0;
    do { c = getchar(); } while (space_byte(c));
    while (c >= '0' && c <= '9') {
        if (++digits > 10u) return 0;
        x = 10u * x + (unsigned)(c - '0');
        c = getchar();
    }
    if (!digits || x > 2147483647u || (c != EOF && !space_byte(c))) return 0;
    *out = x;
    return 1;
}

static int end_input(void)
{
    int c;
    do { c = getchar(); } while (space_byte(c));
    return c == EOF && !ferror(stdin);
}

/* In all calls m <= 2^31 and a < 10000 * 2^49. The sum fits in 64 bits. */
static Number step(Number x, Word m, Word a)
{
    int i;
    for (i = 0; i < DIGITS; ++i) {
        a += x.v[i] * m;
        x.v[i] = (unsigned)(a % BASE);
        a /= BASE;
    }
    if (a) exit(EXIT_FAILURE);
    return x;
}

static Number square(Word w)
{
    Number zero = {{0}};
    Number d = step(zero, 0, w);
    Number y = zero;
    int i;
    for (i = DIGITS; i-- > 0;) {
        y = step(y, BASE, d.v[i] * w);
    }
    return y;
}

static int less(Number a, Number b)
{
    int i;
    for (i = DIGITS; i-- > 0;) {
        if (a.v[i] != b.v[i]) return a.v[i] < b.v[i];
    }
    return 0;
}

static void display(Number x)
{
    int i = DIGITS - 1;
    while (i > 0 && !x.v[i]) --i;
    printf("%u", x.v[i]);
    while (i-- > 0) printf("%04u", x.v[i]);
}

/* The coefficient of y^i is 2*(-1)^(i-1)*Catalan(i-1) for i>0.
 * For degree i<=23 the Catalan convolution fits in 37 bits. */
static int series(void)
{
    Word a[FIRST] = {1};
    int i;
    for (i = 1; i < FIRST; ++i) {
        int j;
        Word t = 0;
        Word z = (4u * (unsigned)i - 2u) * a[i-1];
        Word den = (unsigned)i + 1u;
        if (z % den) return 0;
        a[i] = z / den;
        for (j = 0; j < i; ++j) t += a[j] * a[i-1-j];
        if (!a[i] || a[i] != t) return 0;
    }
    return a[FIRST-1] == 91482563640ULL;
}

/* Return the number of unpowered terms carrying the selected weight. */
static int terms(Word u, Word v)
{
    int i, j;
    int selected = 0;
    for (i = 0; i <= FIRST; ++i) {
        for (j = 0; j <= SECOND; ++j) {
            int x = 2*i - 1;
            int y = -3*(i-1) + 2*(j-2);
            int z = -(i-1) - 4*(j-2);
            if (x < -1 || x > 45 || y < -70 || y > 13 || z < -42 || z > 9)
                return 0;
            if (y+z > 9 || x+y+z > 9) return 0;
            if (u*(unsigned)i + v*(unsigned)j == u + 2u*v) {
                if (x != 1 || y != 0 || z != 0) return 0;
                ++selected;
            }
        }
    }
    return selected;
}

/* For each possible nonzero group of the square, record a support box. */
static int boxes(void)
{
    int i, j;
    unsigned a = 0, b = 0, c = 0;
    for (i = 0; i <= 2*FIRST; ++i) {
        if (i > 1 && i <= FIRST) continue;
        for (j = 0; j <= 2*SECOND; ++j) {
            int x = 2*i-2;
            int y = -3*(i-2)+2*(j-4);
            int z = -(i-2)-4*(j-4);
            if (j > 1 && j <= SECOND) continue;
            if (x < -2 || y < -140 || z < -84 || z > 18) return 0;
            if (x > 0 && x+y <= 0 && z <= 0) ++a;
            else if (x <= 0 && y > 0 && y+z <= 0) ++b;
            else if (x <= 0 && y <= 0 && z > 0) ++c;
            else return 0;
        }
    }
    return a == 207u && b == 14u && c == 4u;
}

/* With nine alternating blocks, cancellation would imply that 9 times
 * a partial sum equals i*2^114 for some 1 <= i < 9. */
static int boundaries(void)
{
    int i;
    unsigned residue = 1;
    for (i = 0; i < 114; ++i) residue = (2u * residue) % 9u;
    for (i = 1; i < 9; ++i) {
        if (((unsigned)i * residue) % 9u == 0u) return 0;
    }
    return 1;
}

int main(void)
{
    Number n = {{0}};
    Number top = {{1}};
    Word q, r, s, u, v, bits, bound;
    int i;
    if (!read_word(&q) || !read_word(&r) || !read_word(&s) ||
        !read_word(&u) || !read_word(&v) || !read_word(&bits) || !end_input())
        return EXIT_FAILURE;
    if (q < 3u || r < 141u || s < 85u || !u || !v) return EXIT_FAILURE;
    if (!series() || terms(u, v) != 1 || !boxes() || !boundaries()) return EXIT_FAILURE;
    n = step(step(step(step(n, 0, 9), s, 42), r, 70), q, 1);
    for (i = 0; i < 89; ++i) top = step(top, 2, 0);
    if (!less(n, top)) return EXIT_FAILURE;
    if (bits < 89u*67u + 180u + 113u + 9u + 60u + 8u) return EXIT_FAILURE;
    bound = 19u*85u*(3u+140u*q) + 19u*3u*(141u+84u*r) + 3u*141u*(85u+18u*s);
    if (!less(square(bound), n)) return EXIT_FAILURE;
    fputs("degree ", stdout);
    display(n);
    printf("\nsupport at most %llu\nsquared bound ", bound);
    display(square(bound));
    puts("\n192 terms, one distinguished weight, 225 square groups, PASS");
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
