/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Independent integer checks for the two polar maps. */
#include "gfold_int_solver.c"
#include <stdio.h>
#include <inttypes.h>

typedef struct { uint64_t count, middle, aborts, random; } Counts;

static uint64_t next(Counts *s)
{
    s->random ^= s->random << 7;
    s->random ^= s->random >> 13;
    s->random ^= s->random << 19;
    return s->random;
}

/* Within this audit domain the full radicand fits one signed word. */
static int64_t radius(const int64_t *a, int dim)
{
    int64_t norm = 0, l = 0, r = 290 * GFOLD_S;
    int i;
    for (i = 0; i < dim; ++i) {
        norm += a[i] * a[i];
    }
    for (i = 0; i < 30 && l < r; ++i) {
        const int64_t m = (l + r) / 2;
        if (m * m < norm) {
            l = m + 1;
        } else {
            r = m;
        }
    }
    return l;
}

static int64_t mag(int64_t v)
{
    return v < 0 ? -v : v;
}

static int verify_one(Counts *s, const int64_t *a, int dim)
{
    const int64_t t = a[dim];
    const int64_t n = radius(a, dim);
    int64_t b[4], sq = 0;
    int i, valid;
    ++s->count;
    for (i = 0; i <= dim; ++i) {
        if (mag(a[i]) > 167 * GFOLD_S) {
            return 0;
        }
        b[i] = a[i];
    }
    valid = polar(b, dim);
    if (!valid) {
        ++s->aborts;
    }
    for (i = 0; i < dim; ++i) {
        sq += b[i] * b[i];
    }
    if (valid != (b[dim] >= -128 * GFOLD_S) || b[dim] > 0 ||
        sq > b[dim] * b[dim]) {
        return 0;
    }
    if (t >= n) {
        return !sq && !b[dim];
    }
    if (t <= -n) {
        for (i = 0; i <= dim; ++i) {
            if (a[i] != b[i]) {
                return 0;
            }
        }
        return 1;
    }
    ++s->middle;
    /* Check the signed quotient by its defining remainder interval. */
    if (n - t + 2 * b[dim] < 0 || n - t + 2 * b[dim] > 1) {
        return 0;
    }
    for (i = 0; i < dim; ++i) {
        const int64_t residual = mag(a[i]) * (-b[dim]) - n * mag(b[i]);
        if (a[i] * b[i] < 0 || residual < 0 || residual >= n) {
            return 0;
        }
    }
    return 1;
}

static int test_dimension(Counts *s, int dim)
{
    const int64_t cap = 167 * GFOLD_S;
    int64_t a[4];
    int i, j;
    int end = dim == 2 ? 4913 : 83521;
    for (j = 0; j < end; ++j) {
        int n = j;
        for (i = 0; i <= dim; ++i) {
            a[i] = n % 17 - 8;
            n /= 17;
        }
        if (!verify_one(s, a, dim)) {
            return 0;
        }
    }
    for (j = 0; j < 65536; ++j) {
        int64_t r;
        for (i = 0; i <= dim; ++i) {
            a[i] = (int64_t)(next(s) % (uint64_t)(2 * cap + 1)) - cap;
            if (j < 16) {
                a[i] = j & (1 << i) ? cap : -cap;
            }
        }
        if (!verify_one(s, a, dim)) {
            return 0;
        }
        r = radius(a, dim);
        if (r > 0 && r < cap) {
            for (i = -1; i <= 1; ++i) {
                a[dim] = r + i;
                if (!verify_one(s, a, dim)) {
                    return 0;
                }
                a[dim] = -r + i;
                if (!verify_one(s, a, dim)) {
                    return 0;
                }
            }
        }
    }
    return 1;
}

int main(void)
{
    Counts s = {0, 0, 0, UINT64_C(17016719236781)};
    if (!test_dimension(&s, 2) || !test_dimension(&s, 3)) {
        return 1;
    }
    printf("Verified %" PRIu64 " polar updates including %" PRIu64
           " middle cases and %" PRIu64 " range rejections.\n", s.count,s.middle,s.aborts);
    return 0;
}
