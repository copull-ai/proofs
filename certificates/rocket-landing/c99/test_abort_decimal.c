/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Independent base-10000 comparison for the signed squared-difference
 * evaluator. Build without linking the report checker a second time.
 */
#include "gfold_abort_gate.c"
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    uint64_t seed;
    uint32_t count, disagreements;
} Tests;

static uint64_t word(Tests *s)
{
    s->seed ^= s->seed << 13;
    s->seed ^= s->seed >> 7;
    s->seed ^= s->seed << 17;
    return s->seed;
}

static void add_square(uint64_t a[10], int64_t x)
{
    uint64_t v = (uint64_t)(x < 0 ? -x : x);
    uint64_t d[5];
    int i, j;
    for (i = 0; i < 5; ++i) {
        d[i] = v % 10000u;
        v /= 10000u;
    }
    for (i = 0; i < 5; ++i) {
        for (j = 0; j < 5; ++j) {
            a[i + j] += d[i] * d[j];
        }
    }
    for (i = 0; i < 9; ++i) {
        a[i + 1] += a[i] / 10000u;
        a[i] %= 10000u;
    }
}

static int reference(Vector v, int64_t t)
{
    uint64_t a[10] = {0}, b[10] = {0};
    int i;
    if (t < 0) {
        return 1;
    }
    add_square(a, v.x);
    add_square(a, v.y);
    add_square(a, v.z);
    add_square(b, t);
    for (i = 9; i >= 0; --i) {
        if (a[i] != b[i]) {
            return a[i] > b[i] ? 1 : -1;
        }
    }
    return 0;
}

static void trial(Tests *s, Vector v, int64_t t)
{
    ++s->count;
    if (reference(v, t) != compare(v, t)) {
        ++s->disagreements;
    }
}

int main(void)
{
    Tests s = {UINT64_C(9872346782431), 0, 0};
    int i;
    for (i = 0; i < 65536; ++i) {
        const int64_t a = (int64_t)(word(&s) % UINT64_C(6000000000000001));
        const int64_t x = (int64_t)(word(&s) % UINT64_C(20000000000000001));
        const int64_t y = (int64_t)(word(&s) % UINT64_C(20000000000000001));
        const int64_t z = (int64_t)(word(&s) % UINT64_C(20000000000000001));
        const int64_t t = (int64_t)(word(&s) % UINT64_C(20000000000000002));
        const Vector v = {a,-2*a,2*a};
        const Vector w = {-x,y,-z};
        const Vector p = {x,1,0};
        trial(&s, v, 3 * a);
        trial(&s, v, 3 * a + 1);
        trial(&s, v, 3 * a - 1);
        trial(&s, w, t);
        trial(&s, p, x);
        trial(&s, p, x + 1);
    }
    printf("Decimal checks %" PRIu32 ", disagreements %" PRIu32 "\n",
           s.count, s.disagreements);
    return s.disagreements != 0;
}

