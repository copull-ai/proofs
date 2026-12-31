/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi
 * https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Finite checker for the real projection of a residue equation.
 * The input supplies all analytic enclosures. There is no zeta evaluator.
 */
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define TOP UINT64_C(4294967296)
#define WORDS 6u

typedef struct { uint32_t limb[WORDS]; } Amount;
typedef struct { uint64_t n, m, x, y, u, v; } Point;
typedef struct {
    uint64_t count, mass, tail, e, p;
    Amount exact_mass, exact_tail;
} Trace;

enum { CLEAR = 0, INVALID = 2, INCONCLUSIVE = 3, INTERNAL = 4 };

/* Mellin.push. If reached, s + a*b <= (TOP-1) + (TOP-1)^2. */
static uint64_t push(uint64_t s, uint64_t a, uint64_t b)
{
    uint64_t z;
    if (s >= TOP) return TOP;
    if (a == 0 || b == 0) return s;
    if (a >= TOP || b >= TOP) return TOP;
    z = s + a * b;
    return z < TOP ? z : TOP;
}

/* Optional cross-check against a separately compiled scalar implementation. */
#ifdef MELLIN_COMPARE
extern uint64_t compare_step(uint64_t, uint64_t, uint64_t);
#endif

/* Independent single-step oracle. The division is outside the scalar kernel. */
static uint64_t oracle(uint64_t s, uint64_t a, uint64_t b)
{
    if (s >= TOP || (b != 0 && a > (TOP - 1u - s) / b)) return TOP;
    return s + a * b;
}

/* A finite trace of at most 2^64-1 rows, plus three initial words, fits
 * strictly below 2^192. The exact observer is separate from the stream
 * state. Each inner product including the incoming carry fits 64 bits. */
static Amount word(uint64_t x)
{
    Amount w = {{0}};
    w.limb[0] = (uint32_t)x;
    w.limb[1] = (uint32_t)(x >> 32);
    return w;
}

static int accumulate(Amount *sum, uint64_t a, uint64_t b)
{
    const Amount x = word(a), y = word(b);
    size_t i, j;
    for (i = 0; i < 2; ++i) {
        uint64_t carry = 0;
        for (j = 0; j < WORDS - i; ++j) {
            uint64_t t = sum->limb[i+j] + carry;
            if (j < 2) t += (uint64_t)x.limb[i] * y.limb[j];
            sum->limb[i+j] = (uint32_t)t;
            carry = t >> 32;
        }
        if (carry != 0) return 0;
    }
    return 1;
}

static int compare(Amount a, Amount b)
{
    size_t i = WORDS;
    while (i != 0) {
        --i;
        if (a.limb[i] != b.limb[i]) return a.limb[i] < b.limb[i] ? -1 : 1;
    }
    return 0;
}

static uint64_t reading(Amount a)
{
    size_t i;
    for (i = 1; i < WORDS; ++i) if (a.limb[i] != 0) return TOP;
    return a.limb[0];
}

/* x-y = Re E and u-v = Re(AP), in a single positive unit. */
static int bounded(uint64_t x, uint64_t y, uint64_t r)
{
    return (x >= y ? x - y : y - x) <= r;
}

static int valid_point(const Point *p, uint64_t e, uint64_t polar)
{
    Amount a = word(p->x), b = word(p->y);
    return bounded(p->x, p->y, e) && bounded(p->u, p->v, polar) &&
           accumulate(&a, p->v, 1) && accumulate(&b, p->u, 1) &&
           accumulate(&b, p->n, p->m) && compare(a, b) == 0;
}

static int covered(const Trace *r, uint64_t m)
{
    Amount high = r->exact_tail;
    return accumulate(&high, m, 1) && compare(r->exact_mass, high) <= 0;
}

static void start(Trace *r, uint64_t s, uint64_t e, uint64_t p, uint64_t t)
{
    r->count = 0;
    r->mass = push(s, 0, 0);
    r->tail = push(t, 0, 0);
    r->e = e;
    r->p = p;
    r->exact_mass = word(s);
    r->exact_tail = word(t);
}

static uint64_t charged(const Trace *r)
{
    return push(push(r->e, r->p, 1), r->tail, 1);
}

static int advance(Trace *r, uint64_t a, uint64_t b, uint64_t c, uint64_t d)
{
    if (r->count == UINT64_MAX) return 0;
    if (!accumulate(&r->exact_mass, a, b) || !accumulate(&r->exact_tail, c, d)) return 0;
    r->mass = push(r->mass, a, b);
    r->tail = push(r->tail, c, d);
    ++r->count;
    return 1;
}

static int consistent(const Trace *r)
{
    Amount due = r->exact_tail;
    uint64_t budget = charged(r);
    return accumulate(&due, r->e, 1) && accumulate(&due, r->p, 1) &&
        r->mass == reading(r->exact_mass) && r->tail == reading(r->exact_tail) &&
        budget == reading(due) &&
        ((budget < r->mass) == (reading(due) < TOP && compare(due, r->exact_mass) < 0));
}

/* One row, with exact arity, decimal words and LF or CRLF. Last LF optional.
 * -1 malformed, 0 end of stream, 1 complete row. */
static int row(FILE *in, size_t width, uint64_t *out)
{
    int ch = fgetc(in);
    size_t n = 0, len = 0;
    if (ch == EOF) return ferror(in) ? -1 : 0;
    for (;;) {
        uint64_t x = 0;
        while (ch == ' ' || ch == '\t') {
            if (++len > 512) return -1;
            ch = fgetc(in);
        }
        if (ch == '\r') {
            ch = fgetc(in);
            if (ch != '\n') return -1;
        }
        if (ch == '\n' || ch == EOF) return !ferror(in) && n == width ? 1 : -1;
        if (n == width || ch < '0' || ch > '9') return -1;
        do {
            uint64_t d = (uint64_t)(ch - '0');
            if (++len > 512 || x > (UINT64_MAX - d) / 10u) return -1;
            x = x * 10u + d;
            ch = fgetc(in);
        } while (ch >= '0' && ch <= '9');
        out[n++] = x;
    }
}

static int check_stream(FILE *in, int integer, int print_result)
{
    uint64_t v[6];
    int status;
    Point point = {0, 0, 0, 0, 0, 0};
    Trace r;
    if (row(in, 4, v) != 1) return INVALID;
    start(&r, v[0], v[1], v[2], v[3]);
    if (integer) {
        if (row(in, 6, v) != 1) return INVALID;
        point = (Point){v[0], v[1], v[2], v[3], v[4], v[5]};
        if (!valid_point(&point, r.e, r.p)) return INVALID;
    }
    while ((status = row(in, 4, v)) == 1) {
        if (!advance(&r, v[0], v[1], v[2], v[3])) return INVALID;
    }
    if (status < 0 || (integer && !covered(&r, point.m))) return INVALID;
    if (!consistent(&r)) return INTERNAL;
    status = charged(&r) < r.mass ? CLEAR : INCONCLUSIVE;
    if (status == CLEAR && integer && point.n != 0) return INTERNAL;
    if (print_result) {
        const char *text = status == CLEAR ?
            (integer ? "ORDER_ZERO" : "CLEAR_IF_BOUNDS_HOLD") : "INCONCLUSIVE";
        if (printf("%s rows=%" PRIu64 " mass=%" PRIu64 " budget=%" PRIu64
                   " integer_point=%s\n", text, r.count, r.mass, charged(&r),
                   integer ? "checked" : "not_supplied") < 0 || fflush(stdout)) return INTERNAL;
    }
    return status;
}

#define REQUIRE(x) do { if (!(x)) { fprintf(stderr, "check failed at line %d\n", __LINE__); return 0; } } while (0)

static int orders(void)
{
    uint64_t m, n, tests = 0, exact = 0, edge = 0;
    int polar;
    for (m = 1; m <= 32; ++m) {
        for (n = 0; n <= 8; ++n) {
            for (polar = -32; polar <= 32; ++polar) {
                int err = polar + (int)(m * n);
                uint64_t e = (uint64_t)(err < 0 ? -err : err);
                uint64_t p = (uint64_t)(polar < 0 ? -polar : polar);
                Point z = {n, m, (uint64_t)(err+32), 32, (uint64_t)(polar+32), 32};
                REQUIRE(valid_point(&z, e, p));
                REQUIRE(n*m <= e+p);
                ++tests;
                if (e+p < m) {
                    REQUIRE(n == 0);
                    ++exact;
                }
                if (e+p == m && n == 1) ++edge;
                ++z.x;
                REQUIRE(!valid_point(&z, e+1u, p));
            }
        }
    }
    REQUIRE(tests == 18720 && exact == 512 && edge == 560);
    printf("orders=%" PRIu64 " strict=%" PRIu64 " equality_order_one=%" PRIu64 "\n",
           tests, exact, edge);
    return 1;
}

static int transition(uint64_t s, uint64_t a, uint64_t b)
{
    uint64_t y = push(s, a, b);
    Amount sum = word(s);
    REQUIRE(accumulate(&sum, a, b));
    REQUIRE(y == reading(sum) && y == oracle(s, a, b));
    REQUIRE(y == push(s, b, a));
#ifdef MELLIN_COMPARE
    REQUIRE(y == compare_step(s, a, b));
#endif
    return 1;
}

static uint64_t draw(uint64_t *state)
{
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static int streams(void)
{
    const uint64_t values[] = {0, 1, 2, 3, 65535, 65536, 65537,
        TOP-2, TOP-1, TOP, TOP+1, UINT64_MAX/2u, UINT64_MAX-1u, UINT64_MAX};
    const size_t n = sizeof values / sizeof values[0];
    size_t i, j, k;
    uint64_t seed = UINT64_C(131725);
    Trace r;
    for (i = 0; i < n; ++i)
        for (j = 0; j < n; ++j)
            for (k = 0; k < n; ++k)
                REQUIRE(transition(values[i], values[j], values[k]));
    for (i = 0; i < 65536; ++i) {
        uint64_t a, b, c, d;
        if (i % 256u == 0) start(&r, i, 5, 7, 1);
        a = draw(&seed) & 8191u;
        b = draw(&seed) & 8191u;
        c = draw(&seed) & 4095u;
        d = draw(&seed) & 4095u;
        REQUIRE(transition(r.mass, a, b));
        REQUIRE(transition(r.tail, c, d));
        REQUIRE(advance(&r, a, b, c, d));
        REQUIRE(consistent(&r));
        if (i % 256u == 255u) {
            REQUIRE(advance(&r, UINT64_MAX, UINT64_MAX, TOP, TOP));
            REQUIRE(consistent(&r) && charged(&r) == TOP && r.mass == TOP);
            REQUIRE(advance(&r, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX));
            REQUIRE(consistent(&r) && r.exact_mass.limb[4] != 0);
        }
    }
    printf("boundary_triples=%zu stream_steps=65536 large_steps=512\n", n*n*n);
    return 1;
}

static int example(const char *text, int integer, int expected)
{
    FILE *f = tmpfile();
    int ok;
    if (!f) return 0;
    ok = fputs(text, f) >= 0 && !fflush(f) && !fseek(f, 0, SEEK_SET) &&
        check_stream(f, integer, 0) == expected;
    return fclose(f) == 0 && ok;
}

static int limits(void)
{
    Trace r;
    Amount full = {{UINT32_MAX, UINT32_MAX, UINT32_MAX,
                    UINT32_MAX, UINT32_MAX, UINT32_MAX}};
    Point w = {2, UINT64_MAX, UINT64_MAX, 0, 0, UINT64_MAX};
    char padded[515];
    REQUIRE(!accumulate(&full, 1, 1));
    REQUIRE(valid_point(&w, UINT64_MAX, UINT64_MAX));
    w.n = UINT64_MAX;
    REQUIRE(!valid_point(&w, UINT64_MAX, UINT64_MAX));
    start(&r, TOP, TOP-1, 0, 0);
    REQUIRE(consistent(&r) && charged(&r) < r.mass);
    REQUIRE(advance(&r, 1, 1, 1, 1));
    REQUIRE(consistent(&r) && charged(&r) == r.mass && r.mass == TOP);
    r.count = UINT64_MAX;
    REQUIRE(!advance(&r, 0, 0, 0, 0));
    REQUIRE(example("4294967296 4294967295 0 0\n0 4294967296 0 0 0 0\n", 1, CLEAR));
    REQUIRE(example("4294967297 4294967296 0 0\n0 4294967297 0 0 0 0\n", 1, INCONCLUSIVE));
    REQUIRE(example("18446744073709551615 0 0 0\n"
                    "0 18446744073709551615 0 0 0 0\n", 1, CLEAR));
    REQUIRE(example("0 18446744073709551615 18446744073709551615 0\n"
                    "2 18446744073709551615 18446744073709551615 0 "
                    "0 18446744073709551615\n", 1, INCONCLUSIVE));
    memset(padded, ' ', sizeof padded);
    memcpy(padded, "1 0 0 0", 7);
    padded[512] = '\0';
    REQUIRE(example(padded, 0, CLEAR));
    padded[512] = ' ';
    padded[513] = '\0';
    REQUIRE(example(padded, 0, INVALID));
    return 1;
}

static int controls(void)
{
    Amount max = word(UINT64_MAX);
    const uint64_t hi = UINT64_MAX;
    REQUIRE(accumulate(&max, hi, hi) && accumulate(&max, hi, 1));
    REQUIRE(max.limb[0] == UINT32_MAX && max.limb[1] == UINT32_MAX &&
        max.limb[2] == UINT32_MAX && max.limb[3] == UINT32_MAX &&
        max.limb[4] == 0 && max.limb[5] == 0);
    REQUIRE(example("0 2 2 1\n0 7 3 1 4 2\n3 3 1 1\n", 1, CLEAR));
    REQUIRE(example("7 4 3 0\n1 7 4 0 0 3\n", 1, INCONCLUSIVE));
    REQUIRE(example("7 4 3 0\n1 7 4 0 3 0\n", 1, INVALID));
    REQUIRE(example("0 2 2 1\n0 6 3 1 4 2\n3 3 1 1\n", 1, INVALID));
    REQUIRE(example("0 0 0 0\n0 0 1 0 1 0\n", 1, INVALID));
    REQUIRE(example("0 0 0 0\n1 1 0 0 0 1\n", 1, INVALID));
    REQUIRE(example("0 0 0 0\n0 0 0 0 0 0\n4294967296 4294967296 0 1\n", 1, INVALID));
    REQUIRE(example("0 0 0 0\n1 0 0 0 0 0\n", 1, INCONCLUSIVE));
    REQUIRE(example("0 0 0 0\r\n4294967296 4294967296 0 1", 0, CLEAR));
    REQUIRE(example("0 18446744073709551615 1 0\n1 1 0 0\n", 0, INCONCLUSIVE));
    REQUIRE(example("18446744073709551616 0 0 0\n", 0, INVALID));
    REQUIRE(example("0 0 -1 0\n", 0, INVALID));
    REQUIRE(example("0 0 1\n", 0, INVALID));
    REQUIRE(example("1 2 3 4 5\n", 0, INVALID));
    REQUIRE(example("0 0 0 0\n\n", 0, INVALID));
    REQUIRE(example("0 0 0 0\n1 1 1 x", 0, INVALID));
    REQUIRE(example("0 0 0 0\n1 1 0 0\r", 0, INVALID));
    return 1;
}

int main(int argc, char **argv)
{
    int rc;
    if (argc == 1 || (argc == 2 && !strcmp(argv[1], "--self-test"))) {
        if (!orders() || !streams() || !limits() || !controls()) return INTERNAL;
        if (puts("PASS") == EOF || fflush(stdout)) return INTERNAL;
        return 0;
    }
    if (argc != 2 || (strcmp(argv[1], "--check") && strcmp(argv[1], "--integer"))) {
        fputs("usage: mellin-residue-cert [--self-test | --check | --integer]\n", stderr);
        return INVALID;
    }
    rc = check_stream(stdin, !strcmp(argv[1], "--integer"), 1);
    if (rc == INVALID) fputs("invalid input, inconsistent point, or uncovered lower sum\n", stderr);
    if (rc == INTERNAL) fputs("internal arithmetic or output error\n", stderr);
    return rc;
}
