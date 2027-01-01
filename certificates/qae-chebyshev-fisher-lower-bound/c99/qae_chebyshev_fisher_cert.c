/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Exact certificate reader for the four noiseless amplitude scales.
 * Format, inequalities, and bounds on every product are in spec/FORMAT.md.
 * No floating-point instructions or host-sized integer extensions are used.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t U;
#define GRID UINT64_C(10000000)
#define RADIX UINT64_C(65536)
#define CELLS UINT64_C(128)
#define MAX_BILL UINT64_C(10000)
#define MAX_SHOTS 128u
#define MAX_BINARY 96u
#define LIMBS 8u
#define TOKEN 96u

extern U l_Qae_stamp(U, U, U, U, U, U, U, U, U, U);

typedef struct {
    FILE *stream;
    const char *name;
    unsigned long tokens;
} Input;

typedef struct {
    U bill, weight;
    size_t shots;
    U depth[MAX_SHOTS];
} Path;

typedef struct {
    U cap, budget, upper;
    U limit[3];
    size_t blocks;
    Path prefix, example, worst;
} Record;

typedef struct {
    U i, j, u, v;
} Anchor;

typedef struct { uint32_t limb[LIMBS]; } Wide;

static void require(const Input *in, int ok, const char *what) {
    if (!ok) {
        (void)fprintf(stderr, "%s token %lu rejected %s\n", in->name, in->tokens, what);
        exit(EXIT_FAILURE);
    }
}

static int space_char(int c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

static int next_char(Input *in) {
    int c;
    do {
        c = fgetc(in->stream);
    } while (space_char(c));
    require(in, !ferror(in->stream), "input error");
    return c;
}

static void token(Input *in, char s[TOKEN]) {
    int c = next_char(in);
    size_t n = 0;
    ++in->tokens;
    require(in, c != EOF, "unexpected end");
    do {
        require(in, c >= '!' && c <= '~' && n + 1 < TOKEN, "invalid token");
        s[n++] = (char)c;
        c = fgetc(in->stream);
    } while (c != EOF && !space_char(c));
    require(in, !ferror(in->stream), "input error");
    s[n] = '\0';
}

static void label(Input *in, const char *expected) {
    char s[TOKEN];
    token(in, s);
    require(in, strcmp(s, expected) == 0, expected);
}

static void decimal(Input *in, char s[TOKEN]) {
    size_t i;
    token(in, s);
    require(in, s[0] != '0' || s[1] == '\0', "leading zero");
    for (i = 0; s[i] != '\0'; ++i) {
        require(in, s[i] >= '0' && s[i] <= '9', "unsigned decimal");
    }
}

static U number(Input *in, U high) {
    U n = 0;
    size_t i;
    char s[TOKEN];
    decimal(in, s);
    for (i = 0; s[i] != '\0'; ++i) {
        U digit = (U)(s[i] - '0');
        require(in, n < high / 10u || (n == high / 10u && digit <= high % 10u),
                "number out of range");
        n = n * 10u + digit;
    }
    return n;
}

static void expect(Input *in, U n, const char *why) {
    U value = number(in, UINT64_MAX);
    require(in, value == n, why);
}

static U degree(U n) { return 2u * n + 1u; }
static U square(U a) { return a * a; }
static U weight(U n) { return square(degree(n)); }
static U charge(U n) { return n == 0 ? 1u : n; }

static U gcd_pair(U a, U b) {
    while (b != 0) {
        U t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Insert shots in increasing order for a reproducible rounding convention.
 * The reported rounds retain their original order in the input. */
static void add_shot(const Input *in, Path *path, U m, U depth) {
    size_t j = path->shots;
    require(in, depth <= m && j < MAX_SHOTS, "shot limit or depth");
    while (j > 0 && path->depth[j - 1] > depth) {
        path->depth[j] = path->depth[j - 1];
        --j;
    }
    path->depth[j] = depth;
    ++path->shots;
    path->bill += charge(depth);
    path->weight += weight(depth);
    require(in, path->bill <= MAX_BILL, "query limit");
}

static U batch(Input *in, Path *path, U m, int base) {
    U count = number(in, MAX_SHOTS);
    U bill = number(in, MAX_BILL);
    U reported = number(in, UINT64_MAX);
    U first_bill = path->bill, first_weight = path->weight;
    U i, previous = 0;
    for (i = 0; i < count; ++i) {
        U n = number(in, m);
        U s = number(in, MAX_SHOTS);
        require(in, s > 0 && (!base || i == 0 || n > previous), "multiplicity or order");
        previous = n;
        while (s > 0) {
            add_shot(in, path, m, n);
            --s;
        }
    }
    require(in, path->bill - first_bill == bill, "batch query count");
    require(in, path->weight - first_weight == reported, "batch Fisher weight");
    return bill;
}

static U margin(const Input *in, U m, const Path *p) {
    U cap = weight(m) * p->bill;
    U used = m * p->weight;
    require(in, used <= cap, "depth inequality");
    return cap - used;
}

static int has_depth(const Path *p, U n) {
    size_t i;
    for (i = 0; i < p->shots; ++i) {
        if (p->depth[i] == n) return 1;
    }
    return 0;
}

/* Read every field from the returned word and the three public parameters.
 * In particular h and the exact margin share the quotient h+c. */
static void decode(const Input *in, U m, const Anchor *a, U word, const Path *p) {
    U q = word % RADIX;
    U b = word / RADIX % RADIX;
    U c = word / square(RADIX) % RADIX;
    U u = word / square(RADIX) / RADIX;
    U width = m * RADIX;
    U z, h, gap, v;
    require(in, word > 0 && q == p->bill && u == a->u, "key digits");
    require(in, weight(m) * q >= m * b && degree(a->i) * u > 0, "key residual");
    z = weight(m) * q - m * b;
    require(in, z / width >= c, "key quotient");
    h = z / width - c;
    gap = c * width + z % width;
    v = (degree(a->i) * u - 1u) / degree(a->j);
    require(in, h < RADIX && b + RADIX * h == p->weight, "recovered weight");
    require(in, gap == margin(in, m, p) && v == a->v, "recovered margin or coefficient");
}

static void check_word(Input *in, U m, const Anchor *a, const Path *p) {
    U q = p->bill, w = p->weight;
    U gap = margin(in, m, p);
    U c = gap / (m * RADIX);
    U key = l_Qae_stamp(m, q, w % RADIX, w / RADIX, c, gap, a->i, a->j, a->u, a->v);
    require(in, key != 0, "unexpected scalar rejection");
    expect(in, key, "scalar mismatch");
    decode(in, m, a, key, p);
}

static void check_anchor(Input *in, const Record *r) {
    Anchor a;
    U i, j;
    label(in, "ANCHOR");
    a.i = number(in, r->cap);
    a.j = number(in, r->cap);
    a.u = number(in, RADIX - 1u);
    a.v = number(in, RADIX - 1u);
    require(in, a.i > a.j && a.j > 0 && has_depth(&r->prefix, 0), "degree-one anchor");
    require(in, has_depth(&r->prefix, a.i) && has_depth(&r->prefix, a.j), "absent probe");
    i = degree(a.i);
    j = degree(a.j);
    require(in, gcd_pair(i, j) == 1 && i * a.u == j * a.v + 1u, "coprime witness");
    require(in, a.u < j && a.v < i, "noncanonical witness");
    label(in, "WORDS");
    check_word(in, r->cap, &a, &r->prefix);
    check_word(in, r->cap, &a, &r->example);
    check_word(in, r->cap, &a, &r->worst);
}

/* Exact dyadic binary tests. All limb operations check the outgoing carry.
 * With at most 96 shots, 193 exponent bits plus the unit bit suffice. */
static void add_multiple(const Input *in, Wide *a, const Wide *b, uint32_t m) {
    U carry = 0;
    size_t i;
    for (i = 0; i < LIMBS; ++i) {
        U z = carry + (U)a->limb[i] + (U)b->limb[i] * m;
        a->limb[i] = (uint32_t)z;
        carry = z >> 32;
    }
    require(in, carry == 0, "wide arithmetic overflow");
}

static void scale_two(const Input *in, Wide *a, size_t count) {
    while (count != 0) {
        add_multiple(in, a, a, 1u);
        --count;
    }
}

static int compare_wide(const Wide *a, const Wide *b) {
    size_t i = LIMBS;
    while (i > 0) {
        --i;
        if (a->limb[i] < b->limb[i]) return -1;
        if (a->limb[i] > b->limb[i]) return 1;
    }
    return 0;
}

static void expect_wide(Input *in, const Wide *expected, const char *why) {
    Wide value = {{0}};
    Wide unit = {{1}};
    size_t i;
    char s[TOKEN];
    decimal(in, s);
    for (i = 0; s[i] != '\0'; ++i) {
        add_multiple(in, &value, &value, 9u);
        add_multiple(in, &value, &unit, (uint32_t)(s[i] - '0'));
    }
    require(in, compare_wide(&value, expected) == 0, why);
}

static void binary(Input *in, const Path *p) {
    Wide left[MAX_BINARY + 1u] = {{{1}}};
    Wide right[MAX_BINARY + 1u] = {{{1}}};
    Wide sum0 = {{0}}, sum1 = {{0}}, overlap = {{0}};
    Wide one = {{1}}, support = {{1}};
    size_t i, k, z = 0, t, exponent;
    label(in, "BINARY");
    require(in, p->shots <= MAX_BINARY, "binary sample size");
    for (i = 0; i < p->shots; ++i) {
        if (degree(p->depth[i]) % 3u == 0) ++z;
    }
    t = p->shots - z;
    exponent = 2u * t > p->shots ? 2u * t : p->shots;
    expect(in, (U)z, "deterministic shots");
    expect(in, (U)t, "ordinary shots");
    expect(in, (U)exponent, "dyadic exponent");

    /* Coefficients of (1+3X)^t and (1+X)^t. The second distribution
     * is restricted to the common support on all z deterministic shots. */
    for (k = 1; k <= t; ++k) {
        for (i = k; i > 0; --i) {
            add_multiple(in, &left[i], &left[i - 1], 3u);
            add_multiple(in, &right[i], &right[i - 1], 1u);
        }
    }
    for (i = 0; i <= t; ++i) {
        const Wide *small;
        scale_two(in, &left[i], exponent - 2u * t);
        scale_two(in, &right[i], exponent - p->shots);
        add_multiple(in, &sum0, &left[i], 1u);
        add_multiple(in, &sum1, &right[i], 1u);
        small = compare_wide(&left[i], &right[i]) < 0 ? &left[i] : &right[i];
        add_multiple(in, &overlap, small, 1u);
    }
    scale_two(in, &one, exponent);
    scale_two(in, &support, exponent - z);
    require(in, compare_wide(&sum0, &one) == 0 && compare_wide(&sum1, &support) == 0,
            "binary mass conservation");
    expect_wide(in, &overlap, "binary overlap");
    scale_two(in, &one, 1u);
    expect_wide(in, &one, "binary prior denominator");
}

static U ceil_root(U n) {
    U low = 0, high = RADIX;
    while (low < high) {
        U mid = low + (high - low) / 2u;
        if (square(mid) < n) low = mid + 1u;
        else high = mid;
    }
    return low;
}

/* Within a cell, b bounds the right-hand amplitude, rounded upward.
 * Round each product down, then round the distance upward. */
static U cell_mass(const Path *path, U gap, U b) {
    U den = 2u * (square(GRID) - square(b));
    U x = RADIX;
    size_t i;
    for (i = 0; i < path->shots; ++i) {
        U penalty = square(degree(path->depth[i]) * gap);
        if (penalty >= den) return 0;
        x = x * (den - penalty) / den;
        if (x == 0) return 0;
    }
    return RADIX - ceil_root(square(RADIX) - square(x));
}

static U lower_tail(const Path *path, U L, U Umax, U gap) {
    U i, total = 0;
    U span = Umax - L - gap;
    for (i = 1; i <= CELLS; ++i) {
        U b = L + gap + (i * span + CELLS - 1u) / CELLS;
        total += cell_mass(path, gap, b);
    }
    return total * span;
}

static void check_tail(Input *in, const Record *r, U a, U b, U pct) {
    U gap, mass, next, threshold;
    U den = (b - a) * CELLS * RADIX;
    label(in, "TAIL");
    expect(in, pct, "quantile");
    gap = number(in, GRID / 10u);
    require(in, gap > 0 && gap + 1u < b - a, "gap");
    mass = lower_tail(&r->worst, a, b, gap);
    next = lower_tail(&r->worst, a, b, gap + 1u);
    threshold = (100u - pct) * den;
    require(in, 100u * mass > threshold, "tail threshold");
    require(in, 100u * next <= threshold, "next gap still certified");
    expect(in, mass, "tail mass");
    expect(in, den, "tail normalizer");
    expect(in, gap * r->budget, "scaled numerator");
    expect(in, 2u * GRID, "radius denominator");
}

static void prior(Input *in, const Record *r, const char *name, U a, U b) {
    U num = 3u * square(GRID) - square(a) - a * b - square(b);
    U den = 12u * square(GRID);
    U h = gcd_pair(num, den);
    label(in, "PRIOR");
    label(in, name);
    expect(in, a, "lower endpoint");
    expect(in, b, "upper endpoint");
    /* Reduce the fixed prior factor before multiplying by W. */
    num /= h;
    den /= h;
    require(in, r->upper > 0 && r->upper <= UINT64_MAX / den, "mean risk range");
    den *= r->upper;
    h = gcd_pair(num, den);
    expect(in, num / h, "mean risk numerator");
    expect(in, den / h, "mean risk denominator");
    check_tail(in, r, a, b, 68);
    check_tail(in, r, a, b, 95);
    check_tail(in, r, a, b, 99);
}

static void budget_blocks(Input *in, Record *r, unsigned id) {
    size_t i;
    size_t expected = id <= 2u ? 0u : (id == 3u ? 3u : 1u);
    label(in, "BLOCKS");
    expect(in, (U)expected, "number of blocks");
    r->blocks = expected;
    r->worst = r->prefix;
    for (i = 0; i < expected; ++i) {
        U b = number(in, r->budget);
        require(in, b > 0, "empty block");
        r->limit[i] = b;
        while (b > 0) {
            U depth = b < r->cap ? b : r->cap;
            add_shot(in, &r->worst, r->cap, depth);
            b -= depth;
        }
    }
    require(in, r->worst.bill == r->budget && r->worst.weight == r->upper,
            "concentrated budget or weight");
}

static void worked_path(Input *in, Record *r, unsigned id) {
    U rounds, i, W;
    label(in, "PATH");
    rounds = number(in, MAX_SHOTS);
    W = number(in, r->upper);
    if (id <= 2u) require(in, rounds == 1, "fixed round count");
    else if (id == 3u) require(in, rounds == 4, "four-round path");
    else require(in, rounds >= 2, "adaptive example");
    r->example = r->prefix;
    for (i = 1; i < rounds; ++i) {
        size_t before = r->example.shots;
        U bill;
        label(in, "ROUND");
        bill = batch(in, &r->example, r->cap, 0);
        require(in, bill > 0, "empty round");
        if (id == 3u) {
            require(in, bill == r->limit[i - 1u], "round budget");
        } else {
            require(in, r->example.shots == before + 1, "adaptive round size");
        }
    }
    require(in, r->example.bill == r->budget && r->example.weight == W,
            "worked trajectory");
    check_anchor(in, r);
    if (id <= 2u) binary(in, &r->prefix);
}

static U ceil_ratio(U a, U b) {
    return a / b + (a % b != 0 ? 1u : 0u);
}

/* Uniform-prior mean square risk for arbitrary estimates. The test
 * function is (1-a^2) times a trapezoid with fractional edge widths
 * 1/k and 1/(s*k). Round the mean down and both losses up. */
static void mean_risk(const Input *in, const Record *r, unsigned id,
                      U l, U h, U s) {
    const U scale = UINT64_C(1000000000);
    U width = h - l, edge = 100u*h - width;
    U k = 100u, J, mean, loss, denom, cube = s*s*s;
    require(in, r->upper <= UINT64_C(40050000), "risk range");
    require(in, square(s) * (square(10000u) - square(edge)) <= square(10000u),
            "upper edge weight");
    J = 4u*r->upper + 2u;
    denom = J * square(width);
    while (3u*k*(k + 1u)*10000u < denom) ++k;
    require(in, k <= 8000u, "edge width");
    mean = scale * (30000u - l*l - l*h - h*h) / 30000u;
    loss = ceil_ratio(scale*(cube + 1u), 3u*k*cube);
    loss += ceil_ratio(scale*(cube + 1u)*k*10000u, denom*cube);
    (void)printf("%" PRIu64 "\t%u\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
                 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64 "\n",
                 r->cap, id, r->budget, r->upper, l, h, k, s*k,
                 mean > loss ? mean - loss : 0, scale*J);
}

static void read_case(Input *in, U m, unsigned id, int report) {
    static const char *const names[5] = {
        "fixed-a", "fixed-b", "four-round", "fixed-cost", "variable-cost"
    };
    static const unsigned tenths[16] = {
        56, 42, 48, 22, 26, 30, 34, 38, 42, 46, 48, 56, 64, 70, 80, 95
    };
    Record r = {0};
    U gap, info;
    r.cap = m;
    label(in, "CASE");
    expect(in, id, "case order");
    label(in, id <= 5u ? names[id - 1u] : "any");
    r.budget = number(in, MAX_BILL);
    require(in, r.budget > 0, "zero budget");
    if (id > 2u) {
        U expected = (m * tenths[id - 3u] + 5u) / 10u;
        require(in, r.budget == expected, "budget convention");
    }
    r.upper = number(in, UINT64_MAX);
    gap = number(in, UINT64_MAX);
    info = number(in, UINT64_MAX);
    label(in, "BASE");
    (void)batch(in, &r.prefix, m, 1);
    require(in, (id <= 5u) == (r.prefix.shots > 0), "prefix convention");
    budget_blocks(in, &r, id);
    require(in, gap == margin(in, m, &r.worst), "Fisher margin");
    require(in, info == 4u * r.upper, "angular information");
    if (id <= 5u) worked_path(in, &r, id);
    prior(in, &r, "standard", UINT64_C(1000000), UINT64_C(9000000));
    prior(in, &r, "wide", UINT64_C(100000), UINT64_C(9900000));
    label(in, "ENDCASE");
    if (report) {
        mean_risk(in, &r, id, 10u, 90u, 2u);
        mean_risk(in, &r, id, 1u, 99u, 4u);
    }
}

static void file_check(const char *file, U m, int report) {
    Input in = {NULL, file, 0};
    unsigned id;
    in.stream = fopen(file, "rb");
    require(&in, in.stream != NULL, "open");
    label(&in, "QAE");
    expect(&in, 1, "format");
    expect(&in, m, "scale");
    expect(&in, 18, "case count");
    expect(&in, GRID, "grid");
    expect(&in, RADIX, "radix");
    expect(&in, CELLS, "cell count");
    for (id = 1; id <= 18; ++id) read_case(&in, m, id, report);
    label(&in, "END");
    require(&in, next_char(&in) == EOF, "extra data");
    require(&in, fclose(in.stream) == 0, "close");
    if (!report) (void)printf("M=%" PRIu64 "  18 bounds, 108 tail thresholds, 2 dyadic tests, 15 words\n", m);
}

int main(int argc, char **argv) {
    static const U depths[4] = {125, 260, 540, 1000};
    static const char *const files[4] = {
        "examples/bounds_125.txt", "examples/bounds_260.txt",
        "examples/bounds_540.txt", "examples/bounds_1000.txt"
    };
    size_t i;
    int report = argc > 1 && strcmp(argv[1], "--risk") == 0;
    int start = 1 + report;
    if (argc != start && argc != start + 4) {
        (void)fprintf(stderr, "usage: %s [--risk] [file125 file260 file540 file1000]\n", argv[0]);
        return EXIT_FAILURE;
    }
    if (report) {
        (void)puts("M\tid\tbudget\tweight_upper\tlo_pct\thi_pct\tk_left\tk_right\tmse_num\tmse_den");
    }
    for (i = 0; i < 4; ++i) {
        file_check(argc == start ? files[i] : argv[i + (size_t)start], depths[i], report);
    }
    if (!report) {
        (void)puts("PASS 72 information bounds, 144 prior averages, 432 thresholds, "
                   "8 binary overlaps, 60 scalar round trips");
    }
    if (fflush(stdout) != 0 || ferror(stdout)) return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
