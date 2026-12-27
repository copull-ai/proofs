/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Bind the physical 32-bit block of lmtlssss/benchmarks PR 103 to the
 * fixed C header and to every node of the supplied square reference.
 * The 31 high port numbers are witnesses from speedrunpapi, revision
 * 22fcb766f1d9cf5e93c316f08b12e07b7154ffb5, square-size.
 */
#include "net.h"
#include <inttypes.h>
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

enum { HALF = 32, WORD = 64, TOTAL = 128, CELLS = 545, ZERO = HALF + CELLS,
       REF_NODES = 2376, HEADER_BYTES = 512 };

typedef struct {
    unsigned arity, pins[6];
    uint64_t table;
} Cell;

typedef struct {
    Cell cell[CELLS];
    unsigned port[WORD], index[NODES], count, rows;
} Block;

typedef struct {
    Network *net;
    unsigned next, zero, pairs, rows, muxes, copies;
} Assembly;

typedef struct {
    char text[HEADER_BYTES];
    size_t len;
} Line;

static const uint64_t mask[6] = {
    UINT64_C(0xaaaaaaaaaaaaaaaa), UINT64_C(0xcccccccccccccccc),
    UINT64_C(0xf0f0f0f0f0f0f0f0), UINT64_C(0xff00ff00ff00ff00),
    UINT64_C(0xffff0000ffff0000), UINT64_C(0xffffffff00000000)
};

static unsigned known(Network *net, const char *name)
{
    unsigned before = net->n;
    unsigned id = symbol(net, name);
    require(id < before, "missing signal");
    return id;
}

static void ports(const Network *net)
{
    char name[NAME_BYTES];
    unsigned i;
    require(net->ni == WORD && net->no == TOTAL, "square widths");
    for (i = 0; i < WORD; ++i) {
        (void)snprintf(name, sizeof(name), "a[%u]", i);
        require(!strcmp(net->s[net->pi[i]].name, name), "square input order");
    }
    for (i = 0; i < TOTAL; ++i) {
        (void)snprintf(name, sizeof(name), "asquared[%u]", i);
        require(!strcmp(net->s[net->po[i]].name, name), "square output order");
    }
}

static void expect_gate(const Signal *s, unsigned n, const unsigned *pins, uint64_t table)
{
    unsigned i;
    require(s->kind == LOGIC && s->count == n, "gate arity");
    require(s->table == table, "gate truth table");
    for (i = 0; i < n; ++i)
        require(s->pin[i] == pins[i], "ordered gate input");
}

static unsigned visit(Block *b, const Network *src, unsigned id, unsigned depth)
{
    const Signal *s = &src->s[id];
    Cell c = {0};
    unsigned j;
    if (b->index[id]) return b->index[id] - 1u;
    require(depth < CELLS, "leaf traversal depth");
    require(s->kind == LOGIC && s->count >= 2 && s->count <= 6, "unbound leaf input");
    c.arity = s->count;
    c.table = s->table;
    for (j = 0; j < c.arity; ++j)
        c.pins[j] = visit(b, src, s->pin[j], depth + 1u);
    require(b->count < CELLS, "oversized leaf");
    b->rows += 1u << c.arity;
    b->cell[b->count++] = c;
    b->index[id] = HALF + b->count;
    return b->index[id] - 1u;
}

static Block *extract(Network *src)
{
    static const unsigned upper[] = {
        452,469,507,528,549,570,590,611,634,657,683,712,738,768,796,827,
        854,883,909,939,966,997,1027,1064,1096,1129,1163,1199,1234,1267,1300
    };
    Block *b = calloc(1, sizeof(*b));
    unsigned i;
    require(b != NULL && src->scheduled == 1900 && src->used == 1900, "PR 103 network");
    require(src->size == 1898 && src->depth == 97, "PR 103 metrics");
    expect_gate(&src->s[src->po[0]], 1, src->pi, 2);
    expect_gate(&src->s[src->po[1]], 0, NULL, 0);
    for (i = 0; i < HALF; ++i) b->index[src->pi[i]] = i + 1u;
    b->port[0] = 0;
    b->port[1] = ZERO;
    for (i = 2; i <= HALF; ++i) b->port[i] = visit(b, src, src->po[i], 0);
    for (i = 0; i < sizeof(upper)/sizeof(upper[0]); ++i) {
        char name[NAME_BYTES];
        (void)snprintf(name, sizeof(name), "new_n%u", upper[i]);
        b->port[HALF + 1u + i] = visit(b, src, known(src, name), 0);
    }
    require(b->count == CELLS && b->rows == 26764, "leaf inventory");
    return b;
}

static void add_text(Line *line, const char *fmt, ...)
{
    size_t room = sizeof(line->text) - line->len;
    int n;
    va_list ap;
    va_start(ap, fmt);
    n = vsnprintf(line->text + line->len, room, fmt, ap);
    va_end(ap);
    require(n >= 0 && (size_t)n < room, "expected line length");
    line->len += (size_t)n;
}

static void read_line(FILE *f, char text[HEADER_BYTES])
{
    unsigned i = 0;
    int c;
    while ((c = fgetc(f)) != '\n') {
        require(c >= 32 && c <= 126 && c != '\\' && i + 1u < HEADER_BYTES,
                "leaf.h line or character");
        text[i++] = (char)c;
    }
    text[i] = '\0';
}

static void exact_line(FILE *f, const char *expected)
{
    char text[HEADER_BYTES];
    read_line(f, text);
    require(!strcmp(text, expected), "leaf.h declaration, table test or wiring");
}

static uint64_t expression(const char **at, unsigned n, unsigned depth)
{
    char c = **at;
    uint64_t a, b;
    require(c != '\0' && depth < 96, "leaf.h expression depth");
    ++*at;
    if (c >= 'a' && c <= 'f') {
        unsigned i = (unsigned)(c - 'a');
        require(i < n, "leaf.h variable");
        return mask[i];
    }
    if (c == '~') return ~expression(at, n, depth + 1u);
    require(c == '(', "leaf.h operand");
    a = expression(at, n, depth + 1u);
    require(**at == ' ', "leaf.h operator spacing");
    ++*at;
    c = **at;
    require(c == '&' || c == '|' || c == '^', "leaf.h operator");
    ++*at;
    require(**at == ' ', "leaf.h operand spacing");
    ++*at;
    b = expression(at, n, depth + 1u);
    require(**at == ')', "leaf.h closing parenthesis");
    ++*at;
    return c == '&' ? (a & b) : c == '|' ? (a | b) : (a ^ b);
}

static uint64_t repeated(const Cell *g)
{
    unsigned width = 1u << g->arity;
    uint64_t value = g->table;
    for (; width < 64u; width *= 2u) value |= value << width;
    return value;
}

static void check_function(FILE *f, unsigned i, const Cell *g)
{
    Line line = {{0},0};
    char text[HEADER_BYTES];
    const char *at;
    unsigned j;
    add_text(&line, "static inline uint64_t cell%u(", i);
    for (j = 0; j < g->arity; ++j)
        add_text(&line, "%suint64_t %c", j ? ", " : "", 'a' + (int)j);
    add_text(&line, ")");
    exact_line(f, line.text);
    exact_line(f, "{");
    read_line(f, text);
    require(!strncmp(text, "    return ", 11), "leaf.h function body");
    at = text + 11;
    require(expression(&at, g->arity, 0) == repeated(g), "leaf.h Boolean expression");
    require(!strcmp(at, ";"), "leaf.h extra expression");
    exact_line(f, "}");
}

static void check_test(FILE *f, unsigned i, const Cell *g)
{
    Line line = {{0},0};
    unsigned j;
    add_text(&line, "    if (cell%u(", i);
    for (j = 0; j < g->arity; ++j)
        add_text(&line, "%smasks[%u]", j ? ", " : "", j);
    add_text(&line, ")!=UINT64_C(0x%016" PRIx64 ")) return 0;", repeated(g));
    exact_line(f, line.text);
}

static void add_pin(Line *line, unsigned v)
{
    if (v == ZERO) add_text(line, "UINT64_C(0)");
    else if (v < HALF) add_text(line, "x[%u]", v);
    else add_text(line, "w%u", v - HALF);
}

static void check_compute(FILE *f, const Block *b)
{
    unsigned i, j;
    exact_line(f, "static void leaf_compute(const uint64_t x[32], uint64_t y[64])");
    exact_line(f, "{");
    for (i = 0; i < CELLS; ++i) {
        const Cell *g = &b->cell[i];
        Line line = {{0},0};
        add_text(&line, "    const uint64_t w%u=cell%u(", i, i);
        for (j = 0; j < g->arity; ++j) {
            if (j) add_text(&line, ", ");
            add_pin(&line, g->pins[j]);
        }
        add_text(&line, ");");
        exact_line(f, line.text);
    }
    for (i = 0; i < WORD; ++i) {
        Line line = {{0},0};
        add_text(&line, "    y[%u]=", i);
        add_pin(&line, b->port[i]);
        add_text(&line, ";");
        exact_line(f, line.text);
    }
    exact_line(f, "}");
}

static void check_header(const char *file, const Block *b)
{
    unsigned i;
    FILE *f = fopen(file, "rb");
    require(f != NULL, "leaf.h open");
    exact_line(f, "/* SPDX-" "License-Identifier: MIT");
    exact_line(f, " * Natsuki Yamaguchi, Copull, https://copull.ai, https://github.com/copull-ai/proofs");
    exact_line(f, " * Signal functions from lmtlssss/benchmarks PR 103, generated for verification.");
    exact_line(f, " */");
    for (i = 0; i < CELLS; ++i) check_function(f, i, &b->cell[i]);
    exact_line(f, "static int leaf_truth(const uint64_t masks[6])");
    exact_line(f, "{");
    for (i = 0; i < CELLS; ++i) check_test(f, i, &b->cell[i]);
    exact_line(f, "    return 1;");
    exact_line(f, "}");
    check_compute(f, b);
    require(fgetc(f) == EOF && !ferror(f), "leaf.h trailing content");
    require(!fclose(f), "leaf.h close");
}

static unsigned take(Assembly *s, unsigned n, const unsigned *pins, uint64_t table)
{
    char name[NAME_BYTES];
    unsigned id;
    (void)snprintf(name, sizeof(name), "u%u", s->next++);
    id = known(s->net, name);
    expect_gate(&s->net->s[id], n, pins, table);
    return id;
}

static void check_block(Assembly *s, const Block *b, const unsigned *word, unsigned *out)
{
    unsigned wires[ZERO + 1], i, j;
    for (i = 0; i < HALF; ++i) wires[i] = word[i];
    wires[ZERO] = s->zero;
    for (i = 0; i < CELLS; ++i) {
        const Cell *g = &b->cell[i];
        unsigned pins[6];
        for (j = 0; j < g->arity; ++j) {
            require(g->pins[j] < HALF + i, "leaf postorder");
            pins[j] = wires[g->pins[j]];
        }
        wires[HALF + i] = take(s, g->arity, pins, g->table);
    }
    for (i = 0; i < WORD; ++i) out[i] = wires[b->port[i]];
    ++s->copies;
}

static unsigned arithmetic(Assembly *s, unsigned n, const unsigned *pins,
                           int sign, unsigned *carry)
{
    uint64_t data = 0, next = 0;
    unsigned i, bit;
    require(n == 2 || n == 3, "arithmetic width");
    for (i = 0; i < (1u << n); ++i) {
        int x = (int)(i & 1u), y = (int)((i >> 1) & 1u), c = (int)(i >> 2);
        int z = x + sign * (y + c);
        int d = (z + 4) % 2, q = z < 0 || z >= 2;
        require(z == d + 2 * sign * q, "column conservation");
        data |= (uint64_t)d << i;
        next |= (uint64_t)q << i;
        ++s->rows;
    }
    bit = take(s, n, pins, data);
    *carry = take(s, n, pins, next);
    ++s->pairs;
    return bit;
}

static unsigned difference(Assembly *s, unsigned n, const unsigned *a,
                           const unsigned *b, unsigned *out)
{
    unsigned i, borrow = 0;
    for (i = 0; i < n; ++i) {
        unsigned pins[] = {a[i], b[i], borrow};
        out[i] = arithmetic(s, i ? 3u : 2u, pins, -1, &borrow);
    }
    return borrow;
}

static void distance_square(Assembly *s, const Block *b, unsigned *d)
{
    const unsigned *low = s->net->pi, *high = low + HALF;
    unsigned f[HALF], g[HALF], magnitude[HALF], i;
    unsigned less = difference(s, HALF, low, high, f);
    unsigned unused = difference(s, HALF, high, low, g);
    uint64_t mux = 0;
    require(!s->net->s[unused].live, "reverse borrow use");
    for (i = 0; i < 8; ++i) {
        unsigned selected = (i & 1u) ? (i >> 1) : (i >> 2);
        mux |= (uint64_t)(selected & 1u) << i;
    }
    for (i = 0; i < HALF; ++i) {
        unsigned pins[] = {less, g[i], f[i]};
        magnitude[i] = take(s, 3, pins, mux);
        ++s->muxes;
    }
    check_block(s, b, magnitude, d);
    d[WORD] = s->zero;
}

static void middle(Assembly *s, const unsigned *p, const unsigned *q,
                   const unsigned *d, unsigned *twice)
{
    unsigned sum[WORD + 1], i, carry = 0, borrow;
    require(p[1] == s->zero && q[1] == s->zero, "second square bit");
    for (i = 0; i <= WORD; ++i) {
        unsigned pins[3], n = 0;
        if (i == 1 || i == WORD) pins[n++] = s->zero;
        else {
            pins[n++] = p[i];
            pins[n++] = q[i];
        }
        if (i) pins[n++] = carry;
        sum[i] = arithmetic(s, n, pins, 1, &carry);
    }
    require(!s->net->s[carry].live, "sum carry use");
    borrow = difference(s, WORD + 1, sum, d, twice);
    require(!s->net->s[borrow].live, "middle borrow use");
}

static void outputs(Assembly *s, const unsigned *p, const unsigned *q,
                    const unsigned *twice)
{
    unsigned j, carry = 0;
    for (j = 0; j < TOTAL; ++j) {
        unsigned pins[4], n = 0, bit;
        if (j < WORD) pins[n++] = p[j];
        if (j >= HALF && j <= HALF + WORD) pins[n++] = twice[j - HALF];
        if (j >= WORD) pins[n++] = q[j - WORD];
        if (j > HALF) pins[n++] = carry;
        bit = n == 1 ? pins[0] : arithmetic(s, n, pins, 1, &carry);
        expect_gate(&s->net->s[s->net->po[j]], 1, &bit, 2);
        ++s->next;
    }
    require(!s->net->s[carry].live, "top carry use");
}

static void verify(Network *net, const Block *b)
{
    Assembly s = {0};
    unsigned p[WORD], q[WORD], d[WORD + 1], twice[WORD + 1];
    s.net = net;
    s.zero = take(&s, 0, NULL, 0);
    check_block(&s, b, net->pi, p);
    check_block(&s, b, net->pi + HALF, q);
    distance_square(&s, b, d);
    middle(&s, p, q, d, twice);
    outputs(&s, p, q, twice);
    require(s.copies == 3 && s.pairs == 290 && s.rows == 2168 && s.muxes == HALF,
            "arithmetic inventory");
    require(s.next == REF_NODES && net->scheduled == s.next && net->used + 4 == s.next,
            "reference inventory");
    printf("PASS physical_leaf=%u table_rows=%u leaf_header=verified copies=%u "
           "pairs=%u arithmetic_rows=%u muxes=%u nodes=%u dead=%u outputs=%u\n",
           b->count, b->rows, s.copies, s.pairs, s.rows, s.muxes, s.next,
           s.next - net->used, net->no);
}

int main(int argc, char **argv)
{
    Network *src, *ref;
    Block *b;
    require(argc == 4, "usage: karat PR103.blif reference.blif leaf.h");
    src = blif(argv[1]);
    ref = blif(argv[2]);
    ports(src);
    ports(ref);
    b = extract(src);
    check_header(argv[3], b);
    verify(ref, b);
    free(b);
    free(ref);
    free(src);
    return 0;
}
