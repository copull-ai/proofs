/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi
 * https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Directed dependency spines over bounded TSV / little-endian CSR projections.
 * This program checks finite graph and table claims. It does not check proofs.
 * See FORMAT.md for the formats, coverage of the checks and trust assumptions.
 */
#include <inttypes.h>
#include <limits.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if CHAR_BIT != 8
#error Eight-bit bytes required
#endif
#if SIZE_MAX < 4294967295U
#error At least 32-bit size_t required
#endif

enum {
    INVALID = 2, UNREACHABLE = 3, OVER_BUDGET = 4, UNKNOWN = 5, IO_ERROR = 6,
    MAX_VERTICES = 200000, MAX_EDGES = 2000000, MAX_UNITS = 513,
    MAX_LINE = 16384, MAX_FIELD = 4096, MAX_COLUMNS = 16
};
#define MAX_BYTES ((size_t)512 * 1024u * 1024u)
#define DEFAULT_STEPS UINT64_C(10000000)
#define NONE SIZE_MAX

/* One owner for allocations and open files, including on rejected input. */
typedef union Block Block;
union Block {
    Block *prev;
    long double alignment;
    uint64_t word;
    void *pointer;
};

typedef struct {
    jmp_buf handler;
    Block *blocks;
    size_t bytes;
    FILE *input, *output, *report, *errors;
    const char *path;
    size_t line;
    int status;
    char row[MAX_LINE + 1];
    char *col[MAX_COLUMNS];
} Context;

static int same(const char *a, const char *b)
{
    return strcmp(a, b) == 0;
}

static void stop(Context *c, int code, const char *reason)
{
    static const char *const labels[] = {
        "", "", "REJECT", "UNREACHABLE", "OVER_BUDGET", "UNKNOWN", "IO_ERROR"
    };
    c->status = code;
    if (c->errors != NULL) {
        fprintf(c->errors, "%s", labels[code]);
        if (c->path != NULL) fprintf(c->errors, " %s[%zu]", c->path, c->line);
        fprintf(c->errors, " %s\n", reason);
    }
    longjmp(c->handler, 1);
}

static void require(Context *c, int condition, const char *reason)
{
    if (!condition) stop(c, INVALID, reason);
}

static void *allocate(Context *c, size_t count, size_t width)
{
    size_t bytes;
    Block *block;
    if (count == 0) count = 1;
    if (width == 0 || count > (SIZE_MAX - sizeof(Block)) / width)
        stop(c, UNKNOWN, "allocation size out of range");
    bytes = sizeof(Block) + count * width;
    if (bytes > MAX_BYTES - c->bytes)
        stop(c, UNKNOWN, "workspace limit exceeded");
    block = (Block *)calloc(1, bytes);
    if (block == NULL) stop(c, UNKNOWN, "allocation failed");
    block->prev = c->blocks;
    c->blocks = block;
    c->bytes += bytes;
    return block + 1;
}

#define ARRAY(c,n,type) ((type *)allocate((c), (n), sizeof(type)))

static void release(Context *c)
{
    if (c->input != NULL) (void)fclose(c->input);
    if (c->output != NULL) (void)fclose(c->output);
    while (c->blocks != NULL) {
        Block *b = c->blocks;
        c->blocks = b->prev;
        free(b);
    }
}

static uint64_t add(Context *c, uint64_t a, uint64_t b)
{
    require(c, b <= UINT64_MAX - a, "unsigned addition overflow");
    return a + b;
}

static uint64_t multiply(Context *c, uint64_t a, uint64_t b)
{
    require(c, a == 0 || b <= UINT64_MAX / a, "unsigned product overflow");
    return a * b;
}

static uint64_t number(Context *c, const char *text, uint64_t limit)
{
    uint64_t result = 0;
    require(c, *text != '\0', "empty number");
    while (*text != '\0') {
        unsigned digit = (unsigned char)*text++ - (unsigned)'0';
        require(c, digit <= 9 && digit <= limit && result <= (limit - digit) / 10,
                "bad unsigned number or range");
        result = result * 10 + digit;
    }
    return result;
}

static size_t index_of(Context *c, const char *text, size_t maximum)
{
    size_t id = (size_t)number(c, text, maximum);
    require(c, id != 0, "zero index");
    return id;
}

static void open_input(Context *c, const char *path)
{
    require(c, path != NULL && *path != '\0', "missing input path");
    c->path = path;
    c->line = 0;
    c->input = fopen(path, "rb");
    if (c->input == NULL) stop(c, IO_ERROR, "cannot open input");
}

static FILE *new_file(Context *c, const char *path)
{
    FILE *probe;
    require(c, path != NULL && *path != '\0', "missing output path");
    c->path = path;
    c->line = 0;
    probe = fopen(path, "rb");
    if (probe != NULL) {
        (void)fclose(probe);
        stop(c, IO_ERROR, "output already exists, use a fresh path");
    }
    c->output = fopen(path, "wb");
    if (c->output == NULL) stop(c, IO_ERROR, "cannot open output");
    return c->output;
}

static void close_output(Context *c)
{
    FILE *out = c->output;
    int failed = ferror(out);
    c->output = NULL;
    if (fclose(out) != 0 || failed) stop(c, IO_ERROR, "cannot finish output");
    c->path = NULL;
}

static void close_input(Context *c)
{
    FILE *in = c->input;
    int failed = ferror(in);
    c->input = NULL;
    if (fclose(in) != 0 || failed) stop(c, IO_ERROR, "input read error");
    c->path = NULL;
}

static void end_input(Context *c)
{
    require(c, fgetc(c->input) == EOF, "trailing data");
    close_input(c);
}

/* No line truncation, delimiter guessing, sign parsing or NUL aliases. */
static int row(Context *c, size_t columns)
{
    size_t used = 0, fields = 1, start = 0;
    int ch;
    require(c, columns != 0 && columns <= MAX_COLUMNS, "column limit");
    ++c->line;
    c->col[0] = c->row;
    for (;;) {
        ch = fgetc(c->input);
        if (ch == EOF) {
            if (ferror(c->input)) stop(c, IO_ERROR, "input read error");
            if (used == 0) return 0;
            break;
        }
        if (ch == '\r') {
            require(c, fgetc(c->input) == '\n', "bare carriage return");
            break;
        }
        if (ch == '\n') break;
        require(c, used < MAX_LINE, "line too long");
        if (ch == '\t') {
            require(c, used > start && fields < columns, "empty or extra field");
            c->row[used++] = '\0';
            start = used;
            c->col[fields++] = c->row + used;
        } else {
            require(c, ch >= 32 && ch != 127, "control byte in field");
            require(c, used - start < MAX_FIELD, "field too long");
            c->row[used++] = (char)(unsigned char)ch;
        }
    }
    require(c, used > start && fields == columns, "missing or empty field");
    c->row[used] = '\0';
    return 1;
}

static void expect(Context *c, size_t columns, const char *tag)
{
    require(c, row(c, columns), "truncated table");
    require(c, same(c->col[0], tag), "wrong record tag");
}

static char *copy_text(Context *c, const char *input)
{
    size_t bytes = strlen(input) + 1;
    char *s = ARRAY(c, bytes, char);
    memcpy(s, input, bytes);
    return s;
}

static void step(Context *c, uint64_t *remaining)
{
    if (*remaining == 0) stop(c, UNKNOWN, "search limit reached");
    --*remaining;
}

/* SHA-256 of the entire canonical graph encoding, including unselected edges.
 * Integrity requires the caller to choose an independently trusted input. */
typedef struct {
    uint32_t h[8];
    uint64_t bytes;
    unsigned char buffer[64];
} Digest;

static uint32_t rotate_right(uint32_t x, unsigned amount)
{
    return (x >> amount) | (x << ((32u - amount) & 31u));
}

static void compress(Digest *d)
{
    static const uint32_t k[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,
        0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,
        0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,
        0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,
        0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,
        0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,
        0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,
        0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,
        0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t a = d->h[0], b = d->h[1], c = d->h[2], x = d->h[3];
    uint32_t e = d->h[4], f = d->h[5], g = d->h[6], y = d->h[7], w[64];
    unsigned i;
    for (i = 0; i < 16; ++i) {
        const unsigned char *p = d->buffer + 4u * i;
        w[i] = ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
               ((uint32_t)p[2] << 8) | p[3];
    }
    for (i = 16; i < 64; ++i) {
        uint32_t t = w[i - 15], u = w[i - 2];
        uint32_t s0 = rotate_right(t, 7) ^ rotate_right(t, 18) ^ (t >> 3);
        uint32_t s1 = rotate_right(u, 17) ^ rotate_right(u, 19) ^ (u >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    for (i = 0; i < 64; ++i) {
        uint32_t s1 = rotate_right(e, 6) ^ rotate_right(e, 11) ^ rotate_right(e, 25);
        uint32_t s0 = rotate_right(a, 2) ^ rotate_right(a, 13) ^ rotate_right(a, 22);
        uint32_t first = y + s1 + ((e & f) ^ (~e & g)) + k[i] + w[i];
        uint32_t second = s0 + ((a & b) ^ (a & c) ^ (b & c));
        y = g; g = f; f = e; e = x + first;
        x = c; c = b; b = a; a = first + second;
    }
    d->h[0] += a; d->h[1] += b; d->h[2] += c; d->h[3] += x;
    d->h[4] += e; d->h[5] += f; d->h[6] += g; d->h[7] += y;
}

static Digest initial_digest(void)
{
    Digest d = { {0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
                  0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u}, 0, {0} };
    return d;
}

static void absorb(Digest *d, const void *input, size_t count)
{
    const unsigned char *data = (const unsigned char *)input;
    while (count != 0) {
        size_t used = (size_t)(d->bytes & 63u), chunk = 64 - used;
        if (chunk > count) chunk = count;
        memcpy(d->buffer + used, data, chunk);
        d->bytes += chunk;
        data += chunk;
        count -= chunk;
        if (used + chunk == 64) compress(d);
    }
}

static void finish_digest(Digest *d, char result[65])
{
    static const unsigned char padding[64] = {128};
    static const char digits[] = "0123456789abcdef";
    uint64_t bits = d->bytes * 8;
    unsigned char length[8];
    unsigned i;
    absorb(d, padding, (size_t)(1 + ((55 - d->bytes) & 63u)));
    for (i = 0; i < 8; ++i) length[i] = (unsigned char)(bits >> (56u - 8u * i));
    absorb(d, length, 8);
    for (i = 0; i < 64; ++i)
        result[i] = digits[(d->h[i / 8] >> (28u - 4u * (i % 8))) & 15u];
    result[64] = '\0';
}

/* Vertex zero denotes no parent. Group numbers are dense, but need not be
 * topologically ordered in plain graphs. Edges point from user to dependency. */
enum { THM, DEF, IND, CTOR, REC, OPAQUE, AXIOM, QUOT, EXTERNAL, KINDS };
enum { VALUE = 1, TYPE = 2, BOTH = 3, STATEMENT = 4 };
static const char *const kinds[KINDS] = {
    "thm", "def", "ind", "ctor", "rec", "opaque", "axiom", "quot", "external"
};
static const char *const views[] = { "", "value", "type", "both", "statement" };

typedef struct {
    size_t group, next;
    unsigned kind;
    char *name;
} Vertex;

typedef struct {
    size_t unit;
    uint64_t line, offset, length;
    char *safety, *levels, *type, *body;
} Origin;

typedef struct {
    size_t to;
    unsigned role;
} Edge;

typedef struct {
    size_t from;
    Edge edge;
} Pair;

typedef struct {
    const char *name;
    size_t id;
} Entry;

typedef struct {
    size_t n, m, groups;
    Vertex *v;
    Origin *origin;
    size_t *off, *first;
    Edge *edges;
    Entry *names;
    char sha[65];
} Graph;

static unsigned word_id(Context *c, const char *text, const char *const *words,
                        unsigned first, unsigned end)
{
    unsigned i;
    for (i = first; i < end; ++i)
        if (same(text, words[i])) return i;
    stop(c, INVALID, "unknown kind or view");
    return 0;
}

static int entry_order(const void *p, const void *q)
{
    const Entry *a = (const Entry *)p, *b = (const Entry *)q;
    return strcmp(a->name, b->name);
}

static int pair_order(const void *p, const void *q)
{
    const Pair *a = (const Pair *)p, *b = (const Pair *)q;
    if (a->from != b->from) return a->from < b->from ? -1 : 1;
    return (a->edge.to > b->edge.to) - (a->edge.to < b->edge.to);
}

static size_t lookup(Context *c, const Graph *g, const char *name)
{
    const Entry key = {name, 0};
    const Entry *found = (const Entry *)bsearch(&key, g->names, g->n,
                                                sizeof(Entry), entry_order);
    if (found == NULL) stop(c, INVALID, "name absent from graph");
    return found->id;
}

static int follows(unsigned mode, unsigned kind, unsigned role)
{
    if (mode == STATEMENT) return kind != THM || (role & TYPE) != 0;
    return (mode & role) != 0;
}

static Graph *new_graph(Context *c, uint64_t n, uint64_t m, int manifest)
{
    Graph *g = ARRAY(c, 1, Graph);
    require(c, n != 0 && n <= MAX_VERTICES && m <= MAX_EDGES, "bad graph size");
    g->n = (size_t)n;
    g->m = (size_t)m;
    g->v = ARRAY(c, g->n + 1, Vertex);
    g->origin = manifest ? ARRAY(c, g->n + 1, Origin) : NULL;
    g->off = ARRAY(c, g->n + 2, size_t);
    g->first = ARRAY(c, g->n + 1, size_t);
    g->edges = ARRAY(c, g->m, Edge);
    g->names = ARRAY(c, g->n, Entry);
    return g;
}

static void read_origin(Context *c, Origin *o)
{
    o->unit = (size_t)number(c, c->col[5], MAX_UNITS - 1);
    o->line = number(c, c->col[6], UINT64_MAX);
    o->offset = number(c, c->col[7], UINT64_MAX);
    o->length = number(c, c->col[8], UINT64_MAX);
    o->safety = copy_text(c, c->col[9]);
    o->levels = copy_text(c, c->col[10]);
    o->type = copy_text(c, c->col[11]);
    o->body = copy_text(c, c->col[12]);
}

static Graph *read_table(Context *c, int manifest)
{
    size_t i;
    Graph *g;
    Pair *pairs;
    expect(c, 3, manifest ? "manifest-v1" : "graph-v1");
    g = new_graph(c, number(c, c->col[1], MAX_VERTICES),
                  number(c, c->col[2], MAX_EDGES), manifest);
    for (i = 1; i <= g->n; ++i) {
        Vertex *v = g->v + i;
        expect(c, manifest ? 13u : 5u, "v");
        require(c, index_of(c, c->col[1], g->n) == i, "out-of-order vertex");
        v->group = index_of(c, c->col[2], g->n);
        v->kind = word_id(c, c->col[3], kinds, 0, KINDS);
        v->name = copy_text(c, c->col[4]);
        if (manifest) read_origin(c, g->origin + i);
    }
    pairs = ARRAY(c, g->m, Pair);
    for (i = 0; i < g->m; ++i) {
        expect(c, 4, "e");
        pairs[i].from = index_of(c, c->col[1], g->n);
        pairs[i].edge.to = index_of(c, c->col[2], g->n);
        pairs[i].edge.role = word_id(c, c->col[3], views, 1, STATEMENT);
        ++g->off[pairs[i].from + 1];
    }
    end_input(c);
    qsort(pairs, g->m, sizeof(Pair), pair_order);
    for (i = 0; i < g->m; ++i) g->edges[i] = pairs[i].edge;
    for (i = 1; i <= g->n; ++i) g->off[i + 1] += g->off[i];
    return g;
}

/* The same byte generator feeds the binary writer and the input fingerprint. */
typedef struct {
    Digest digest;
    FILE *file;
    Context *ctx;
} Encoder;

static void put_bytes(Encoder *out, const void *p, size_t count)
{
    absorb(&out->digest, p, count);
    if (out->file != NULL && fwrite(p, 1, count, out->file) != count)
        stop(out->ctx, IO_ERROR, "write failed");
}

static void put_le(Encoder *out, uint64_t value, unsigned width)
{
    unsigned char bytes[8];
    unsigned i;
    for (i = 0; i < width; ++i) {
        bytes[i] = (unsigned char)value;
        value >>= 8;
    }
    put_bytes(out, bytes, width);
}

static void put_text(Encoder *out, const char *s)
{
    size_t n = strlen(s);
    put_le(out, n, 4);
    put_bytes(out, s, n);
}

static void encode(Context *c, Graph *g, FILE *file)
{
    Encoder out = {initial_digest(), file, c};
    size_t i;
    put_bytes(&out, g->origin == NULL ? "SPCSR001" : "SPMAN001", 8);
    put_le(&out, g->n, 8);
    put_le(&out, g->m, 8);
    for (i = 1; i <= g->n; ++i) {
        put_le(&out, g->v[i].group, 4);
        put_le(&out, g->v[i].kind, 1);
        put_text(&out, g->v[i].name);
        if (g->origin != NULL) {
            const Origin *o = g->origin + i;
            put_le(&out, o->unit, 4);
            put_le(&out, o->line, 8);
            put_le(&out, o->offset, 8);
            put_le(&out, o->length, 8);
            put_text(&out, o->safety);
            put_text(&out, o->levels);
            put_text(&out, o->type);
            put_text(&out, o->body);
        }
    }
    for (i = 1; i <= g->n + 1; ++i) put_le(&out, g->off[i], 8);
    for (i = 0; i < g->m; ++i) {
        put_le(&out, g->edges[i].to, 4);
        put_le(&out, g->edges[i].role, 1);
    }
    finish_digest(&out.digest, g->sha);
}

static void get_bytes(Context *c, void *target, size_t n)
{
    if (fread(target, 1, n, c->input) != n) {
        if (ferror(c->input)) stop(c, IO_ERROR, "input read error");
        stop(c, INVALID, "truncated CSR");
    }
}

static uint64_t get_le(Context *c, unsigned width)
{
    unsigned char b[8];
    uint64_t value = 0;
    get_bytes(c, b, width);
    while (width != 0) value = (value << 8) | b[--width];
    return value;
}

static char *get_text(Context *c)
{
    size_t n = (size_t)get_le(c, 4), i;
    char *s;
    require(c, n != 0 && n <= MAX_FIELD, "invalid field length");
    s = ARRAY(c, n + 1, char);
    get_bytes(c, s, n);
    for (i = 0; i < n; ++i)
        require(c, (unsigned char)s[i] >= 32 && s[i] != 127, "invalid field byte");
    return s;
}

static Graph *read_binary(Context *c, int manifest)
{
    char magic[8];
    uint64_t n, m;
    size_t i;
    Graph *g;
    get_bytes(c, magic, 8);
    require(c, memcmp(magic, manifest ? "SPMAN001" : "SPCSR001", 8) == 0,
            "wrong CSR version or graph kind");
    n = get_le(c, 8);
    m = get_le(c, 8);
    g = new_graph(c, n, m, manifest);
    for (i = 1; i <= g->n; ++i) {
        Vertex *v = g->v + i;
        v->group = (size_t)get_le(c, 4);
        v->kind = (unsigned)get_le(c, 1);
        v->name = get_text(c);
        if (manifest) {
            Origin *o = g->origin + i;
            o->unit = (size_t)get_le(c, 4);
            o->line = get_le(c, 8);
            o->offset = get_le(c, 8);
            o->length = get_le(c, 8);
            o->safety = get_text(c);
            o->levels = get_text(c);
            o->type = get_text(c);
            o->body = get_text(c);
        }
    }
    for (i = 1; i <= g->n + 1; ++i) {
        uint64_t pos = get_le(c, 8);
        require(c, pos <= m && pos >= g->off[i - 1], "invalid CSR offsets");
        g->off[i] = (size_t)pos;
    }
    require(c, g->off[1] == 0 && g->off[g->n + 1] == m, "wrong CSR endpoints");
    for (i = 0; i < g->m; ++i) {
        g->edges[i].to = (size_t)get_le(c, 4);
        g->edges[i].role = (unsigned)get_le(c, 1);
    }
    end_input(c);
    return g;
}

static void check_origin(Context *c, const Graph *g, size_t i)
{
    const Origin *a = g->origin + i;
    const Vertex *v = g->v + i;
    int body = v->kind == THM || v->kind == DEF || v->kind == OPAQUE;
    require(c, v->kind != EXTERNAL && a->unit < MAX_UNITS &&
            a->line > 0 && a->length > 0, "missing producer metadata");
    require(c, same(a->safety, "safe") || same(a->safety, "unsafe") ||
            same(a->safety, "partial"), "invalid safety");
    require(c, !same(a->type, "-") && same(a->body, "-") != body,
            "missing type or inconsistent body");
    (void)add(c, a->offset, a->length);
    if (i == 1) {
        require(c, v->group == 1, "manifest must start at group one");
    } else {
        const Origin *b = g->origin + i - 1;
        size_t prev = g->v[i - 1].group;
        if (v->group == prev) {
            require(c, a->unit == b->unit && a->line == b->line &&
                    a->offset == b->offset && a->length == b->length,
                    "split mutual group");
        } else {
            require(c, v->group == prev + 1 && a->unit >= b->unit &&
                    a->line > b->line && a->offset >= b->offset + b->length,
                    "nonmonotone group or overlapping extent");
        }
    }
}

static void check_group(Context *c, const Graph *g, size_t group)
{
    size_t i, members = 0, definitions = 0, types = 0, family = 0;
    for (i = g->first[group]; i != 0; i = g->v[i].next) {
        unsigned kind = g->v[i].kind;
        ++members;
        if (kind == DEF) ++definitions;
        if (kind == IND) ++types;
        if (kind == IND || kind == CTOR || kind == REC) ++family;
    }
    require(c, members != 0, "group number gap");
    if (members > 1)
        require(c, definitions == members || (family == members && types != 0),
                "only definition or inductive families may share a group");
    if (g->origin != NULL && family != 0)
        require(c, types != 0, "constructor without its type");
}

static void check_graph(Context *c, Graph *g)
{
    size_t i, j, begin = 0, end = 0;
    size_t *incoming = ARRAY(c, g->n + 1, size_t);
    size_t *queue = ARRAY(c, g->n, size_t);
    for (i = 1; i <= g->n; ++i) {
        Vertex *v = g->v + i;
        require(c, v->group != 0 && v->group <= g->n && v->kind < KINDS,
                "invalid group or kind");
        if (g->origin != NULL) check_origin(c, g, i);
        if (v->group > g->groups) g->groups = v->group;
        v->next = g->first[v->group];
        g->first[v->group] = i;
        g->names[i - 1].name = v->name;
        g->names[i - 1].id = i;
    }
    qsort(g->names, g->n, sizeof(Entry), entry_order);
    for (i = 1; i < g->n; ++i)
        require(c, !same(g->names[i - 1].name, g->names[i].name), "duplicate name");
    for (i = 1; i <= g->groups; ++i) check_group(c, g, i);
    for (i = 1; i <= g->n; ++i) {
        size_t last = 0, src = g->v[i].group;
        for (j = g->off[i]; j < g->off[i + 1]; ++j) {
            Edge edge = g->edges[j];
            size_t dst;
            require(c, edge.to > last && edge.to <= g->n &&
                    edge.role >= VALUE && edge.role <= BOTH,
                    "duplicate, out-of-order or invalid edge");
            last = edge.to;
            dst = g->v[edge.to].group;
            if (src == dst) {
                require(c, g->v[g->first[src]].next != 0, "singleton self-cycle");
            } else {
                if (g->origin != NULL) require(c, dst < src, "later producer");
                ++incoming[dst];
            }
        }
    }
    /* Kahn's algorithm on the quotient. Count parallel references equally
     * on ingress and removal. Do not lose their individual edge roles. */
    for (i = 1; i <= g->groups; ++i)
        if (incoming[i] == 0) queue[end++] = i;
    while (begin < end) {
        size_t src = queue[begin++];
        for (i = g->first[src]; i != 0; i = g->v[i].next) {
            for (j = g->off[i]; j < g->off[i + 1]; ++j) {
                size_t dst = g->v[g->edges[j].to].group;
                if (src != dst && --incoming[dst] == 0) queue[end++] = dst;
            }
        }
    }
    require(c, end == g->groups, "cycle across groups");
}

static Graph *load_graph(Context *c, const char *path, int manifest)
{
    int lead;
    Graph *g;
    open_input(c, path);
    lead = fgetc(c->input);
    require(c, lead != EOF && ungetc(lead, c->input) != EOF, "empty graph");
    g = lead == 'S' ? read_binary(c, manifest) : read_table(c, manifest);
    check_graph(c, g);
    encode(c, g, NULL);
    return g;
}

/* Intervals include their last source row. g[] and k[] count only non-Core
 * groups and constants. home[] includes Core and locates exported groups. */
typedef struct {
    size_t n;
    uint64_t last[MAX_UNITS], home[MAX_UNITS], constants[MAX_UNITS];
    uint64_t g[MAX_UNITS], k[MAX_UNITS];
} Units;

static Units *load_units(Context *c, const char *path)
{
    size_t i;
    Units *u = ARRAY(c, 1, Units);
    open_input(c, path);
    expect(c, 2, "units-v1");
    u->n = index_of(c, c->col[1], MAX_UNITS) - 1;
    for (i = 0; i <= u->n; ++i) {
        char label[32];
        uint64_t prev = i == 0 ? 0 : u->last[i - 1], groups, constants;
        int length = snprintf(label, sizeof(label), "Sol%03zu", i);
        require(c, length > 0 && (size_t)length < sizeof(label), "unit label");
        expect(c, 4, i == 0 ? "Core" : label);
        u->last[i] = number(c, c->col[1], UINT64_MAX);
        groups = number(c, c->col[2], UINT64_MAX);
        constants = number(c, c->col[3], UINT64_MAX);
        require(c, groups > 0 && constants >= groups && u->last[i] > prev &&
                groups <= u->last[i] - prev, "invalid unit interval");
        u->home[i] = add(c, i == 0 ? 0 : u->home[i - 1], groups);
        u->constants[i] = add(c, i == 0 ? 0 : u->constants[i - 1], constants);
        if (i != 0) {
            u->g[i] = add(c, u->g[i - 1], groups);
            u->k[i] = add(c, u->k[i - 1], constants);
        }
    }
    end_input(c);
    return u;
}

static void check_home(Context *c, const Units *u, size_t unit,
                       uint64_t group, uint64_t line)
{
    require(c, unit <= u->n && group > 0 && group <= u->home[unit] &&
            line > 0 && line <= u->last[unit] &&
            (unit == 0 || (group > u->home[unit - 1] && line > u->last[unit - 1])),
            "producer outside unit interval");
}

typedef struct {
    uint64_t cost;
    size_t previous;
    int feasible;
} Cell;

typedef struct {
    uint64_t cost, max_groups, max_weight, max_rows;
    size_t count, ends[MAX_UNITS];
} Plan;

static uint64_t weight(Context *c, const Units *u, size_t left, size_t right)
{
    return multiply(c, u->g[right] - u->g[left], u->k[right] - u->k[left]);
}

/* The last interval is (i,j]. Every permitted decomposition occurs at its
 * unique last split. Separate feasibility from cost, even at UINT64_MAX. */
static Cell *optimize(Context *c, const Units *u, size_t cut)
{
    size_t stride = u->n + 1, k, j, i;
    Cell *dp;
    require(c, cut > 0 && cut < u->n, "cut must separate nonempty blocks");
    dp = ARRAY(c, stride * stride, Cell);
    dp[0].feasible = 1;
    for (k = 1; k <= u->n; ++k) {
        for (j = k; j <= u->n; ++j) {
            Cell *best = dp + k * stride + j;
            for (i = k - 1; i < j; ++i) {
                const Cell *prev = dp + (k - 1) * stride + i;
                uint64_t candidate;
                if (!prev->feasible || (i < cut && cut < j)) continue;
                candidate = add(c, prev->cost, weight(c, u, i, j));
                if (!best->feasible || candidate < best->cost) {
                    best->cost = candidate;
                    best->previous = i;
                    best->feasible = 1;
                }
            }
        }
    }
    return dp;
}

static Plan recover(Context *c, const Units *u, const Cell *dp, size_t k, size_t cut)
{
    size_t j = u->n, stride = j + 1;
    uint64_t goal = dp[k * stride + j].cost;
    Plan p = {0, 0, 0, 0, 0, {0}};
    int has_cut = 0;
    p.count = k;
    while (k != 0) {
        const Cell *s = dp + k * stride + j;
        size_t i = s->previous;
        uint64_t w, rows, groups;
        require(c, s->feasible && i < j, "broken predecessor chain");
        p.ends[--k] = j;
        if (j == cut) has_cut = 1;
        w = weight(c, u, i, j);
        groups = u->g[j] - u->g[i];
        rows = u->last[j] - u->last[i];
        if (w > p.max_weight) p.max_weight = w;
        if (groups > p.max_groups) p.max_groups = groups;
        if (rows > p.max_rows) p.max_rows = rows;
        p.cost = add(c, p.cost, w);
        j = i;
    }
    require(c, j == 0 && has_cut && goal == p.cost, "plan reconstruction error");
    return p;
}

static void print_plans(Context *c, const Units *u, size_t cut)
{
    const Cell *dp = optimize(c, u, cut);
    size_t k, i;
    fprintf(c->report, "production\tchecks\tcost\tmax_groups\tmax_weight\tmax_rows\tends\n");
    for (k = 2; k <= u->n; ++k) {
        Plan p = recover(c, u, dp, k, cut);
        fprintf(c->report, "%zu\t%zu\t%" PRIu64 "\t%" PRIu64 "\t%" PRIu64
                "\t%" PRIu64 "\t", k + 1, 2 * k + 9, p.cost, p.max_groups,
                p.max_weight, p.max_rows);
        for (i = 0; i < k; ++i)
            fprintf(c->report, "%s%zu", i == 0 ? "" : ",", p.ends[i]);
        fputc('\n', c->report);
    }
}

static uint64_t ceil_div(uint64_t a, uint64_t b)
{
    return a / b + (a % b != 0 ? 1u : 0u);
}

static uint64_t excess(uint64_t a, uint64_t b)
{
    return a > b ? a - b : 0;
}

static void capacity(Context *c, const Units *u, size_t cut, const char *path)
{
    enum { SOURCE, LEFT, SUFFIX, IMPORTS, RIGHT, ZONES };
    static const char *const labels[] = {"source", "A", "suffix", "import", "B"};
    const uint64_t app = UINT64_C(1) << 30, lam = UINT64_C(1) << 26;
    uint64_t a[ZONES][3], lb[3], lower;
    size_t i, j;
    require(c, cut > 0 && cut < u->n, "invalid physical cut");
    open_input(c, path);
    expect(c, 1, "capacity-v1");
    for (i = 0; i < ZONES; ++i) {
        expect(c, 4, labels[i]);
        for (j = 0; j < 3; ++j) a[i][j] = number(c, c->col[1 + j], UINT64_MAX);
        require(c, a[i][0] > 0 && add(c, a[i][1], a[i][2]) <= a[i][0],
                "constructor count exceeds rows");
    }
    end_input(c);
    require(c, a[SOURCE][0] == u->last[u->n] && a[LEFT][0] == u->last[cut],
            "capacity input disagrees with unit cut");
    for (j = 0; j < 3; ++j) {
        require(c, a[SOURCE][j] == add(c, a[LEFT][j], a[SUFFIX][j]) &&
                a[RIGHT][j] == add(c, a[SUFFIX][j], a[IMPORTS][j]),
                "source or import accounting mismatch");
    }
    lb[0] = ceil_div(a[SOURCE][0], app - 1);
    lb[1] = ceil_div(a[SOURCE][1], app);
    lb[2] = ceil_div(a[SOURCE][2], lam);
    lower = lb[0];
    for (j = 1; j < 3; ++j) if (lb[j] > lower) lower = lb[j];
    for (i = LEFT; i <= RIGHT; i += RIGHT - LEFT)
        require(c, a[i][0] < app && a[i][1] <= app && a[i][2] <= lam,
                "physical partition exceeds capacity");
    fprintf(c->report, "rows_lower=%" PRIu64 " app_lower=%" PRIu64
            " lam_lower=%" PRIu64 " lower=%" PRIu64 " feasible=2\n",
            lb[0], lb[1], lb[2], lower);
    fprintf(c->report, "app_excess=%" PRIu64 " lam_excess=%" PRIu64 "\n",
            excess(a[SOURCE][1], app), excess(a[SOURCE][2], lam));
    for (i = LEFT; i <= RIGHT; i += RIGHT - LEFT)
        fprintf(c->report, "%s rows=%" PRIu64 " app_free=%" PRIu64
                " lam_free=%" PRIu64 "\n", labels[i], a[i][0],
                app - a[i][1], lam - a[i][2]);
}

/* Exact directed tree search. The order of input terminal lines is irrelevant. */
typedef struct {
    unsigned char *marked;
    size_t count;
} Selection;

typedef struct {
    size_t root;
    unsigned mode;
    int minimum;
    Selection terminals;
} Request;

typedef struct {
    size_t *dist, *queue, reached;
} Walk;

typedef struct {
    size_t *off, *pred, *all;
} Incoming;

typedef struct {
    size_t count, *parent, *depth, reachable, omitted;
    int forced;
} Tree;

static void select_id(Context *c, Selection *s, size_t i)
{
    require(c, s->marked[i] == 0, "duplicate selection");
    s->marked[i] = 1;
    ++s->count;
}

static Selection selection_ordered(Context *c, const Graph *g, const char *path,
                                   size_t *order)
{
    Selection result = {ARRAY(c, g->n + 1, unsigned char), 0};
    open_input(c, path);
    while (row(c, 1)) {
        size_t id = lookup(c, g, c->col[0]);
        select_id(c, &result, id);
        if (order != NULL) order[result.count - 1] = id;
    }
    close_input(c);
    require(c, result.count > 0, "empty selection");
    return result;
}

static Selection selection(Context *c, const Graph *g, const char *path)
{
    return selection_ordered(c, g, path, NULL);
}

static Walk workspace(Context *c, const Graph *g)
{
    Walk walk = {ARRAY(c, g->n + 1, size_t), ARRAY(c, g->n, size_t), 0};
    return walk;
}

static void bfs(const Graph *g, Walk *walk, size_t root, unsigned mode)
{
    size_t i, start = 0;
    for (i = 1; i <= g->n; ++i) walk->dist[i] = NONE;
    walk->dist[root] = 0;
    walk->queue[0] = root;
    walk->reached = 1;
    while (start < walk->reached) {
        size_t v = walk->queue[start++], j;
        for (j = g->off[v]; j < g->off[v + 1]; ++j) {
            Edge e = g->edges[j];
            if (walk->dist[e.to] == NONE && follows(mode, g->v[v].kind, e.role)) {
                walk->dist[e.to] = walk->dist[v] + 1;
                walk->queue[walk->reached++] = e.to;
            }
        }
    }
}

static void rank_roots(Context *c, const Graph *g, unsigned mode, const char *path,
                       const char *membership)
{
    Walk walk = workspace(c, g);
    size_t *order = ARRAY(c, g->n, size_t);
    Selection roots = selection_ordered(c, g, path, order);
    uint64_t *masks = membership ? ARRAY(c, g->n + 1, uint64_t) : NULL;
    size_t i;
    if (roots.count > UINT64_C(100000000) / (g->n + g->m))
        stop(c, UNKNOWN, "root traversal limit");
    require(c, membership == NULL || roots.count <= 64, "at most 64 membership roots");
    fprintf(c->report, "root\treached\tmax_depth\ttheorems\texternal\tlocal_depth\n");
    for (i = 0; i < roots.count; ++i) {
        size_t root = order[i], j, thm = 0, ext = 0, local = 0;
        bfs(g, &walk, root, mode);
        for (j = 0; j < walk.reached; ++j) {
            size_t id = walk.queue[j];
            unsigned kind = g->v[id].kind;
            if (kind == THM) ++thm;
            if (kind == EXTERNAL) ++ext;
            else local = walk.dist[id];
            if (masks != NULL) masks[id] |= UINT64_C(1) << i;
        }
        fprintf(c->report, "%s\t%zu\t%zu\t%zu\t%zu\t%zu\n", g->v[root].name,
                walk.reached, walk.dist[walk.queue[walk.reached - 1]], thm, ext, local);
    }
    if (masks != NULL) {
        FILE *out = new_file(c, membership);
        for (i = 1; i <= g->n; ++i)
            fprintf(out, "%s\t%016" PRIx64 "\n", g->v[i].name, masks[i]);
        close_output(c);
    }
}

static int parent_ok(const Request *r, const Walk *w, size_t u, size_t v)
{
    return w->dist[u] != NONE && (r->minimum || w->dist[u] + 1 == w->dist[v]);
}

static Incoming predecessors(Context *c, const Graph *g, const Request *r,
                             const Walk *walk)
{
    size_t u, j;
    size_t *at = ARRAY(c, g->n + 1, size_t);
    Incoming in = {ARRAY(c, g->n + 2, size_t), ARRAY(c, g->m, size_t),
                   ARRAY(c, g->n + 1, size_t)};
    for (u = 1; u <= g->n; ++u) {
        if (r->terminals.marked[u] != 0 && walk->dist[u] == NONE)
            stop(c, UNREACHABLE, "required endpoint has no directed path");
        for (j = g->off[u]; j < g->off[u + 1]; ++j) {
            Edge e = g->edges[j];
            if (!follows(r->mode, g->v[u].kind, e.role)) continue;
            ++in.all[e.to];
            if (parent_ok(r, walk, u, e.to)) ++in.off[e.to + 1];
        }
    }
    for (u = 1; u <= g->n; ++u) {
        in.off[u + 1] += in.off[u];
        at[u] = in.off[u];
    }
    for (u = 1; u <= g->n; ++u) {
        for (j = g->off[u]; j < g->off[u + 1]; ++j) {
            Edge e = g->edges[j];
            if (follows(r->mode, g->v[u].kind, e.role) && parent_ok(r, walk, u, e.to))
                in.pred[at[e.to]++] = u;
        }
    }
    return in;
}

/* A cycle is possible only inside a single permitted mutual group. */
static int closes_cycle(Context *c, const Graph *g, const size_t *parent,
                        size_t u, size_t v, uint64_t *remaining)
{
    while (u != 0 && g->v[u].group == g->v[v].group) {
        step(c, remaining);
        if (u == v) return 1;
        u = parent[u];
    }
    return 0;
}

static Tree blank_tree(Context *c, const Graph *g)
{
    Tree t = {0, ARRAY(c, g->n + 1, size_t), ARRAY(c, g->n + 1, size_t), 0, 0, 0};
    return t;
}

/* List[0] is the root. List[1..pos) have parents, the rest are obligations.
 * A fresh parent becomes one new obligation. Backtracking removes precisely
 * that addition. An optimum has no nonterminal leaf other than a lone root,
 * so it occurs in this enumeration. The current count never decreases while
 * descending a branch. No candidate is returned on exhaustion of the limit. */
static Tree search(Context *c, const Graph *g, const Request *r, const Incoming *in,
                   uint64_t limit)
{
    Tree best = blank_tree(c, g);
    size_t *list = ARRAY(c, g->n, size_t);
    size_t *cursor = ARRAY(c, g->n, size_t);
    size_t *parent = ARRAY(c, g->n + 1, size_t);
    unsigned char *active = ARRAY(c, g->n + 1, unsigned char);
    unsigned char *added = ARRAY(c, g->n, unsigned char);
    size_t i, count = 1, pos = 1;
    list[0] = r->root;
    active[r->root] = 1;
    best.count = g->n + 1;
    for (i = 1; i <= g->n; ++i) {
        if (r->terminals.marked[i] && i != r->root) {
            active[i] = 1;
            list[count++] = i;
        }
    }
    if (pos < count) cursor[pos] = in->off[list[pos]];
    for (;;) {
        if (pos == count) {
            if (count < best.count) {
                best.count = count;
                memcpy(best.parent, parent, (g->n + 1) * sizeof(size_t));
            }
        } else if (count < best.count && cursor[pos] < in->off[list[pos] + 1]) {
            size_t v = list[pos], u = in->pred[cursor[pos]++];
            step(c, &limit);
            if (r->minimum && closes_cycle(c, g, parent, u, v, &limit)) continue;
            parent[v] = u;
            added[pos] = (unsigned char)!active[u];
            if (added[pos]) {
                list[count++] = u;
                active[u] = 1;
            }
            ++pos;
            if (pos < count) cursor[pos] = in->off[list[pos]];
            continue;
        }
        if (pos == 1) break;
        --pos;
        if (added[pos]) active[list[--count]] = 0;
        parent[list[pos]] = 0;
    }
    require(c, best.count <= g->n, "no tree after positive reachability");
    return best;
}

static int included(const Request *r, const Tree *tree, size_t i)
{
    return i == r->root || tree->parent[i] != 0;
}

static void derive_depths(Context *c, const Graph *g, const Request *r, Tree *tree)
{
    size_t i, *stack = ARRAY(c, g->n, size_t);
    for (i = 1; i <= g->n; ++i) {
        size_t j = i, top = 0;
        if (!included(r, tree, i)) continue;
        while (j != r->root && tree->depth[j] == 0) {
            require(c, j != 0 && top < g->n, "broken parent chain");
            stack[top++] = j;
            j = tree->parent[j];
        }
        while (top > 0) {
            size_t child = stack[--top];
            tree->depth[child] = 1 + tree->depth[tree->parent[child]];
        }
    }
}

/* Independent feasibility check of the selected arcs. Depth strictly falls
 * along the declared parent function, which proves rootedness. */
static void validate_tree(Context *c, const Graph *g, const Request *r,
                          const Walk *walk, const Incoming *in, Tree *tree)
{
    size_t v, count = 0, valid = 0;
    unsigned char *has_child = ARRAY(c, g->n + 1, unsigned char);
    tree->reachable = walk->reached;
    tree->forced = 1;
    tree->omitted = 0;
    require(c, tree->parent[r->root] == 0 && tree->depth[r->root] == 0,
            "root must have zero parent and depth");
    for (v = 1; v <= g->n; ++v) {
        size_t p = tree->parent[v], j;
        if (!included(r, tree, v)) {
            require(c, !r->terminals.marked[v], "missing required terminal");
            continue;
        }
        ++count;
        if (v != r->root) {
            require(c, p <= g->n && included(r, tree, p) &&
                    tree->depth[v] == tree->depth[p] + 1, "invalid parent or depth");
            if (in->all[v] != 1) tree->forced = 0;
        }
        require(c, r->minimum || tree->depth[v] == walk->dist[v],
                "nonshortest path in shortest mode");
        for (j = g->off[v]; j < g->off[v + 1]; ++j) {
            Edge e = g->edges[j];
            if (!follows(r->mode, g->v[v].kind, e.role)) continue;
            if (tree->parent[e.to] == v) {
                ++valid;
                has_child[v] = 1;
            } else {
                ++tree->omitted;
            }
        }
    }
    require(c, tree->count == count && valid == count - 1, "missing directed tree edge");
    for (v = 1; v <= g->n; ++v)
        require(c, v == r->root || !included(r, tree, v) ||
                r->terminals.marked[v] || has_child[v], "unnecessary leaf");
}

static Tree solve(Context *c, const Graph *g, const Request *r, uint64_t steps,
                  size_t budget, Tree *witness)
{
    Walk walk = workspace(c, g);
    Incoming in;
    Tree best;
    bfs(g, &walk, r->root, r->mode);
    in = predecessors(c, g, r, &walk);
    if (witness != NULL) validate_tree(c, g, r, &walk, &in, witness);
    best = search(c, g, r, &in, steps);
    derive_depths(c, g, r, &best);
    validate_tree(c, g, r, &walk, &in, &best);
    if (witness != NULL)
        require(c, best.count == witness->count, "witness is not minimum");
    if (best.count > budget) stop(c, OVER_BUDGET, "proven optimum exceeds vertex budget");
    return witness == NULL ? best : *witness;
}

static const char *objective_name(const Request *r)
{
    return r->minimum ? "minimum" : "shortest";
}

static int objective(Context *c, const char *text)
{
    require(c, same(text, "minimum") || same(text, "shortest"), "bad objective");
    return same(text, "minimum");
}

static void write_witness(Context *c, const Graph *g, const Request *r,
                          const Tree *tree, const char *path)
{
    FILE *f = new_file(c, path);
    size_t i;
    fprintf(f, "spine-v1\t%s\t%s\t%s\t%zu\t%zu\t%zu\n", g->sha,
            views[r->mode], objective_name(r), r->root, tree->count, r->terminals.count);
    for (i = 1; i <= g->n; ++i) {
        if (included(r, tree, i))
            fprintf(f, "w\t%zu\t%zu\t%zu\t%u\t%s\n", i, tree->parent[i],
                    tree->depth[i], (unsigned)r->terminals.marked[i], g->v[i].name);
    }
    close_output(c);
}

static Tree read_witness(Context *c, const Graph *g, Request *r, const char *path)
{
    size_t i, prev = 0, expected;
    Tree tree = blank_tree(c, g);
    int seen_root = 0;
    open_input(c, path);
    expect(c, 7, "spine-v1");
    require(c, same(c->col[1], g->sha), "graph fingerprint mismatch");
    r->mode = word_id(c, c->col[2], views, 1, STATEMENT + 1);
    r->minimum = objective(c, c->col[3]);
    r->root = index_of(c, c->col[4], g->n);
    tree.count = index_of(c, c->col[5], g->n);
    expected = index_of(c, c->col[6], tree.count);
    r->terminals.marked = ARRAY(c, g->n + 1, unsigned char);
    r->terminals.count = 0;
    for (i = 0; i < tree.count; ++i) {
        size_t v;
        expect(c, 6, "w");
        v = index_of(c, c->col[1], g->n);
        require(c, v > prev && same(c->col[5], g->v[v].name),
                "vertex order or name mismatch");
        prev = v;
        tree.parent[v] = (size_t)number(c, c->col[2], g->n);
        tree.depth[v] = (size_t)number(c, c->col[3], g->n - 1);
        if (number(c, c->col[4], 1)) select_id(c, &r->terminals, v);
        if (v == r->root) seen_root = 1;
        else require(c, tree.parent[v] > 0, "missing parent");
    }
    end_input(c);
    require(c, seen_root && r->terminals.count == expected, "root or terminal count");
    return tree;
}

/* Reconstruct the direct obligations not used as tree edges. The edge role
 * is preserved even if the request observes only one of its two components. */
static void omissions(Context *c, const Graph *g, const Request *r,
                      const Tree *tree, const char *path)
{
    size_t v;
    FILE *f = new_file(c, path);
    fprintf(f, "omitted-v1\t%s\t%zu\n", g->sha, tree->omitted);
    for (v = 1; v <= g->n; ++v) {
        size_t j;
        if (!included(r, tree, v)) continue;
        for (j = g->off[v]; j < g->off[v + 1]; ++j) {
            Edge e = g->edges[j];
            if (tree->parent[e.to] != v && follows(r->mode, g->v[v].kind, e.role))
                fprintf(f, "e\t%zu\t%zu\t%s\t%s\t%s\n", v, e.to, views[e.role],
                        g->v[v].name, g->v[e.to].name);
        }
    }
    close_output(c);
}

/* Source tables are local provenance lookups, not proofs of identity against
 * a remote repository. Check the selection only after solving the request. */
typedef struct {
    uint64_t group, line;
    unsigned flags;
} Location;

static int location_order(const void *p, const void *q)
{
    const Location *a = (const Location *)p, *b = (const Location *)q;
    return (a->group > b->group) - (a->group < b->group);
}

static void check_sources(Context *c, const Graph *g, const Request *r,
                          const Tree *tree, const char *path)
{
    size_t i, listed = 0, omitted = 0;
    open_input(c, path);
    for (i = 1; i <= g->n; ++i) {
        size_t j, outside = 0, edges = 0;
        uint64_t first, last;
        if (!included(r, tree, i)) continue;
        require(c, row(c, 6) && index_of(c, c->col[0], g->n) == i, "source id");
        require(c, c->col[1][0] != '/' && strstr(c->col[1], "..") == NULL &&
                strchr(c->col[1], '\\') == NULL && strchr(c->col[1], ':') == NULL,
                "invalid source path");
        first = number(c, c->col[2], UINT64_MAX);
        last = number(c, c->col[3], UINT64_MAX);
        require(c, first > 0 && last >= first, "source lines");
        for (j = g->off[i]; j < g->off[i + 1]; ++j) {
            Edge e = g->edges[j];
            if (follows(r->mode, g->v[i].kind, e.role)) {
                ++edges;
                if (tree->parent[e.to] != i) ++outside;
            }
        }
        if (number(c, c->col[4], 1)) ++listed;
        else require(c, edges == 0, "arcs from unlisted vertex");
        require(c, number(c, c->col[5], g->m) == outside, "omitted edge count");
        omitted += outside;
    }
    end_input(c);
    require(c, omitted == tree->omitted, "omitted edge total");
    fprintf(c->report, "listed_sources=%zu unlisted_sources=%zu\n",
            listed, tree->count - listed);
}

static void check_catalog(Context *c, const Graph *g, const Request *r,
                          const Tree *tree, const Units *units, const char *path)
{
    size_t i, used = 0, boundary = 0;
    Location *where = ARRAY(c, g->n + 1, Location);
    Location *sorted = ARRAY(c, tree->count, Location);
    open_input(c, path);
    for (i = 1; i <= g->n; ++i) {
        size_t unit;
        if (!included(r, tree, i)) continue;
        require(c, row(c, 8) && index_of(c, c->col[0], g->n) == i &&
                number(c, c->col[1], g->n) == tree->parent[i] &&
                number(c, c->col[2], g->n) == tree->depth[i] &&
                same(c->col[3], g->v[i].name) && g->v[i].kind == THM,
                "catalog theorem or path mismatch");
        unit = (size_t)number(c, c->col[4], units->n);
        where[i].group = number(c, c->col[5], UINT64_MAX);
        where[i].line = number(c, c->col[6], UINT64_MAX);
        where[i].flags = (unsigned)number(c, c->col[7], 63);
        if (where[i].flags & 1u) ++boundary;
        check_home(c, units, unit, where[i].group, where[i].line);
        if (g->origin != NULL)
            require(c, g->origin[i].line == where[i].line && g->origin[i].unit == unit &&
                    g->v[i].group == where[i].group, "manifest location mismatch");
        sorted[used++] = where[i];
    }
    end_input(c);
    qsort(sorted, used, sizeof(Location), location_order);
    for (i = 1; i < used; ++i)
        require(c, sorted[i - 1].group < sorted[i].group &&
                sorted[i - 1].line < sorted[i].line, "catalog ownership order");
    for (i = 1; i <= g->n; ++i)
        if (tree->parent[i] != 0)
            require(c, where[i].group < where[tree->parent[i]].group,
                    "catalog producer is not earlier");
    fprintf(c->report, "catalog=%zu boundary=%zu interior=%zu\n",
            used, boundary, used - boundary);
}

/* A consumer owns all its declarations. Earlier non-Core theorems contribute
 * only their signature and type dependencies. Record the original body key
 * even on a cut so that changing just the proof invalidates the comparison. */
static int cut_theorem(const Graph *g, size_t consumer, size_t v)
{
    size_t owner = g->origin[v].unit;
    return owner > 0 && owner < consumer && g->v[v].kind == THM;
}

static void check_owners(Context *c, const Graph *g, const Units *units)
{
    size_t v;
    uint64_t counts[MAX_UNITS] = {0}, seen = 0;
    require(c, g->origin != NULL && units->home[units->n] == g->groups &&
            units->constants[units->n] == g->n, "manifest totals disagree");
    for (v = 1; v <= g->n; ++v) {
        const Origin *o = g->origin + v;
        check_home(c, units, o->unit, g->v[v].group, o->line);
        ++counts[o->unit];
    }
    for (v = 0; v <= units->n; ++v) {
        seen += counts[v];
        require(c, seen == units->constants[v], "unit constant count");
    }
}

static void enqueue_group(const Graph *g, size_t group, size_t *queue,
                          size_t *end, unsigned char *seen)
{
    size_t v;
    if (seen[group]) return;
    seen[group] = 1;
    for (v = g->first[group]; v != 0; v = g->v[v].next) queue[(*end)++] = v;
}

static void check_port(Context *c, const Graph *g, size_t owner, size_t v, int cut)
{
    const Origin *o = g->origin + v;
    const Vertex *node = g->v + v;
    expect(c, 12, "p");
    require(c, number(c, c->col[1], MAX_UNITS - 1) == owner &&
            number(c, c->col[2], MAX_UNITS - 1) == o->unit &&
            index_of(c, c->col[3], g->n) == v, "missing or wrong provider");
    require(c, same(c->col[4], cut ? "cut" : "keep") &&
            same(c->col[5], node->name) && same(c->col[6], kinds[node->kind]) &&
            same(c->col[7], o->safety) && same(c->col[8], o->levels) &&
            same(c->col[9], o->type), "signature mismatch");
    require(c, same(c->col[10], o->body) && same(c->col[11], cut ? "-" : o->body),
            "body anchor or imported view mismatch");
}

static void audit(Context *c, const Graph *g, const Units *units, const char *path)
{
    size_t *queue = ARRAY(c, g->n, size_t);
    unsigned char *seen = ARRAY(c, g->groups + 1, unsigned char);
    size_t owner, kept = 0, cut = 0;
    uint64_t remaining = UINT64_C(200000000);
    check_owners(c, g, units);
    open_input(c, path);
    expect(c, 2, "ports-v1");
    require(c, same(g->sha, c->col[1]), "provider manifest fingerprint mismatch");
    for (owner = 1; owner <= units->n; ++owner) {
        size_t start = 0, end = 0, i;
        memset(seen, 0, g->groups + 1);
        for (i = (size_t)units->home[owner - 1] + 1; i <= units->home[owner]; ++i)
            enqueue_group(g, i, queue, &end, seen);
        while (start < end) {
            size_t v = queue[start++], j;
            int signature = cut_theorem(g, owner, v);
            for (j = g->off[v]; j < g->off[v + 1]; ++j) {
                Edge e = g->edges[j];
                step(c, &remaining);
                if (signature && !(e.role & TYPE)) continue;
                enqueue_group(g, g->v[e.to].group, queue, &end, seen);
            }
        }
        for (i = 1; i <= units->constants[owner - 1]; ++i) {
            int sig;
            if (!seen[g->v[i].group]) continue;
            sig = cut_theorem(g, owner, i);
            check_port(c, g, owner, i, sig);
            if (sig) ++cut;
            else ++kept;
        }
    }
    end_input(c);
    fprintf(c->report, "groups=%zu constants=%zu units=%zu kept=%zu cut=%zu\n",
            g->groups, g->n, units->n + 1, kept, cut);
    fprintf(c->report, "reachable=closure provider=matched replay=unchecked "
            "interpretation=unchecked sha256=%s\n", g->sha);
}

/* A short certificate for the fixed, nonadaptive statement-column problem.
 * Bit i-1 of a column answers the query for rank i. No use of proof values. */
enum { RANKS = 29, COLUMNS = 154, QUERIES = 8 };

static unsigned bit_count(uint32_t x)
{
    unsigned n = 0;
    while (x != 0) {
        x &= x - 1;
        ++n;
    }
    return n;
}

static int separates(uint32_t mask, unsigned i, unsigned j)
{
    return (((mask >> (i - 1)) ^ (mask >> (j - 1))) & 1u) != 0;
}

static void load_masks(Context *c, const char *path, uint32_t *array, size_t count)
{
    static const char digits[] = "0123456789abcdef";
    size_t i;
    open_input(c, path);
    for (i = 0; i < count; ++i) {
        uint32_t m = 0;
        unsigned j;
        require(c, row(c, 1) && strlen(c->col[0]) == 8, "eight hex digits required");
        for (j = 0; j < 8; ++j) {
            const char *p = strchr(digits, c->col[0][j]);
            require(c, p != NULL, "invalid hex digit");
            m = (m << 4) | (uint32_t)(p - digits);
        }
        require(c, m != 0 && (m >> RANKS) == 0 && !separates(m, 9, 10),
                "column domain or equivalence mismatch");
        for (j = 0; j < i; ++j)
            require(c, array[j] != m, "duplicate column");
        array[i] = m;
    }
    end_input(c);
}

static uint32_t unique_column(Context *c, const uint32_t *columns, unsigned a, unsigned b)
{
    size_t i;
    uint32_t found = 0;
    for (i = 0; i < COLUMNS; ++i) {
        if (separates(columns[i], a, b)) {
            require(c, found == 0, "required separator is not unique");
            found = columns[i];
        }
    }
    require(c, found != 0, "unseparated pair");
    return found;
}

static void seven_impossible(Context *c, const uint32_t *columns)
{
    uint32_t f = unique_column(c, columns, 1, 2);
    uint32_t h = unique_column(c, columns, 20, 23);
    uint32_t roots = ((UINT32_C(1) << RANKS) - 1) ^ (UINT32_C(1) << 9);
    uint32_t bucket = roots & ~(f | h);
    unsigned size = bit_count(bucket), options = 0, least = RANKS;
    size_t i;
    require(c, f != h && size == 21 && (bucket & 5u) == 5u, "forced bucket");
    for (i = 0; i < COLUMNS; ++i) {
        if (separates(columns[i], 1, 3)) {
            unsigned yes = bit_count(bucket & columns[i]);
            unsigned larger = yes > size - yes ? yes : size - yes;
            if (larger < least) least = larger;
            ++options;
        }
    }
    require(c, options == 5 && least == 18 && least > (1u << (7 - 3)),
            "no pigeonhole certificate");
}

static void profiles(Context *c, const char *columns, const char *queries,
                     const char *codes)
{
    uint32_t all[COLUMNS], q[QUERIES];
    unsigned rank[RANKS], i, j;
    char *names[RANKS];
    load_masks(c, columns, all, COLUMNS);
    load_masks(c, queries, q, QUERIES);
    for (j = 0; j < QUERIES; ++j) {
        for (i = 0; i < COLUMNS && all[i] != q[j]; ++i) { }
        require(c, i < COLUMNS, "query not in column set");
    }
    seven_impossible(c, all);
    open_input(c, codes);
    for (i = 0; i < RANKS; ++i) {
        rank[i] = 0;
        for (j = 0; j < QUERIES; ++j) rank[i] |= ((q[j] >> i) & 1u) << j;
        require(c, row(c, 3) && index_of(c, c->col[0], RANKS) == i + 1 &&
                number(c, c->col[2], 255) == rank[i], "rank or code mismatch");
        names[i] = copy_text(c, c->col[1]);
        for (j = 0; j < i; ++j) {
            require(c, !same(names[i], names[j]), "duplicate root");
            require(c, (rank[j] == rank[i]) == (j == 8 && i == 9),
                    "wrong class partition");
        }
    }
    end_input(c);
    fprintf(c->report, "roots=29 classes=28 equal=9,10 columns=154 forced_bucket=21 "
            "third_choices=5 residual_lower=18 four_bits=16 minimum_fixed=8\n");
}

/* A separate export of type / ordered-signature comparisons. Its trusted
 * table pin includes both identifier spaces. Never compare source line
 * numbers across different source exports. */
typedef struct {
    uint64_t source, name, parameters, type;
    unsigned char pair[64];
} Signature;

typedef struct {
    Signature *items;
    size_t count;
    uint64_t parameters;
    char pair_hash[65];
} SignatureTable;

static int word_order(const void *p, const void *q)
{
    uint64_t a = *(const uint64_t *)p, b = *(const uint64_t *)q;
    return (a > b) - (a < b);
}

static void hex_digest(Context *c, const char *text, unsigned char *bytes)
{
    static const char digits[] = "0123456789abcdef";
    size_t j;
    require(c, strlen(text) == 64, "digest length");
    for (j = 0; j < 32; ++j) {
        const char *hi = strchr(digits, text[2 * j]);
        const char *lo = strchr(digits, text[2 * j + 1]);
        require(c, hi != NULL && lo != NULL, "bad hex digest");
        bytes[j] = (unsigned char)(16 * (hi - digits) + (lo - digits));
    }
}

static void hash_row(Digest *hash, char **fields, size_t count)
{
    size_t j;
    for (j = 0; j < count; ++j) {
        absorb(hash, fields[j], strlen(fields[j]));
        absorb(hash, j + 1 == count ? "\n" : "\t", 1);
    }
}

static SignatureTable load_signatures(Context *c, const char *path, const char *pin,
                                      size_t expected)
{
    static const char *const columns[] = {
        "source_line", "output_line", "source_name", "output_name", "params",
        "source_type", "output_type", "source_type_sha256", "output_type_sha256",
        "source_sig_sha256", "output_sig_sha256"
    };
    Digest all = initial_digest(), pairs = initial_digest();
    size_t i, limit = expected == 0 ? MAX_VERTICES : expected;
    uint64_t *names = ARRAY(c, limit, uint64_t), *views_out = ARRAY(c, limit, uint64_t);
    uint64_t prev = 0, last = 0;
    SignatureTable t = {ARRAY(c, limit, Signature), 0, 0, {0}};
    char normalized[65];
    open_input(c, path);
    require(c, row(c, 11), "missing signature header");
    for (i = 0; i < 11; ++i)
        require(c, same(columns[i], c->col[i]), "signature column mismatch");
    hash_row(&all, c->col, 11);
    while (row(c, 11)) {
        uint64_t values[7];
        Signature *v;
        require(c, t.count < limit, "too many signature rows");
        hash_row(&all, c->col, 11);
        for (i = 0; i < 7; ++i) {
            values[i] = number(c, c->col[i], UINT64_MAX);
            require(c, i == 4 || values[i] != 0, "positive identifier required");
        }
        require(c, values[0] > prev && values[1] > last, "nonmonotone signature lines");
        require(c, same(c->col[7], c->col[8]) && same(c->col[9], c->col[10]),
                "type or ordered signature differs");
        prev = values[0];
        last = values[1];
        names[t.count] = values[2];
        views_out[t.count] = values[3];
        v = t.items + t.count++;
        v->source = prev;
        v->name = values[2];
        v->parameters = values[4];
        v->type = values[5];
        t.parameters = add(c, t.parameters, v->parameters);
        hex_digest(c, c->col[7], v->pair);
        hex_digest(c, c->col[9], v->pair + 32);
        absorb(&pairs, v->pair, 64);
    }
    close_input(c);
    require(c, t.count != 0 && (expected == 0 || expected == t.count),
            "signature row count");
    qsort(names, t.count, sizeof(uint64_t), word_order);
    qsort(views_out, t.count, sizeof(uint64_t), word_order);
    for (i = 1; i < t.count; ++i)
        require(c, names[i] != names[i - 1] && views_out[i] != views_out[i - 1],
                "nonunique name identifier");
    finish_digest(&all, normalized);
    finish_digest(&pairs, t.pair_hash);
    require(c, same(normalized, pin), "signature table pin mismatch");
    return t;
}

static void signatures(Context *c, const char *path, const char *pin, size_t count,
                       const char *parent, const char *parent_pin)
{
    SignatureTable t;
    require(c, (parent == NULL) == (parent_pin == NULL), "parent requires pin");
    t = load_signatures(c, path, pin, count);
    if (parent != NULL) {
        SignatureTable sup = load_signatures(c, parent, parent_pin, 0);
        size_t i, j = 0;
        for (i = 0; i < t.count; ++i) {
            const Signature *a = t.items + i, *b;
            while (j < sup.count && sup.items[j].source < a->source) ++j;
            require(c, j < sup.count, "missing source in parent");
            b = sup.items + j;
            require(c, a->source == b->source && a->name == b->name &&
                    a->parameters == b->parameters && a->type == b->type &&
                    memcmp(a->pair, b->pair, 64) == 0, "parent signature mismatch");
        }
        fprintf(c->report, "subset=%zu parent=%zu\n", t.count, sup.count);
    }
    fprintf(c->report, "records=%zu parameters=%" PRIu64 " pairs_sha256=%s\n",
            t.count, t.parameters, t.pair_hash);
}


/* Disjoint membership classes. A nonzero class belongs to one or more
 * questions. A cell of the class table is NOT a cell of the question table. */
enum { NQUEST = 6, NROLE = 4, NMASK = 64 };
typedef struct {
    uint64_t by_role[NMASK][NROLE];
    unsigned bits;
    uint64_t selected;
} Provider;

typedef struct {
    uint64_t counts[NQUEST], theorem[NQUEST], total, selected, overlap;
    uint64_t with_target, with_direct, early_target, early_direct;
    size_t cells, questions, producers;
} Counts;

typedef struct {
    const char *table, *pin, *flags, *flag_pin, *roles, *role_pin;
    const char *members, *member_pin, *catalog;
} Evidence;

static int valid_mask(unsigned mask)
{
    /* Signed and Frontier agree. Targets imply Surface. Directs imply
     * Targets. A signed theorem occurs in Boundary, and conversely. */
    return mask == 6 || mask == 7 || mask == 8 || mask == 14 || mask == 15 ||
           mask == 24 || mask == 31 || mask == 56 || mask == 63;
}

static void count_answers(Context *c, Counts *t, unsigned mask,
                          uint64_t n, uint64_t proofs, int early)
{
    unsigned b;
    ++t->cells;
    t->selected = add(c, t->selected, n);
    if ((mask & 7u) && (mask & 56u)) t->overlap = add(c, t->overlap, n);
    if ((mask & 17u) == 17u) t->with_target = add(c, t->with_target, n);
    if ((mask & 33u) == 33u) t->with_direct = add(c, t->with_direct, n);
    if (early && (mask & 16u)) t->early_target = add(c, t->early_target, n);
    if (early && (mask & 32u)) t->early_direct = add(c, t->early_direct, n);
    for (b = 0; b < NQUEST; ++b) {
        if (mask & (1u << b)) {
            t->counts[b] = add(c, t->counts[b], n);
            t->theorem[b] = add(c, t->theorem[b], proofs);
            t->total = add(c, t->total, n);
        }
    }
}

static Provider *answer_table(Context *c, const Units *u, size_t cut,
                              const Evidence *e, Counts *t)
{
    static const char *const labels[] = {"unit","mask","theorem","definition","inductive","opaque"};
    Provider *p = ARRAY(c, u->n + 1, Provider);
    size_t i, previous = 0;
    char actual[65];
    Digest hash = initial_digest();
    open_input(c, e->table);
    require(c, row(c, 6), "answer heading");
    for (i = 0; i < 6; ++i) require(c, same(c->col[i], labels[i]), "answer heading");
    hash_row(&hash, c->col, 6);
    while (row(c, 6)) {
        size_t unit = index_of(c, c->col[0], u->n);
        unsigned mask = (unsigned)number(c, c->col[1], 63);
        size_t key = unit * NMASK + mask;
        uint64_t *a = p[unit].by_role[mask], n = 0;
        hash_row(&hash, c->col, 6);
        require(c, key > previous && valid_mask(mask), "unordered or invalid answer cell");
        previous = key;
        require(c, unit <= cut || !(mask & 7u), "late boundary provider");
        for (i = 0; i < NROLE; ++i) {
            a[i] = number(c, c->col[2 + i], UINT64_MAX);
            n = add(c, n, a[i]);
        }
        require(c, n && (!(mask & 17u) || a[0] == n) &&
                ((mask & 7u) != 6u || a[0] == 0), "invalid answer role");
        p[unit].selected = add(c, p[unit].selected, n);
        require(c, p[unit].selected <= u->home[unit] - u->home[unit - 1],
                "answers exceed available groups");
        p[unit].bits |= mask;
        count_answers(c, t, mask, n, a[0], unit <= cut);
    }
    close_input(c);
    finish_digest(&hash, actual);
    if (e->pin) require(c, same(e->pin, actual), "answer table pin mismatch");
    for (i = 1; i <= u->n; ++i) {
        if (p[i].bits) ++t->producers;
        t->questions += bit_count(p[i].bits);
    }
    return p;
}

static unsigned char *read_vector(Context *c, const char *path, const char *pin,
                                  size_t n)
{
    Digest hash = initial_digest();
    char actual[65];
    unsigned char *bytes = ARRAY(c, n, unsigned char);
    open_input(c, path);
    if (fread(bytes, 1, n, c->input) != n) {
        if (ferror(c->input)) stop(c, IO_ERROR, "vector read error");
        stop(c, INVALID, "truncated membership vector");
    }
    end_input(c);
    absorb(&hash, bytes, n);
    finish_digest(&hash, actual);
    require(c, same(pin, actual), "membership vector pin mismatch");
    return bytes;
}

static void reconcile(Context *c, const Units *u, Provider *p,
                      const unsigned char *flags, const unsigned char *roles)
{
    size_t i, slot, base = (size_t)u->home[0];
    static const char letters[] = "TDIO";
    for (slot = 0; slot < base; ++slot)
        require(c, !flags[slot], "selected Core declaration");
    for (i = 1; i <= u->n; ++i) {
        uint64_t selected = 0;
        for (; slot < u->home[i]; ++slot) {
            unsigned mask = flags[slot];
            const char *role = strchr(letters, roles[slot - base]);
            require(c, role != NULL && *role, "invalid provider role");
            if (mask) {
                uint64_t *cell;
                require(c, valid_mask(mask), "membership mask");
                cell = &p[i].by_role[mask][role - letters];
                require(c, *cell != 0, "provider class or role mismatch");
                --*cell;
                ++selected;
            }
        }
        require(c, p[i].selected == selected, "missing provider class");
    }
}

/* The catalog is also checked with verify. Here only the origin coordinates,
 * member kind and six question bits are compared to an independent index. */
static Location *origin_list(Context *c, const Units *u, const char *file, size_t *n)
{
    size_t previous = 0, i;
    Location *where;
    if (file == NULL) return NULL;
    where = ARRAY(c, MAX_VERTICES, Location);
    open_input(c, file);
    while (row(c, 8)) {
        size_t id = index_of(c, c->col[0], MAX_VERTICES);
        size_t unit = index_of(c, c->col[4], u->n);
        Location *item;
        require(c, id > previous && *n < MAX_VERTICES, "catalog id order");
        previous = id;
        (void)number(c, c->col[1], MAX_VERTICES);
        (void)number(c, c->col[2], MAX_VERTICES);
        item = where + (*n)++;
        item->group = number(c, c->col[5], UINT64_MAX);
        item->line = number(c, c->col[6], UINT64_MAX);
        item->flags = (unsigned)number(c, c->col[7], 63);
        check_home(c, u, unit, item->group, item->line);
    }
    close_input(c);
    require(c, *n != 0, "empty catalog");
    qsort(where, *n, sizeof(Location), location_order);
    for (i = 1; i < *n; ++i)
        require(c, where[i - 1].group < where[i].group && where[i - 1].line < where[i].line,
                "catalog coordinate order");
    return where;
}

static uint64_t member_mask(Context *c, const char *s)
{
    static const char digits[] = "0123456789abcdef";
    uint64_t m = 0;
    size_t i;
    require(c, strlen(s) == 16, "membership width");
    for (i = 0; i < 16; ++i) {
        const char *digit = strchr(digits, s[i]);
        require(c, digit != NULL, "membership digit");
        m = (m << 4) | (uint64_t)(digit - digits);
    }
    require(c, (m & ((UINT64_C(1) << 29) - 1)) == (m >> 35) &&
            (m & (UINT64_C(1) << 32)), "solution membership lanes");
    return m;
}

typedef struct {
    const Units *u;
    size_t cut, count, matched, owner;
    uint64_t prior, residual;
    const unsigned char *flags, *roles;
    Location *selected;
} IndexJoin;

static void match_group(Context *c, IndexJoin *j, size_t pos)
{
    static const char *const tags[] = {"thm","def","inductive","opaque","axiom","quot"};
    const Units *u = j->u;
    size_t base = (size_t)u->home[0];
    uint64_t line = number(c, c->col[1], UINT64_MAX);
    unsigned kind = word_id(c, c->col[3], tags, 0, 6);
    uint64_t mask = member_mask(c, c->col[4]);
    unsigned prefix = 0;
    require(c, number(c, c->col[0], UINT64_MAX) == pos &&
            number(c, c->col[2], UINT64_MAX) > 0 && line > j->prior,
            "member ordinal, name or line");
    j->prior = line;
    if (pos == u->home[j->owner]) ++j->owner;
    check_home(c, u, j->owner, pos + 1, line);
    if (!(mask >> 35)) ++j->residual;
    if (pos >= base) {
        require(c, kind < NROLE && (unsigned char)"TDIO"[kind] == j->roles[pos - base],
                "member role");
        if (j->owner <= j->cut && ((mask >> 33) & 1u)) prefix = kind == 0 ? 7u : 6u;
    }
    require(c, (j->flags[pos] & 7u) == prefix, "member boundary");
    if (j->matched < j->count && j->selected[j->matched].group == pos + 1) {
        Location *item = &j->selected[j->matched++];
        require(c, kind == 0 && item->line == line && item->flags == j->flags[pos],
                "catalog does not match member index");
    }
}

static void check_members(Context *c, IndexJoin *j, const Evidence *e)
{
    static const char *const header[] = {"decl","line","name","kind","mask"};
    Digest hash = initial_digest();
    char actual[65];
    size_t pos;
    j->selected = origin_list(c, j->u, e->catalog, &j->count);
    open_input(c, e->members);
    require(c, row(c, 5), "member heading");
    for (pos = 0; pos < 5; ++pos) require(c, same(c->col[pos], header[pos]), "member heading");
    hash_row(&hash, c->col, 5);
    for (pos = 0; pos < j->u->home[j->u->n]; ++pos) {
        require(c, row(c, 5), "missing member");
        hash_row(&hash, c->col, 5);
        match_group(c, j, pos);
    }
    end_input(c);
    finish_digest(&hash, actual);
    require(c, same(e->member_pin, actual), "member pin mismatch");
    require(c, j->matched == j->count, "catalog entry not found");
    fprintf(c->report, "members=%zu outside_29=%" PRIu64 " catalog_origins=%zu\n",
            pos, j->residual, j->matched);
}

static void questions(Context *c, const Units *u, size_t cut, const Evidence *e)
{
    Counts t = {0};
    Provider *p;
    size_t b;
    static const char *const names[] = {
        "Boundary","Signed","Frontier","Surface","Targets","Directs"
    };
    require(c, cut && cut < u->n, "invalid question boundary");
    require(c, (!!e->flags == !!e->roles) && (!!e->flag_pin == !!e->flags) &&
            (!!e->role_pin == !!e->roles) && (!!e->members == !!e->member_pin) &&
            (!e->members || e->flags) && (!e->catalog || e->members),
            "incomplete index evidence");
    p = answer_table(c, u, cut, e, &t);
    if (e->flags) {
        IndexJoin j = {0};
        size_t n, base;
        if (u->home[u->n] > MAX_BYTES) stop(c, UNKNOWN, "index workspace limit");
        n = (size_t)u->home[u->n];
        base = (size_t)u->home[0];
        j.u = u;
        j.cut = cut;
        j.flags = read_vector(c, e->flags, e->flag_pin, n);
        j.roles = read_vector(c, e->roles, e->role_pin, n - base);
        reconcile(c, u, p, j.flags, j.roles);
        if (e->members) check_members(c, &j, e);
        fprintf(c->report, "flags=%zu roles=%zu\n", n, n - base);
    }
    fprintf(c->report, "providers=%zu mask_cells=%zu question_cells=%zu\n",
            t.producers, t.cells, t.questions);
    fprintf(c->report, "unique=%" PRIu64 " occurrences=%" PRIu64 " overlap=%" PRIu64 "\n",
            t.selected, t.total, t.overlap);
    for (b = 0; b < NQUEST; ++b)
        fprintf(c->report, "%s=%" PRIu64 " theorems=%" PRIu64 " other=%" PRIu64 "\n",
                names[b], t.counts[b], t.theorem[b], t.counts[b] - t.theorem[b]);
    fprintf(c->report, "target_early=%" PRIu64 " direct_early=%" PRIu64
            " target_boundary=%" PRIu64 " direct_boundary=%" PRIu64 "\n",
            t.early_target, t.early_direct, t.with_target, t.with_direct);
}

/* Each command whitelists its options. Unknown, duplicate and ignored options
 * are errors. A verification request may additionally pin the external goal. */
enum {
    GRAPH, MANIFEST, ROOT, MODE, OBJECTIVE, TERMINALS, BUDGET, WITNESS, STEPS,
    CATALOG, SOURCES, UNITS, PORTS, PIN, OUTPUT, SCOPE, ROOTS, KEEP_CORE, CUT,
    COST, CAPACITY, COLUMN_FILE, QUERY_FILE, CODE_FILE, MEMBERSHIP, OMISSIONS,
    TABLE, RECORDS, PARENT, PARENT_PIN, FLAGS, FLAG_PIN, ROLES, ROLE_PIN,
    MEMBERS, MEMBER_PIN, OPTIONS
};
static const char *const keys[OPTIONS] = {
    "--graph", "--manifest", "--root", "--mode", "--objective", "--terminals",
    "--budget", "--witness", "--steps", "--catalog", "--sources", "--units",
    "--ports", "--pin", "--output", "--scope", "--roots", "--keep-core",
    "--fixed-after", "--cost", "--capacity", "--columns", "--queries", "--codes",
    "--membership", "--omissions", "--table", "--records", "--parent", "--parent-pin",
    "--flags", "--flags-pin", "--roles", "--roles-pin", "--members", "--members-pin"
};
#define OPTION(i) (UINT64_C(1) << (i))

typedef struct {
    const char *value[OPTIONS];
    uint64_t mask;
} Args;

static Args parse(Context *c, int argc, char **argv)
{
    Args a = {{NULL}, 0};
    int i;
    for (i = 2; i < argc; ++i) {
        unsigned key = word_id(c, argv[i], keys, 0, OPTIONS);
        require(c, !(a.mask & OPTION(key)), "duplicate option");
        a.mask |= OPTION(key);
        if (key == KEEP_CORE) a.value[key] = "yes";
        else {
            ++i;
            require(c, i < argc && *argv[i] != '\0' && strncmp(argv[i], "--", 2) != 0,
                    "missing option value");
            a.value[key] = argv[i];
        }
    }
    return a;
}

static const char *need(Context *c, const Args *a, unsigned id)
{
    if (a->value[id] == NULL) {
        if (c->errors != NULL) fprintf(c->errors, "Required %s\n", keys[id]);
        stop(c, INVALID, "missing option");
    }
    return a->value[id];
}

static void only(Context *c, const Args *a, uint64_t allowed)
{
    require(c, !(a->mask & ~allowed), "option not applicable to command");
}

static void print_help(FILE *out)
{
    fputs("ndjson-spine-extractor 1\n"
          "  spine INPUT --root NAME --terminals FILE [--witness FILE] [GOAL]\n"
          "  verify INPUT --witness FILE [--root NAME] [--terminals FILE] [GOAL] [--omissions FILE]\n"
          "  audit --manifest FILE --units FILE --ports FILE [--pin HEX]\n"
          "  rank INPUT --scope MODE --roots FILE [--membership FILE]\n"
          "  signatures --table FILE --records N --pin HEX [--parent FILE --parent-pin HEX]\n"
          "  pack INPUT --output FILE\n"
          "  fingerprint INPUT\n"
          "  questions --units FILE --fixed-after K --table FILE [--pin HEX]\n"
          "    [--flags FILE --flags-pin HEX --roles FILE --roles-pin HEX\n"
          "     [--members FILE --members-pin HEX [--catalog FILE]]]\n"
          "  partition --units FILE --keep-core --fixed-after N --cost link\n"
          "  capacity --units FILE --fixed-after N --capacity FILE\n"
          "  profile --columns FILE --queries FILE --codes FILE\n"
          "INPUT = (--graph FILE | --manifest FILE) [--pin HEX]\n"
          "GOAL = [--mode MODE] [--objective shortest|minimum] [--budget N]\n"
          "       [--steps N] [--catalog FILE --units FILE [--sources FILE]]\n"
          "MODE = value | type | both | statement\n", out);
}

static void check_request(Context *c, const Graph *g, const Args *a, const Request *r)
{
    if (a->value[ROOT] != NULL)
        require(c, lookup(c, g, a->value[ROOT]) == r->root, "wrong requested root");
    if (a->value[MODE] != NULL)
        require(c, same(a->value[MODE], views[r->mode]), "wrong requested mode");
    if (a->value[OBJECTIVE] != NULL)
        require(c, same(a->value[OBJECTIVE], objective_name(r)), "wrong requested objective");
    if (a->value[TERMINALS] != NULL) {
        Selection s = selection(c, g, a->value[TERMINALS]);
        require(c, memcmp(s.marked, r->terminals.marked, g->n + 1) == 0,
                "wrong requested endpoints");
    }
}

static void spine(Context *c, const Graph *g, const Args *a, int verify)
{
    Request r;
    Tree t, declared;
    size_t budget = a->value[BUDGET] ?
        (size_t)number(c, a->value[BUDGET], SIZE_MAX) : g->n;
    uint64_t limit = a->value[STEPS] ?
        number(c, a->value[STEPS], UINT64_MAX) : DEFAULT_STEPS;
    require(c, (a->value[UNITS] == NULL) == (a->value[CATALOG] == NULL) &&
            (!a->value[SOURCES] || a->value[CATALOG]), "catalog requires units");
    if (verify) {
        declared = read_witness(c, g, &r, need(c, a, WITNESS));
        check_request(c, g, a, &r);
    } else {
        r.root = lookup(c, g, need(c, a, ROOT));
        r.mode = a->value[MODE] ? word_id(c, a->value[MODE], views, 1, STATEMENT + 1) : VALUE;
        r.minimum = a->value[OBJECTIVE] ? objective(c, a->value[OBJECTIVE]) : 0;
        r.terminals = selection(c, g, need(c, a, TERMINALS));
    }
    t = solve(c, g, &r, limit, budget, verify ? &declared : NULL);
    if (a->value[CATALOG] != NULL) {
        Units *u = load_units(c, a->value[UNITS]);
        check_catalog(c, g, &r, &t, u, a->value[CATALOG]);
        if (a->value[SOURCES] != NULL) check_sources(c, g, &r, &t, a->value[SOURCES]);
    }
    if (verify && a->value[OMISSIONS] != NULL)
        omissions(c, g, &r, &t, a->value[OMISSIONS]);
    if (!verify && a->value[WITNESS] != NULL)
        write_witness(c, g, &r, &t, a->value[WITNESS]);
    fprintf(c->report, "%s mode=%s objective=%s root=%zu reachable=%zu terminals=%zu "
            "vertices=%zu edges=%zu forced=%d omitted=%zu\n",
            verify ? "VERIFIED" : "OPTIMUM", views[r.mode], objective_name(&r), r.root,
            t.reachable, r.terminals.count, t.count, t.count - 1, t.forced, t.omitted);
    fprintf(c->report, "provider=%s replay=unchecked interpretation=unchecked sha256=%s\n",
            a->value[CATALOG] == NULL ? "unchecked" : "catalog", g->sha);
}

static void graph_command(Context *c, const char *cmd, const Args *a)
{
    Graph *g;
    int manifest = a->value[MANIFEST] != NULL;
    uint64_t common = OPTION(GRAPH) | OPTION(MANIFEST) | OPTION(PIN);
    require(c, manifest != (a->value[GRAPH] != NULL), "choose one graph or manifest");
    g = load_graph(c, a->value[manifest ? MANIFEST : GRAPH], manifest);
    if (a->value[PIN] != NULL)
        require(c, same(g->sha, a->value[PIN]), "input pin mismatch");
    if (same(cmd, "spine") || same(cmd, "verify")) {
        only(c, a, common | OPTION(ROOT) | OPTION(MODE) | OPTION(OBJECTIVE) |
             OPTION(TERMINALS) | OPTION(BUDGET) | OPTION(WITNESS) | OPTION(STEPS) |
             OPTION(CATALOG) | OPTION(SOURCES) | OPTION(UNITS) |
             (same(cmd, "verify") ? OPTION(OMISSIONS) : 0u));
        spine(c, g, a, same(cmd, "verify"));
    } else if (same(cmd, "audit")) {
        const Units *units;
        only(c, a, OPTION(MANIFEST) | OPTION(PIN) | OPTION(UNITS) | OPTION(PORTS));
        units = load_units(c, need(c, a, UNITS));
        audit(c, g, units, need(c, a, PORTS));
    } else if (same(cmd, "rank")) {
        unsigned mode;
        only(c, a, common | OPTION(SCOPE) | OPTION(ROOTS) | OPTION(MEMBERSHIP));
        mode = word_id(c, need(c, a, SCOPE), views, 1, STATEMENT + 1);
        rank_roots(c, g, mode, need(c, a, ROOTS), a->value[MEMBERSHIP]);
    } else if (same(cmd, "pack") || same(cmd, "fingerprint")) {
        if (same(cmd, "pack")) {
            only(c, a, common | OPTION(OUTPUT));
            encode(c, g, new_file(c, need(c, a, OUTPUT)));
            close_output(c);
        } else only(c, a, common);
        fprintf(c->report, "%s\n", g->sha);
    } else stop(c, INVALID, "unknown command");
}

static void question_command(Context *c, const Args *a)
{
    const Units *units;
    size_t cut;
    Evidence e;
    only(c, a, OPTION(TABLE) | OPTION(UNITS) | OPTION(CUT) | OPTION(PIN) |
         OPTION(FLAGS) | OPTION(FLAG_PIN) | OPTION(ROLES) | OPTION(ROLE_PIN) |
         OPTION(MEMBERS) | OPTION(MEMBER_PIN) | OPTION(CATALOG));
    units = load_units(c, need(c, a, UNITS));
    cut = index_of(c, need(c, a, CUT), units->n);
    e.table = need(c, a, TABLE);
    e.pin = a->value[PIN];
    e.flags = a->value[FLAGS];
    e.flag_pin = a->value[FLAG_PIN];
    e.roles = a->value[ROLES];
    e.role_pin = a->value[ROLE_PIN];
    e.members = a->value[MEMBERS];
    e.member_pin = a->value[MEMBER_PIN];
    e.catalog = a->value[CATALOG];
    questions(c, units, cut, &e);
}

static void dispatch(Context *c, int argc, char **argv)
{
    Args a;
    const char *cmd;
    require(c, argc >= 2, "use --help for commands");
    cmd = argv[1];
    if (argc == 2 && same(cmd, "--help")) {
        print_help(c->report);
        return;
    }
    a = parse(c, argc, argv);
    if (same(cmd, "partition") || same(cmd, "capacity")) {
        const Units *units = load_units(c, need(c, &a, UNITS));
        size_t cut = index_of(c, need(c, &a, CUT), units->n);
        if (same(cmd, "partition")) {
            only(c, &a, OPTION(UNITS) | OPTION(CUT) | OPTION(KEEP_CORE) | OPTION(COST));
            require(c, a.value[KEEP_CORE] != NULL && same(need(c, &a, COST), "link"),
                    "only --keep-core --cost link supported");
            print_plans(c, units, cut);
        } else {
            only(c, &a, OPTION(UNITS) | OPTION(CUT) | OPTION(CAPACITY));
            capacity(c, units, cut, need(c, &a, CAPACITY));
        }
    } else if (same(cmd, "questions")) {
        question_command(c, &a);
    } else if (same(cmd, "signatures")) {
        size_t count;
        only(c, &a, OPTION(TABLE) | OPTION(RECORDS) | OPTION(PIN) |
             OPTION(PARENT) | OPTION(PARENT_PIN));
        count = index_of(c, need(c, &a, RECORDS), MAX_VERTICES);
        signatures(c, need(c, &a, TABLE), need(c, &a, PIN), count,
                   a.value[PARENT], a.value[PARENT_PIN]);
    } else if (same(cmd, "profile")) {
        only(c, &a, OPTION(COLUMN_FILE) | OPTION(QUERY_FILE) | OPTION(CODE_FILE));
        profiles(c, need(c, &a, COLUMN_FILE), need(c, &a, QUERY_FILE),
                 need(c, &a, CODE_FILE));
    } else graph_command(c, cmd, &a);
}

/* Context is owned by the caller so cleanup after longjmp does not depend on
 * the value of any modified automatic variable in the frame with setjmp. */
static int execute(Context *c, int argc, char **argv)
{
    if (setjmp(c->handler) != 0) return c->status;
    dispatch(c, argc, argv);
    if (fflush(c->report) != 0 || ferror(c->report))
        stop(c, IO_ERROR, "report write failed");
    return 0;
}

#ifndef SPINE_LIBRARY
int main(int argc, char **argv)
{
    Context c = {0};
    int rc;
    c.report = stdout;
    c.errors = stderr;
    rc = execute(&c, argc, argv);
    release(&c);
    return rc;
}
#endif
