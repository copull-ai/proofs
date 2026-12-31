/*
 * Copyright 2026 Natsuki Yamaguchi
 * Copull  https://copull.ai  https://github.com/copull-ai/proofs
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * No patent license is granted.
 *
 * Independent ISO C99 worksheet checker. Standard input holds one experiment.
 * Field order is documented in the accompanying worksheet specification.
 * Times are recovery epochs. The site noise premise and the assumed code
 * distance are inputs. Sampling and decoder certification are separate.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>

#define RADIX UINT64_C(1000000)
#define WIDTH 64u
#define SCALE 50u
#define LIMIT 1024u
#define ROWS 2048u
#define PORTS (2u * LIMIT)
#define WORDS ((PORTS + 63u) / 64u)
#define DEPTH 32u
#define DEGREE 32u
#define STATES 65536u

typedef uint64_t U;
typedef uint32_t D;
typedef struct { D digit[WIDTH]; } Number;
typedef struct {
    unsigned n, k, d, r, held, streams;
    U work, demand;
} Job;
typedef struct {
    U blocks, extra, units, area, time, routes;
    Number memory, volume, total;
} Cost;

static void check(int ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "REJECT %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static int space(int c)
{
    return c == ' ' || c == '\n' || c == '\t' || c == '\r';
}

static int start(void)
{
    int c;
    do { c = getchar(); } while (space(c));
    return c;
}

static void label(const char *text)
{
    int c = start();
    while (*text) {
        check(c == (unsigned char)*text, "unexpected field name");
        ++text;
        c = getchar();
    }
    check(space(c) || c == EOF, "missing field separator");
}

static U value(U upper)
{
    U n = 0;
    int c = start();
    check(c >= '0' && c <= '9', "unsigned integer expected");
    do {
        U x = (U)(c - '0');
        check(x <= upper && n <= (upper - x) / 10u, "integer outside field range");
        n = n * 10u + x;
        c = getchar();
        check(n || c < '0' || c > '9', "leading zero");
    } while (c >= '0' && c <= '9');
    check(space(c) || c == EOF, "invalid integer");
    return n;
}

static unsigned small(unsigned upper)
{
    return (unsigned)value(upper);
}

static U plus(U a, U b)
{
    check(a <= UINT64_MAX - b, "word addition overflow");
    return a + b;
}

static U times(U a, U b)
{
    check(!a || b <= UINT64_MAX / a, "word multiplication overflow");
    return a * b;
}

static U ceiling(U x, U y)
{
    check(y != 0, "empty divisor");
    return x / y + (x % y != 0);
}

static Number whole(U x)
{
    Number a = {{0}};
    unsigned i = 0;
    while (x) {
        a.digit[i++] = (D)(x % RADIX);
        x /= RADIX;
    }
    return a;
}

static Number shifted(Number a, unsigned places)
{
    unsigned i;
    check(places < WIDTH, "invalid shift");
    for (i = WIDTH - places; i < WIDTH; ++i) check(!a.digit[i], "shift overflow");
    for (i = WIDTH; i > places; --i) a.digit[i - 1u] = a.digit[i - 1u - places];
    for (i = 0; i < places; ++i) a.digit[i] = 0;
    return a;
}

static Number sum(Number a, Number b)
{
    unsigned i;
    D carry = 0;
    for (i = 0; i < WIDTH; ++i) {
        D x = a.digit[i] + b.digit[i] + carry;
        carry = (D)(x >= RADIX);
        a.digit[i] = (D)(x - RADIX * carry);
    }
    check(!carry, "large addition overflow");
    return a;
}

static Number product(Number a, Number b)
{
    unsigned i, j;
    Number z = {{0}};
    for (i = 0; i < WIDTH; ++i) if (a.digit[i]) {
        U carry = 0;
        for (j = 0; j < WIDTH - i; ++j) {
            U x = carry + (U)a.digit[i] * b.digit[j] + z.digit[i+j];
            z.digit[i+j] = (D)(x % RADIX);
            carry = x / RADIX;
        }
        check(!carry, "large product overflow");
        for (; j < WIDTH; ++j) check(!b.digit[j], "large product overflow");
    }
    return z;
}

static int compare(Number a, Number b)
{
    unsigned i;
    for (i = WIDTH; i; --i) {
        D x = a.digit[i-1u], y = b.digit[i-1u];
        if (x != y) return x < y ? -1 : 1;
    }
    return 0;
}

static Number decimal(void)
{
    char buffer[WIDTH * 6u];
    Number a = {{0}};
    unsigned n = 0, i;
    int c = start();
    while (c >= '0' && c <= '9') {
        check(n != sizeof buffer, "large integer too long");
        buffer[n++] = (char)c;
        c = getchar();
    }
    check(n && (n == 1 || buffer[0] != '0'), "invalid decimal");
    check(space(c) || c == EOF, "invalid decimal separator");
    for (i = 0; i < n; ++i) {
        unsigned j = (n - 1u - i) / 6u;
        a.digit[j] = a.digit[j] * 10u + (D)(buffer[i] - '0');
    }
    return a;
}

static void equal(Number a, const char *why)
{
    check(compare(a, decimal()) == 0, why);
}

static void expected(U a, const char *why)
{
    check(a == value(UINT64_MAX), why);
}

/* Pascal recurrence, independent of any multiplicative binomial formula.
 * The scale is (10^6)^50. Every operation in the ledger is exact. */
static Number rate(unsigned n, unsigned d)
{
    Number col[SCALE + 1u] = {{{0}}};
    unsigned i, k, t = (d + 1u) / 2u;
    check(t && t <= n && t <= SCALE, "invalid threshold");
    col[0] = whole(1);
    for (i = 1; i <= n; ++i) {
        for (k = i < t ? i : t; k; --k) col[k] = sum(col[k], col[k-1u]);
    }
    return shifted(col[t], SCALE - t);
}

/* Bracket the minimum odd patch distance. All three comparisons use
 * exactly the same data width, factory demand and protected period. */
static int matched(Job a, unsigned patch, Number u, Number v)
{
    U blocks = ceiling(a.held,a.k) + a.streams * ceiling(21u,a.k);
    U ref = a.held + 21u * a.streams;
    Number left = product(v,whole(patch)), right = product(u,whole(a.d));
    return compare(product(v,whole(a.k)),u) <= 0 &&
           compare(left,right) <= 0 &&
           compare(product(left,whole(ref)),product(right,whole(blocks))) <= 0;
}

static unsigned baseline(Job j, Number u, Number *v)
{
    unsigned d;
    for (d = 3; d <= 95u; d += 2u) {
        *v = rate(d * d,d);
        if (matched(j,d,u,*v)) return d;
    }
    check(0, "no acceptable reference patch");
    return 0;
}

static void distillation(void)
{
    unsigned pattern, triples = 0;
    for (pattern = 1; pattern < 32768u; ++pattern) {
        unsigned q, parity = 0, weight = 0;
        for (q = 0; q < 15u; ++q) if ((pattern >> q) & 1u) {
            parity ^= q + 1u;
            ++weight;
        }
        check(parity || weight >= 3u, "undetected small input pattern");
        if (!parity && weight == 3u) ++triples;
    }
    check(triples == 35u, "bad distillation spectrum");
    check(455u * RADIX * RADIX + 50625u * (RADIX-15u) <=
          456u * RADIX * (RADIX-15u), "four-attempt failure budget");
}

static Job workload(void)
{
    Job j;
    U uses, t, g, startup;
    label("BLOCK");
    j.n = small(LIMIT);
    j.k = small(j.n);
    j.d = small(95u);
    j.r = small(ROWS);
    check(j.k && j.d >= 2u && j.d <= j.n && j.r >= j.n-j.k, "bad code parameters");
    label("WORK");
    j.held = small(1000000u);
    uses = value(10000000u);
    t = value(UINT64_C(10000000000));
    g = value(UINT64_C(10000000000));
    startup = value(10000000u);
    j.streams = small(16);
    check(uses && t && g && j.held && j.streams, "empty workload");
    j.demand = plus(times(t,uses),startup);
    j.work = plus(times(g,uses),startup);
    label("SUPPLY");
    expected(times(uses,t), "repeated state count");
    expected(j.demand, "total state count");
    expected(j.work, "total operation count");
    return j;
}

static Cost estimate(Job j, Number unit)
{
    Cost c;
    U f = j.streams, body = plus(times(4u,j.work),j.demand);
    U batches = ceiling(j.demand,f), factory = times(64u,batches);
    U block = j.n + j.r, bus = j.n * (f + 1u);
    Number mem, move, magic;
    c.blocks = ceiling(j.held,j.k);
    c.extra = ceiling(21u,j.k);
    c.units = c.blocks + f * c.extra;
    c.area = plus(times(block,c.units),bus);
    c.time = times(3u * j.d,plus(body,factory));
    c.routes = times(2u * j.d,plus(body,times(factory,f)));
    c.volume = product(whole(c.area),whole(c.time));
    c.memory = product(whole(c.units),whole(c.time));
    mem = product(c.memory,unit);
    move = product(whole(c.routes),unit);
    magic = product(whole(j.demand),shifted(whole(456),SCALE - 3u));
    c.total = sum(sum(mem,move),magic);
    expected(c.blocks, "block count");
    expected(c.extra, "factory block count");
    expected(c.units, "protected units");
    expected(times(block,c.extra), "factory area");
    expected(bus, "bus area");
    expected(c.area, "physical qubits");
    expected(c.time, "runtime");
    equal(c.volume, "spacetime");
    equal(c.memory, "memory exposures");
    expected(c.routes, "route exposures");
    equal(mem, "memory budget");
    equal(move, "endpoint budget");
    equal(magic, "injection budget");
    equal(c.total, "total budget");
    check(compare(c.total,shifted(whole(10000u),SCALE - 1u)) <= 0, "target exceeded");
    return c;
}

static void ratio(Number candidate, Number reference)
{
    Number p = decimal();
    Number q = decimal();
    check(compare(q,whole(0)) > 0, "zero ratio denominator");
    check(!compare(product(candidate,p),product(reference,q)), "compression ratio");
}

static void resources(Job a)
{
    Job b = a;
    Cost x, y;
    Number u = rate(a.n,a.d), v;
    unsigned d = baseline(a,u,&v);
    label("PATCH");
    expected(d, "patch distance");
    equal(u, "block risk");
    equal(v, "patch risk");
    b.d = d;
    b.k = 1u;
    b.n = d*d;
    b.r = b.n - 1u;
    label("DEVICE");
    x = estimate(a,u);
    label("REFERENCE");
    y = estimate(b,v);
    label("RATIOS");
    ratio(whole(x.area),whole(y.area));
    ratio(x.volume,y.volume);
}

/* Each row carries an incidence list. The atom 2q is X on site q,
 * and 2q+1 is Z. Zero is reserved for an unscheduled occurrence.
 * A missing atom has value 255. */
typedef struct {
    unsigned width, phase, enabled, order, atom[DEGREE];
    unsigned char at[PORTS];
} Row;

typedef struct {
    unsigned general, depth, active, gates, pairs, other, split;
    unsigned per[DEPTH], adjacent[DEPTH][DEPTH], histogram[DEPTH*DEPTH*DEPTH*DEPTH];
    unsigned patterns, links, weights[DEGREE+1u];
    D data[LIMIT], controls[ROWS];
    Row row[ROWS];
} Plan;

typedef struct {
    unsigned count, on[16], off[16];
} Windows;

#define MAXQ 8192u
#define LINE 262144u
typedef struct {
    unsigned used[MAXQ], tip, layer, det, obs, pairs, step, bank, seen[2];
    unsigned who[LIMIT], bit[LIMIT], turn[MAXQ], extent, first[ROWS];
    unsigned count[ROWS], path[ROWS][3u*DEGREE], length[ROWS];
} Trace;

typedef struct {
    Plan plan;
    U basis[PORTS][WORDS];
    unsigned minima[STATES], queue[STATES];
    Windows flags[DEGREE+1u];
    Trace tr;
    char line[LINE];
} Workspace;

static unsigned insert_row(Workspace *ctx,const Row *r, unsigned n)
{
    U x[WORDS] = {0};
    unsigned i, j;
    for (i = 0; i < r->width; ++i) {
        unsigned a = r->atom[i];
        x[a/64u] ^= UINT64_C(1) << (a % 64u);
    }
    for (i = 0; i < 2u*n; ++i) {
        U b = UINT64_C(1) << (i % 64u);
        if (!(x[i/64u] & b)) continue;
        if (!(ctx->basis[i][i/64u] & b)) {
            memcpy(ctx->basis[i],x,sizeof x);
            return 1;
        }
        for (j = i/64u; j < WORDS; ++j) x[j] ^= ctx->basis[i][j];
    }
    return 0;
}

static void independence(Workspace *ctx,Job a, int only_active)
{
    unsigned i, rank = 0;
    memset(ctx->basis,0,sizeof ctx->basis);
    for (i = 0; i < a.r; ++i) {
        Row *r = &ctx->plan.row[i];
        if (!only_active || r->enabled) rank += insert_row(ctx,r,a.n);
    }
    check(rank == a.n - a.k, "wrong generator rank");
}

static void book(Workspace *ctx,unsigned j, unsigned atom, unsigned when)
{
    unsigned q = atom/2u;
    D b = UINT32_C(1) << (when-1u);
    check(!(ctx->plan.data[q] & b), "data port collision");
    check(!(ctx->plan.controls[j] & b), "control port collision");
    ctx->plan.data[q] |= b;
    ctx->plan.controls[j] |= b;
    ++ctx->plan.per[when-1u];
    ++ctx->plan.gates;
}

static void read_row(Workspace *ctx,Job job, unsigned j)
{
    Row *r = &ctx->plan.row[j];
    unsigned i, phase = 0, used = 0;
    label("ROW");
    expected(j, "row index");
    r->phase = small(3);
    r->width = small(DEGREE);
    check(r->width > 0, "empty check");
    memset(r->at,255,sizeof r->at);
    for (i = 0; i < r->width; ++i) {
        unsigned a = small(2u*job.n - 1u);
        unsigned when = small(ctx->plan.depth);
        check(r->at[a] == 255u, "duplicate Pauli component");
        if (i) check(r->atom[i-1u] < a, "unsorted components");
        if (!ctx->plan.general && i) check((a & 1u) == (r->atom[0] & 1u), "mixed CSS row");
        if (when) {
            unsigned twin = r->at[a ^ 1u];
            book(ctx,j,a,when);
            ++used;
            if (twin != 255u) {
                phase += twin < when ? 3u : 1u;
                ++ctx->plan.split;
            }
        }
        r->atom[i] = a;
        r->at[a] = (unsigned char)when;
    }
    check(used == 0 || used == r->width, "partial check");
    if (ctx->plan.depth && !ctx->plan.general) check(used != 0, "missing CSS row");
    check(phase % 4u == r->phase, "control phase");
    r->enabled = used != 0;
    if (used) {
        r->order = ctx->plan.active++;
        ctx->plan.weights[r->width] = 1u;
    }
}

static void adjacency(Workspace *ctx,D slots)
{
    unsigned t, last = DEPTH;
    for (t = 0; t < ctx->plan.depth; ++t) if (slots & (UINT32_C(1) << t)) {
        if (last != DEPTH) {
            if (!ctx->plan.adjacent[last][t]++) ++ctx->plan.links;
        }
        last = t;
    }
}

static unsigned key4(unsigned a, unsigned b, unsigned c, unsigned d)
{
    return ((a*DEPTH + b)*DEPTH + c)*DEPTH + d;
}

static void bucket(Workspace *ctx,unsigned a, unsigned b, unsigned c, unsigned d)
{
    unsigned i = key4(a,b,c,d), j = key4(b,a,d,c);
    unsigned k = key4(c,d,a,b), l = key4(d,c,b,a);
    if (j < i) i = j;
    if (k < i) i = k;
    if (l < i) i = l;
    if (!ctx->plan.histogram[i]++) ++ctx->plan.patterns;
    ++ctx->plan.pairs;
}

static void overlap(Workspace *ctx,const Row *p, const Row *q)
{
    unsigned j, x[2] = {0}, y[2] = {0}, count = 0, before = 0;
    for (j = 0; j < p->width; ++j) {
        unsigned a = p->atom[j], t = p->at[a], s = q->at[a ^ 1u];
        if (s == 255u) continue;
        if (count < 2u) {
            x[count] = t;
            y[count] = s;
        }
        ++count;
        if (t < s) ++before;
    }
    check(count % 2u == 0, "anticommuting generators");
    if (!count || !p->enabled || !q->enabled) return;
    check(before % 2u == 0, "odd directed crossing");
    if (count == 2u) bucket(ctx,x[0]-1u,y[0]-1u,x[1]-1u,y[1]-1u);
    else ++ctx->plan.other;
}

static void frequencies(Workspace *ctx)
{
    unsigned i;
    label("PORTS");
    expected(ctx->plan.links, "port histogram size");
    for (i = 0; i < ctx->plan.links; ++i) {
        unsigned a = small(DEPTH-1u);
        unsigned b = small(DEPTH-1u);
        unsigned *v = &ctx->plan.adjacent[a][b];
        check(a < b && *v, "invalid consecutive pair");
        expected(*v, "port multiplicity");
        *v = 0;
    }
    label("ORDERS");
    expected(ctx->plan.patterns, "crossing histogram size");
    for (i = 0; i < ctx->plan.patterns; ++i) {
        unsigned a = small(DEPTH-1u);
        unsigned b = small(DEPTH-1u);
        unsigned c = small(DEPTH-1u);
        unsigned d = small(DEPTH-1u);
        unsigned *v = &ctx->plan.histogram[key4(a,b,c,d)];
        check(a < b && c < d && *v, "invalid oriented pair");
        expected(*v, "crossing multiplicity");
        *v = 0;
    }
}

static void schedule(Workspace *ctx,Job a)
{
    unsigned i, j;
    label("SCHEDULE");
    ctx->plan.general = small(1u);
    ctx->plan.depth = small(DEPTH);
    check((a.n <= 300u) == (ctx->plan.depth > 0u), "missing or ineligible schedule");
    for (i = 0; i < a.r; ++i) read_row(ctx,a,i);
    independence(ctx,a,0);
    if (ctx->plan.depth) independence(ctx,a,1);
    for (i = 0; i < ctx->plan.depth; ++i) check(ctx->plan.per[i] != 0u, "empty interaction layer");
    for (i = 0; i < a.n; ++i) adjacency(ctx,ctx->plan.data[i]);
    for (i = 0; i < a.r; ++i) {
        adjacency(ctx,ctx->plan.controls[i]);
        for (j = i+1u; j < a.r; ++j) overlap(ctx,&ctx->plan.row[i],&ctx->plan.row[j]);
    }
    label("COUNTS");
    expected(ctx->plan.active, "active generator count");
    expected(ctx->plan.gates, "interaction count");
    expected(ctx->plan.split, "split Y count");
    expected(ctx->plan.pairs, "paired crossings");
    expected(ctx->plan.other, "larger overlaps");
    frequencies(ctx);
}

/* Exact fault graph for a single CSS check. State coordinates are
 * data parities followed by flag bits. A faulty interaction toggles
 * the current target alone, the remaining suffix, or both. The latter
 * two effects are consecutive suffixes. The graph distance is the
 * local potential. Every quiet state is tested modulo the check. */
static unsigned weight(unsigned x)
{
    unsigned count = 0;
    while (x) { x &= x-1u; ++count; }
    return count;
}

static void quiet(Workspace *ctx,unsigned width, unsigned nf, const unsigned *order, unsigned length)
{
    unsigned n = 1u << (width + nf), choices[64], used = 0;
    unsigned i, j, tail = 0, head = 0, suffix = 0;
    for (i = length; i; --i) {
        unsigned target = 1u << order[i-1u];
        choices[used++] = target;
        suffix ^= target;
        choices[used++] = suffix;
    }
    check(suffix == (1u << width)-1u, "incomplete flag sequence");
    for (i = 0; i < n; ++i) ctx->minima[i] = n;
    ctx->minima[0] = 0;
    ctx->queue[tail++] = 0;
    while (head < tail) {
        unsigned x = ctx->queue[head++];
        for (i = 0; i < used; ++i) {
            unsigned y = x ^ choices[i];
            if (ctx->minima[y] == n) {
                ctx->minima[y] = ctx->minima[x]+1u;
                ctx->queue[tail++] = y;
            }
        }
    }
    check(tail == n, "incomplete fault graph");
    for (i = 0; i < n; ++i) {
        for (j = 0; j < used; ++j)
            check(ctx->minima[i ^ choices[j]] <= ctx->minima[i]+1u, "inconsistent potential");
        if (i < (1u << width)) {
            unsigned w = weight(i);
            check(w <= ctx->minima[i] || width-w <= ctx->minima[i], "silent hook amplification");
        }
    }
}

static void flag_rules(Workspace *ctx)
{
    unsigned i, j, w;
    for (w = 1; w <= DEGREE; ++w) if (ctx->plan.weights[w] && !ctx->plan.general) {
        unsigned order[32], length = 0;
        Windows *v = &ctx->flags[w];
        label("FLAGS");
        expected(w, "flag width");
        v->count = small(15u);
        check(w+v->count <= 16u, "oversize local channel");
        for (j = 0; j < v->count; ++j) {
            v->on[j] = small(w-1u);
            v->off[j] = small(w-1u);
            check(v->on[j] < v->off[j], "inverted flag interval");
        }
        for (i = 0; i < w; ++i) {
            for (j = 0; j < v->count; ++j) if (i == v->off[j]) order[length++] = w+j;
            order[length++] = i;
            for (j = 0; j < v->count; ++j) if (i == v->on[j]) order[length++] = w+j;
        }
        quiet(ctx,w,v->count,order,length);
    }
}

/* Replay the physical port use in the expanded Stim files. Noise
 * instructions on just-used qubits and annotations are separate from
 * physical operations. The independent circuit verifier checks their
 * semantics and the detector error model. */

static void append(Workspace *ctx,unsigned j, unsigned target)
{
    check(ctx->tr.length[j] < 3u*DEGREE, "channel path too long");
    ctx->tr.path[j][ctx->tr.length[j]++] = target;
}

static void css_paths(Workspace *ctx,Job a, unsigned sector)
{
    unsigned j, startq = a.n+a.r;
    for (j = 0; j < a.r; ++j) {
        Row *r = &ctx->plan.row[j];
        Windows *v = &ctx->flags[(r->atom[0] & 1u) == sector ? 0u : r->width];
        unsigned z, u, t, i = 0;
        for (t = 1; t <= ctx->plan.depth; ++t) {
            for (u = 0; u < r->width; ++u) if (r->at[r->atom[u]] == t) {
                for (z = 0; z < v->count; ++z) if (v->off[z] == i) append(ctx,j,startq+z);
                append(ctx,j,r->atom[u]/2u);
                for (z = 0; z < v->count; ++z) if (v->on[z] == i) append(ctx,j,startq+z);
                ++i;
            }
        }
        check(i == r->width, "incomplete channel");
        startq += v->count;
    }
    check(startq == ctx->tr.extent, "wrong CSS ancilla count");
}

static void touch(Workspace *ctx,unsigned q)
{
    check(q < ctx->tr.extent, "physical index out of bounds");
    check(ctx->tr.used[q] != ctx->tr.layer, "simultaneous use of physical qubit");
    ctx->tr.used[q] = ctx->tr.layer;
    if (q+1u > ctx->tr.tip) ctx->tr.tip = q+1u;
}

static void coupling(Workspace *ctx,Job j, unsigned x, unsigned y, unsigned z)
{
    unsigned other, anc;
    check(x >= j.n || y >= j.n, "two data sites coupled");
    if (ctx->plan.general) {
        if (x >= j.n && y >= j.n) return;
        check(x >= j.n && y < j.n, "reversed control");
        anc = x;
        other = y;
    } else {
        unsigned row, target, k;
        check(!z, "unexpected CSS operation");
        if (x >= j.n && x < j.n+j.r) {
            anc = x;
            other = y;
        } else {
            anc = y;
            other = x;
            z = 1u;
        }
        check(anc >= j.n && anc < j.n+j.r, "missing check ancilla");
        row = anc-j.n;
        check((ctx->plan.row[row].atom[0] & 1u) == z, "reversed CSS operation");
        k = ctx->tr.count[row]++;
        target = ctx->tr.path[row][k % ctx->tr.length[row]];
        check(other == target, "data or flag path mismatch");
        if (other >= j.n) return;
    }
    check(ctx->tr.pairs < j.n, "too many two-qubit data gates");
    ctx->tr.who[ctx->tr.pairs] = anc;
    ctx->tr.bit[ctx->tr.pairs++] = 2u*other+z;
}

static int matches(Workspace *ctx,unsigned offset)
{
    unsigned i;
    if (ctx->tr.pairs != ctx->plan.per[ctx->tr.step]) return 0;
    for (i = 0; i < ctx->tr.pairs; ++i) {
        unsigned q = ctx->tr.who[i], row;
        if (q < offset || q-offset >= ctx->plan.active) return 0;
        row = ctx->tr.first[q-offset];
        if (ctx->plan.row[row].at[ctx->tr.bit[i]] != ctx->tr.step+1u) return 0;
    }
    return 1;
}

static void finish_layer(Workspace *ctx,Job j)
{
    unsigned second = ctx->tr.extent - ctx->plan.active;
    if (!ctx->tr.pairs) return;
    if (!ctx->tr.step) {
        if (matches(ctx,j.n)) ctx->tr.bank = 0;
        else if (ctx->plan.general && second >= j.n+ctx->plan.active && matches(ctx,second)) ctx->tr.bank = 1;
        else {
            check(ctx->plan.general != 0u, "unexpected data layer");
            ctx->tr.pairs = 0;
            return;
        }
    }
    check(matches(ctx,ctx->tr.bank ? second : j.n), "syndrome interaction order");
    ++ctx->tr.step;
    if (ctx->tr.step == ctx->plan.depth) {
        ++ctx->tr.seen[ctx->tr.bank];
        ctx->tr.step = 0;
    }
    ctx->tr.pairs = 0;
}

static int skip(const char *s)
{
    return !strcmp(s,"DEPOLARIZE1") || !strcmp(s,"DEPOLARIZE2") ||
           !strcmp(s,"X_ERROR") || !strcmp(s,"Z_ERROR");
}

static void physical_line(Workspace *ctx,Job a, char *op, char *args)
{
    unsigned cx = (unsigned)!strcmp(op,"CX"), cz = (unsigned)!strcmp(op,"CZ");
    unsigned phase = !strcmp(op,"S") ? 1u : !strcmp(op,"S_DAG") ? 3u : !strcmp(op,"Z") ? 2u : 0u;
    unsigned count = 0, prev = 0;
    char *t;
    check(cx || cz || phase || !strcmp(op,"R") || !strcmp(op,"RX") ||
          !strcmp(op,"M") || !strcmp(op,"MX"), "unknown physical operation");
    for (t = strtok(args," \t\r\n"); t; t = strtok(NULL," \t\r\n")) {
        unsigned q = 0;
        for (; *t; ++t) {
            check(*t >= '0' && *t <= '9' && q < MAXQ, "bad physical site");
            q = q*10u+(unsigned)(*t-'0');
        }
        touch(ctx,q);
        if (phase) {
            check(ctx->plan.general && q >= a.n, "phase gate outside a control");
            ctx->tr.turn[q] += phase;
        }
        if (cx || cz) {
            if (count % 2u) coupling(ctx,a,prev,q,cz);
            prev = q;
        }
        ++count;
    }
    check(count && (!(cx || cz) || count % 2u == 0), "invalid arity");
}

static void process(Workspace *ctx,Job a, char *s)
{
    char *p = s, *arg;
    while (*p && !space(*p)) ++p;
    check(p > s, "blank circuit line");
    arg = *p ? p+1 : p;
    *p = '\0';
    p = strchr(s,'(');
    if (p) *p = '\0';
    if (!strcmp(s,"TICK")) {
        finish_layer(ctx,a);
        ++ctx->tr.layer;
    } else if (!strcmp(s,"DETECTOR")) ++ctx->tr.det;
    else if (!strcmp(s,"OBSERVABLE_INCLUDE")) ++ctx->tr.obs;
    else if (!skip(s)) physical_line(ctx,a,s,arg);
}

static void check_trace(Workspace *ctx,Job a)
{
    unsigned i;
    check(ctx->tr.tip == ctx->tr.extent && ctx->tr.obs == a.k, "observables or qubit count");
    check(!ctx->tr.step && ctx->tr.seen[0]+ctx->tr.seen[1] == a.d + 2u*ctx->plan.general, "extraction count");
    for (i = 0; i < a.r; ++i) {
        Row *r = &ctx->plan.row[i];
        if (!ctx->plan.general) {
            check(ctx->tr.count[i] == ctx->tr.length[i]*a.d, "CSS channel length");
        } else if (r->enabled) {
            unsigned q = a.n+r->order;
            check(ctx->tr.turn[q] == ctx->tr.seen[0]*r->phase, "first control phase count");
            ctx->tr.turn[q] = 0;
            if (ctx->tr.seen[1]) {
                q = ctx->tr.extent-ctx->plan.active+r->order;
                check(ctx->tr.turn[q] == ctx->tr.seen[1]*r->phase, "second control phase count");
                ctx->tr.turn[q] = 0;
            }
        }
    }
    for (i = 0; i < ctx->tr.extent; ++i) check(!ctx->tr.turn[i], "extra phase rotation");
}

static void replay(Workspace *ctx,Job a, const char *path, unsigned sector)
{
    FILE *f;
    unsigned i;
    size_t bytes = 0;
    memset(&ctx->tr,0,sizeof ctx->tr);
    ctx->tr.layer = 1;
    ctx->tr.extent = small(MAXQ);
    check(ctx->tr.extent >= a.n+ctx->plan.active, "undersized trace");
    if (!ctx->plan.general) css_paths(ctx,a,sector);
    for (i = 0; i < a.r; ++i) if (ctx->plan.row[i].enabled) ctx->tr.first[ctx->plan.row[i].order] = i;
    f = fopen(path,"rb");
    check(f != NULL, "missing circuit file");
    while (fgets(ctx->line,(int)sizeof ctx->line,f)) {
        size_t n = strlen(ctx->line);
        bytes += n;
        check(n && ctx->line[n-1u] == '\n' && bytes <= 12000000u, "circuit format or size");
        process(ctx,a,ctx->line);
    }
    check(!ferror(f), "trace read error");
    check(fclose(f) == 0, "trace close failed");
    finish_layer(ctx,a);
    check_trace(ctx,a);
    expected(ctx->tr.layer, "physical layer count");
    expected(ctx->tr.det, "detector count");
    expected((U)bytes, "circuit byte count");
}

int main(int argc, char **argv)
{
    Job j;
    Workspace *ctx = calloc(1,sizeof *ctx);
    check(ctx != NULL, "workspace allocation");
    label("FTQC1");
    distillation();
    j = workload();
    resources(j);
    schedule(ctx,j);
    flag_rules(ctx);
    if (ctx->plan.depth) {
        check(argc == 3, "two memory files required");
        label("TRACE_X");
        replay(ctx,j,argv[1],0u);
        label("TRACE_Z");
        replay(ctx,j,argv[2],1u);
    } else check(argc == 1, "unexpected trace files");
    label("END");
    check(start() == EOF && !ferror(stdin), "trailing worksheet input");
    printf("PASS n=%u k=%u assumed_d=%u layers=%u gates=%u crossings=%u split=%u\n",
           j.n,j.k,j.d,ctx->plan.depth,ctx->plan.gates,ctx->plan.pairs,ctx->plan.split);
    free(ctx);
    return EXIT_SUCCESS;
}
