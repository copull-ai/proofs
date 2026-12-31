/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
 * https://copull.ai | https://github.com/copull-ai/proofs
 *
 * Finite checks for the seven-word transition in ExportConeSlicerCore.lean.
 * The oracle decodes the incoming word, uses separate counters and rejects
 * missing vertices explicitly. No part of the production parser is used.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t Word;
extern uint64_t l_ConeReplay_exportConeStepKernel(uint64_t, uint64_t, uint64_t,
                                                 uint64_t, uint64_t, uint64_t, uint64_t);

#define BUDGET UINT64_C(1073741824)
#define START UINT64_C(4294967296)
#define WORD_MAX UINT64_MAX
#define LENGTH(a) (sizeof(a) / sizeof((a)[0]))

typedef struct {
    Word w, mark, kind, dst, src, total, used;
} Input;

typedef struct {
    Word rows, positive, negative, calls, good, bad, covers, closed;
    int vectors;
} Counts;

static void fail(const char *reason)
{
    fprintf(stderr, "certificate failed: %s\n", reason);
    exit(EXIT_FAILURE);
}

static Word pair(Word s, Word e)
{
    return ((e + 1u) << 32) | s;
}

static Word oracle(Input x)
{
    Word p = x.w & UINT32_MAX;
    Word a = x.w >> 32;
    if (a == 0 || a > BUDGET || a - 1u > p) return 0;
    if (p != x.src || a - 1u != x.used || x.total > UINT32_MAX || p > x.total)
        return 0;
    switch (x.kind) {
    case 0:
    case 1:
        if (x.mark > 1 || x.dst != p) return 0;
        if (x.mark) {
            if (p == x.total) return 0;
            ++p;
            if (x.kind && ++a > BUDGET) return 0;
        }
        break;
    case 2:
        if (x.mark != 1 || x.dst >= p || p == x.total) return 0;
        break;
    case 3:
        if (x.mark != 1 || p != x.total || x.dst != a - 1u) return 0;
        break;
    default:
        return 0;
    }
    return (a << 32) | p;
}

static void vector(FILE *file, Input x, Word got)
{
    if (fprintf(file, "%" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
                " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                x.w, x.mark, x.kind, x.dst, x.src, x.total, x.used, got) < 0)
        fail("write error");
}

static Word test(Counts *c, Input x)
{
    Word want = oracle(x);
    Word got = l_ConeReplay_exportConeStepKernel(x.w, x.mark, x.kind, x.dst,
                                                 x.src, x.total, x.used);
    if (want != got) {
        vector(stderr, x, got);
        fail("scalar differs from independent decoding");
    }
    ++c->rows;
    if (got) ++c->positive;
    else ++c->negative;
    if (c->vectors) vector(stdout, x, got);
    return got;
}

/* Each case must fail independently of the model comparison. */
static size_t negatives(Counts *c)
{
    const Word h = pair(2, 1);
    const Word b = BUDGET;
    const Input invalid[] = {
        {0, 1, 0, 0, 0, 1, 0},                 /* absorbing failure */
        {1, 1, 0, 1, 1, 2, 0},                 /* absent high digit */
        {h, 1, 0, 1, 1, 3, 1},                 /* stale cursor */
        {h, 1, 0, 2, 2, 3, 0},                 /* stale expression count */
        {h, 2, 1, 2, 2, 3, 1},                 /* non-bit mark */
        {h, 1, 4, 2, 2, 3, 1},                 /* bad kind */
        {h, 1, 0, 3, 2, 4, 1},                 /* gap */
        {h, 0, 1, 1, 2, 3, 1},                 /* reused ID on a skip */
        {h, 1, 1, 1, 2, 3, 1},                 /* reused ID on a keep */
        {h, 0, 2, 0, 2, 3, 1},                 /* unselected destination */
        {h, 1, 2, 2, 2, 3, 1},                 /* self-loop */
        {h, 1, 2, 3, 2, 4, 1},                 /* future edge */
        {h, 1, 2, 1, 2, 2, 1},                 /* source at limit */
        {h, 1, 2, 0, 2, 1, 1},                 /* source past limit */
        {h, 0, 3, 1, 2, 2, 1},                 /* unmarked end */
        {h, 1, 3, 1, 2, 3, 1},                 /* incomplete stream */
        {h, 1, 3, 2, 2, 2, 1},                 /* false final count */
        {h, 1, 0, 2, 2, 2, 1},                 /* excess row */
        {h, 1, 1, 2, 2, START, 1},             /* total too wide */
        {pair(1,2), 1, 0, 1, 1, 2, 2},         /* impossible prefix */
        {pair(b-1,b-1), 1, 1, b-1,b-1,b,b-1},  /* reaches capacity */
        {pair(b,b), 1, 3, b,b,b,b},             /* already at capacity */
        {START, 1, 2, 0, 0, 1, 0},             /* no earlier row */
        {START, 1, 1, 0, 0, 0, 0},             /* empty projection */
        {h, WORD_MAX, 0, 2, 2, 3, 1},
        {h, 1, WORD_MAX, 1, 2, 3, 1},
        {h, 1, 2, WORD_MAX, 2, 3, 1},
        {h, 1, 2, 0, WORD_MAX, 3, 1},
        {h, 1, 2, 0, 2, WORD_MAX, 1},
        {h, 1, 2, 0, 2, 3, WORD_MAX},
        {WORD_MAX, 1, 2, 0, 2, 3, 1}
    };
    size_t i;
    for (i = 0; i < LENGTH(invalid); ++i) {
        if (test(c, invalid[i]) != 0) fail("negative control accepted");
    }
    return LENGTH(invalid);
}

static void corners(Counts *c)
{
    const Word values[] = {0,1,2,3,4,65534,65535,65536,65537,BUDGET-2,
        BUDGET-1,BUDGET,BUDGET+1,START-2,START-1,START,START+1,
        UINT64_C(9223372036854775807),UINT64_C(9223372036854775808),WORD_MAX};
    size_t i, j;
    for (i = 0; i < LENGTH(values); ++i) {
        Word x = values[i];
        for (j = 0; j < LENGTH(values); ++j) {
            Word y = values[j], s = x & UINT32_MAX, e = y & (BUDGET-1u);
            Word w = pair(s, e);
            test(c, (Input){w,1,0,s,s,UINT32_MAX,e});
            test(c, (Input){w,1,1,s,s,UINT32_MAX,e});
            test(c, (Input){w,1,2,y,s,UINT32_MAX,e});
            test(c, (Input){w,1,3,e,s,s,e});
            test(c, (Input){x,1,0,0,0,y,0});
            test(c, (Input){START,x,y,0,0,1,0});
            test(c, (Input){START,1,2,x,y,1,0});
            test(c, (Input){w,0,1,x,x,UINT32_MAX,y});
        }
    }
    if (test(c, (Input){pair(START-2,BUDGET-2),1,1,START-2,START-2,
                         START-1,BUDGET-2}) != UINT64_C(0x40000000ffffffff))
        fail("largest live state");
}

static void small_words(Counts *c)
{
    Word s, t, e, m, k, d;
    for (t = 0; t <= 6; ++t)
        for (s = 0; s <= 7; ++s)
            for (e = 0; e <= 7; ++e)
                for (m = 0; m <= 2; ++m)
                    for (k = 0; k <= 4; ++k)
                        for (d = 0; d <= 7; ++d)
                            test(c, (Input){pair(s,e),m,k,d,s,t,e});
}

static Word next_word(Word *s)
{
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    return *s;
}

static void wide_words(Counts *c)
{
    Word z = UINT64_C(0x90ae218348218975);
    unsigned i;
    for (i = 0; i < 8192u; ++i) {
        Word r = next_word(&z), s = r & UINT32_MAX;
        Word e = next_word(&z) & (BUDGET-1u);
        Word t = s | (next_word(&z) & UINT32_MAX);
        Word w = pair(s,e);
        test(c, (Input){w,1,0,s,s,t,e});
        test(c, (Input){w,1,1,s,s,t,e});
        test(c, (Input){w,1,2,next_word(&z) & s,s,t,e});
        test(c, (Input){w,1,3,e,s,s,e});
        test(c, (Input){w ^ (UINT64_C(1) << (i & 63u)),1,0,s,s,t,e});
        test(c, (Input){w,1,r,s,s,t,e});
        test(c, (Input){w,1,2,r,s,t,e});
        test(c, (Input){w,r,0,s,s,t,e});
        test(c, (Input){w,1,0,s,r,t,e});
        test(c, (Input){w,1,0,s,s,r,e});
        test(c, (Input){w,1,0,s,s,t,r});
        test(c, (Input){r,1,0,s,s,t,e});
    }
}

static unsigned cardinal(unsigned x)
{
    unsigned v = 0;
    while (x) { x &= x-1u; ++v; }
    return v;
}

/* Compare a scan, a bit count and an inverse lookup at both wire origins. */
static void ordinals(void)
{
    unsigned mask;
    for (mask = 0; mask < 65536u; ++mask) {
        unsigned inverse[17] = {0};
        unsigned cursor = 0, i, j;
        for (i = 0; i < 16u; ++i) {
            unsigned rank = cardinal(mask & ((1u << i)-1u));
            if (rank != cursor) fail("rank");
            if (!(mask & (1u << i))) continue;
            if (rank >= cardinal(mask) || inverse[rank+1u]) fail("collision");
            inverse[++cursor] = i+1u;
        }
        for (j = 0; j < cursor; ++j) {
            unsigned at = inverse[j+1u];
            if (!at || at > 16u || inverse[j] >= at) fail("hole or order");
            if (cardinal(mask & ((1u << (at-1u))-1u)) != j) fail("inverse");
        }
    }
}

enum { N = 6, SETS = 1 << N, GRAPHS = 1 << (N * (N-1) / 2) };
typedef struct {
    unsigned rank[N+1], cost[N+1], bit[N], expr[N];
} Prefix;

static void build_prefix(Prefix *p, unsigned selected, unsigned kinds)
{
    unsigned i;
    for (i = 0; i <= N; ++i) {
        unsigned earlier = (1u << i)-1u;
        p->rank[i] = cardinal(earlier & selected);
        p->cost[i] = cardinal(earlier & selected & kinds);
        if (i == N) break;
        p->bit[i] = (selected >> i) & 1u;
        p->expr[i] = (kinds >> i) & 1u;
    }
}

typedef struct {
    unsigned targets[N], count[N], edge[N][N];
} Graph;

static void decode(Graph *g, unsigned bits)
{
    unsigned i, j;
    for (i = 0; i < N; ++i) {
        unsigned mask = bits & ((1u << i)-1u);
        g->targets[i] = mask;
        g->count[i] = 0;
        for (j = 0; j < i; ++j)
            if ((mask >> j) & 1u) g->edge[i][g->count[i]++] = j;
        bits >>= i;
    }
}

static void replay(Counts *c, const Graph *g, const Prefix *p, unsigned omitted)
{
    unsigned i, j;
    Word state = START;
    Word total = p->rank[N], end = p->cost[N];
    int live = 1;
    for (i = 0; i < N; ++i) {
        if (p->bit[i]) {
            for (j = 0; j < g->count[i]; ++j) {
                unsigned v = g->edge[i][j];
                state = l_ConeReplay_exportConeStepKernel(state, p->bit[v], 2,
                          p->rank[v], p->rank[i], total, p->cost[i]);
                if (!p->bit[v]) live = 0;
                if (state != (live ? pair(p->rank[i],p->cost[i]) : 0))
                    fail("edge or latch");
            }
            c->calls += g->count[i];
        }
        state = l_ConeReplay_exportConeStepKernel(state,p->bit[i],p->expr[i],
                  p->rank[i],p->rank[i],total,p->cost[i]);
        if (state != (live ? pair(p->rank[i+1u],p->cost[i+1u]) : 0))
            fail("row or latch");
    }
    state = l_ConeReplay_exportConeStepKernel(state,1,3,end,total,total,end);
    c->calls += N+1u;
    if (state != (omitted ? 0 : pair(total,end))) fail("downward closure");
    if (state) ++c->good;
    else ++c->bad;
}

static unsigned close_set(const Graph *g, unsigned roots)
{
    unsigned i;
    for (i = N; i > 0; --i) {
        unsigned u = i-1u;
        if (roots & (1u << u)) roots |= g->targets[u];
    }
    return roots;
}

static void exhaustive(Counts *c)
{
    unsigned selected, kinds, bits;
    Prefix p[SETS];
    for (selected = 0; selected < SETS; ++selected) {
        for (kinds = 0; kinds < SETS; ++kinds) build_prefix(&p[kinds],selected,kinds);
        for (bits = 0; bits < GRAPHS; ++bits) {
            Graph g;
            unsigned i, need = 0, cone, rest;
            decode(&g, bits);
            for (i = 0; i < N; ++i) if ((selected >> i) & 1u) need |= g.targets[i];
            cone = close_set(&g, selected);
            rest = close_set(&g, (SETS-1u) ^ cone);
            if ((cone | rest) != SETS-1u || close_set(&g,cone) != cone ||
                close_set(&g,rest) != rest) fail("residual cover");
            ++c->covers;
            if ((cone == selected) != ((need & ~selected) == 0)) fail("path closure");
            if (cone == selected) ++c->closed;
            for (kinds = 0; kinds < SETS; ++kinds)
                replay(c,&g,&p[kinds],need & ~selected);
        }
    }
    if (c->good != c->closed * SETS || c->good+c->bad != c->covers * SETS ||
        c->covers != (Word)GRAPHS * SETS) fail("incomplete enumeration");
}

int main(int argc, char **argv)
{
    Counts c = {0};
    size_t bad;
    if (argc == 2 && strcmp(argv[1],"--vectors") == 0) c.vectors = 1;
    else if (argc != 1) {
        fputs("usage: export_cone_slicer_cert [--vectors]\n",stderr);
        return EXIT_FAILURE;
    }
    bad = negatives(&c);
    corners(&c);
    small_words(&c);
    wide_words(&c);
    if (c.rows != c.positive+c.negative || c.rows != 155296u || bad != 31u)
        fail("corpus size");
    if (!c.vectors) {
        ordinals();
        exhaustive(&c);
        if (printf("{\"vectors\":%" PRIu64 ",\"accepted\":%" PRIu64
                   ",\"rejected\":%" PRIu64 ",\"negative_controls\":%zu,"
                   "\"ordinal_subsets\":65536,\"vertices\":%u,\"graphs\":%u,"
                   "\"covers\":%" PRIu64 ",\"closed\":%" PRIu64
                   ",\"traces\":%" PRIu64 ",\"trace_calls\":%" PRIu64
                   ",\"live\":%" PRIu64 ",\"latched\":%" PRIu64 ",\"ok\":true}\n",
                   c.rows,c.positive,c.negative,bad,(unsigned)N,(unsigned)GRAPHS,
                   c.covers,c.closed,c.good+c.bad,c.calls,c.good,c.bad) < 0)
            fail("write error");
    }
    return fflush(stdout) == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}

