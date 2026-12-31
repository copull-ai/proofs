/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
 * https://copull.ai | https://github.com/copull-ai/proofs
 *
 * Check an externally pinned NDP2 plan against all records in one scan.
 * Reuse the wire decoder and query syntax. This checker has no reverse
 * tape and never iterates a closure. Instead, it checks the implication
 * for each edge in parallel for all sixty-four possible lane bits.
 * The opaque name binding relation is resolved separately at EOF.
 *
 * Link this translation unit with export_cone_slicer_kernel.c only.
 * A success establishes inclusion of the roots, closure and coverage.
 * It does not assert minimality or validate a theorem in the export.
 */
#define main ndjson_original_entry
#include "ndjson_cone_slicer.c"
#undef main

enum { STRIDE = 256 };

typedef struct {
    U32 size, runs, current;
    U32 *end, *block;
    U64 *mask;
} Table;

typedef struct {
    Graph graph;
    Table map[4];
    U64 *required;
    Byte *hit;
    U64 uncut, cover, roots, providers;
    U64 residual, edges, references, bindings, stubs, member_edges;
    U64 targets, applications, abstractions, implicit;
    char source[65], body[65];
    int list;
} Audit;

/* First count runs, then fill exact-size arrays. Both passes check the
 * external pin. A changed input cannot overrun the first pass's bounds. */
static void read_table(PlanIO *w, Table *t, U32 skip, U64 active, int fill)
{
    U32 next = skip, run = 0;
    U64 previous = 0;
    if (fill) {
        t->end = zeros(t->runs, sizeof *t->end);
        t->mask = zeros(t->runs, sizeof *t->mask);
    }
    while (next < t->size) {
        U32 len = (U32)get_word(w,4);
        U64 m = get_word(w,8);
        if (!len || len > t->size-next || (m & ~active) || (run && previous == m))
            fail("malformed membership run");
        next += len;
        if (fill) {
            if (run >= t->runs) fail("extra run in second read");
            t->end[run] = next;
            t->mask[run] = m;
        }
        previous = m;
        ++run;
    }
    if (fill && run != t->runs) fail("missing run in second read");
    t->runs = run;
}

static void index_blocks(Table *t)
{
    U32 i, k = 0, count = t->size/STRIDE + (U32)(t->size%STRIDE != 0u);
    t->block = zeros((size_t)count+1u, sizeof *t->block);
    for (i = 0; i < count; ++i) {
        while (k < t->runs && t->end[k] <= i*STRIDE) ++k;
        t->block[i] = k;
    }
    t->block[count] = t->runs;
}

/* Return the first run ending strictly after id. At most one run
 * starting in a previous block can intersect the requested block. */
static U64 membership(const Table *t, U32 id)
{
    U32 b = id/STRIDE, lo, hi;
    if (id >= t->size) fail("reference outside the plan");
    lo = t->block[b];
    hi = t->block[b+1u];
    if (lo < t->runs && t->end[lo] > id) return t->mask[lo];
    while (lo < hi) {
        U32 mid = lo + (hi-lo)/2u;
        if (t->end[mid] <= id) lo = mid+1u;
        else hi = mid;
    }
    if (lo >= t->runs || t->end[lo] <= id) fail("missing membership run");
    return t->mask[lo];
}

static void pinned_read(Audit *a, const char *path, const char *pin, int fill)
{
    Query *q = &a->graph.q;
    PlanIO w;
    char magic[4], trailer[64];
    unsigned i;
    U64 n = 0;
    w.f = open_file(path,"rb");
    w.hash = sha_new();
    if (fread(magic,1,4,w.f) != 4 || memcmp(magic,"NDP2",4) ||
        fread(a->source,1,64,w.f) != 64 || strspn(a->source,"0123456789abcdef") != 64)
        fail("invalid plan header");
    sha_update(&w.hash,a->source,64);
    if (get_word(&w,8) != q->active) fail("request lanes differ");
    for (i = 0; i < 64; ++i)
        if (get_word(&w,4) != q->cut[i]) fail("request cut differs");
    for (i = 0; i < 64; ++i)
        if (get_word(&w,4) != q->keep[i]) fail("request lower boundary differs");
    for (i = 0; i < 4; ++i) {
        U32 d = (U32)get_word(&w,4);
        if (!d && i != EXPR) fail("missing required table");
        if (fill && a->map[i].size != d) fail("table size changed");
        a->map[i].size = d;
        n += d-(U32)(i < 2u);
    }
    if (n >= UINT32_MAX-1u) fail("source too large");
    for (i = 0; i < 4; ++i)
        read_table(&w,&a->map[i],(U32)(i < 2u),q->active,fill);
    sha_hex(&w.hash,a->body);
    if (fread(trailer,1,64,w.f) != 64 || memcmp(trailer,a->body,64) ||
        fgetc(w.f) != EOF || strcmp(pin,a->body))
        fail("plan does not match external body digest");
    close_file(w.f);
}

static void prepare(Audit *a, const char *path, const char *request, const char *pin)
{
    Graph *g = &a->graph;
    unsigned i;
    g->q = read_query(request,0);
    if (strlen(pin) != 64) fail("expected an external NDP2 body digest");
    pinned_read(a,path,pin,0);
    pinned_read(a,path,pin,1);
    a->uncut = g->q.active;
    for (i = 0; i < 64; ++i)
        if (g->q.cut[i]) a->uncut &= ~LANE(i);
    a->providers = a->uncut;
    a->cover = g->q.remainder ? (g->q.covered | g->q.remainder) : a->uncut;
    if (!a->cover || (a->cover & ~a->uncut)) fail("no complete cover requested");
    for (i = 0; i < 4; ++i) index_blocks(&a->map[i]);
    g->names_cap = a->map[NAME].size;
    g->decls_cap = a->map[DECL].size;
    g->names = zeros(g->names_cap,sizeof *g->names);
    g->decls = zeros(g->decls_cap,sizeof *g->decls);
    a->required = zeros(g->names_cap,sizeof *a->required);
    a->hit = zeros(g->q.nr,sizeof *a->hit);
}

static U64 next_mask(Table *t, U32 id)
{
    if (id >= t->size) fail("more rows than expected");
    while (t->current < t->runs && t->end[t->current] <= id) ++t->current;
    if (t->current >= t->runs) fail("membership stream exhausted");
    return t->mask[t->current];
}

static void check_roots(Audit *a, const Row *r, U32 id, U64 mask)
{
    Graph *g = &a->graph;
    U64 requested;
    size_t i;
    bind_decl(g,r,id);
    requested = g->decls[id].mask;
    if (requested) {
        ++a->targets;
        if (a->list) {
            if (r->kind != THM) bad_row(r,"requested target is not a theorem");
            if (printf("%" PRIu32 "\t%" PRIu64 "\t%" PRIu32 "\t%016" PRIx64 "\n",
                       id+1u,r->line,r->id,mask) < 0) fail("target list write failed");
        }
    }
    for (i = 0; i < g->q.nr; ++i) {
        const Range *b = &g->q.range[i];
        if (b->start <= r->line && r->line <= b->end) {
            requested |= b->mask;
            a->hit[i] = 1;
        }
    }
    if (requested & ~mask) bad_row(r,"requested declaration absent");
    a->roots |= requested;
}

static void check_link(Audit *a, const Row *r, const Ref *x, U64 mask)
{
    enum Space space = ref_space(x->role);
    U64 need = mask;
    if (x->role == VALUE_REF && r->kind == THM) {
        need = proofs_to_keep(&a->graph.q,mask,r->line);
        if (need != mask) {
            if (!(mask & a->uncut)) bad_row(r,"cut has no potential producer");
            a->providers &= mask;
            a->stubs += ones(mask & ~need);
        }
    }
    ++a->edges;
    if (space < EXPR && x->id == 0) {
        ++a->implicit;
        return;
    }
    if (need & ~membership(&a->map[space],x->id))
        bad_row(r,"lane omits a required wire endpoint");
    a->member_edges += ones(need);
    if (x->role == OWNER) {
        a->required[x->id] |= need;
        ++a->references;
    }
}

static void audit_row(void *ctx, const Row *r, const Counts *c)
{
    Audit *a = ctx;
    U32 id;
    U64 mask;
    size_t i;
    if (r->space == HEADER) return;
    id = c->used[r->space]-1u;
    mask = next_mask(&a->map[r->space],id);
    if (!(mask & a->cover)) bad_row(r,"uncovered record");
    if (a->graph.q.remainder && !(mask & a->graph.q.covered)) ++a->residual;
    if (r->space == NAME) bind_name(&a->graph,r);
    if (r->space == DECL) check_roots(a,r,id,mask);
    if (r->kind == APP) ++a->applications;
    if (r->kind == LAMBDA) ++a->abstractions;
    for (i = 0; i < r->n; ++i)
        if (r->v[i].role < NID) check_link(a,r,&r->v[i],mask);
}

/* Owners need not precede their uses. Accumulating the union of all
 * uses per name gives exactly one subset check per referenced name. */
static void finish_audit(Audit *a, const Counts *c)
{
    Graph *g = &a->graph;
    Query *q = &g->q;
    char actual[65];
    size_t i;
    sha_hex(&c->hash,actual);
    if (strcmp(actual,a->source)) fail("source digest differs");
    for (i = 0; i < 4; ++i)
        if (a->map[i].size != c->used[i]) fail("wrong final dimensions");
    if (a->edges != c->edges) fail("wrong edge count");
    for (i = 0; i < 64; ++i)
        if (q->cut[i] > c->line) fail("cut past source");
    for (i = 1; i <= q->tokens; ++i)
        if (q->trie[i].mask && !q->trie[i].resolved) fail("unresolved target");
    for (i = 0; i < q->nr; ++i)
        if (!a->hit[i] || q->range[i].end > c->line) fail("unresolved range");
    if (a->roots != (q->active & ~q->remainder)) fail("unseeded lane");
    for (i = 1; i < g->names_cap; ++i) {
        if (a->required[i]) {
            U32 owner = g->names[i].owner;
            if (owner == NONE) fail("unbound constant name");
            if (a->required[i] & ~membership(&a->map[DECL],owner))
                fail("lane omits a declaration owner");
            ++a->bindings;
        }
    }
    if (a->list && (a->targets != g->named || fflush(stdout)))
        fail("incomplete theorem list");
}

static void ledger(const Audit *a, const Counts *c)
{
    FILE *f = a->list ? stderr : stdout;
    if (fprintf(f,"{\"source_sha256\":\"%s\",\"plan_body_sha256\":\"%s\","
          "\"active\":\"%016" PRIx64 "\",\"cover\":\"%016" PRIx64 "\","
          "\"bytes\":%" PRIu64 ",\"lines\":%" PRIu64 ",\"names\":%" PRIu32
          ",\"levels\":%" PRIu32 ",\"expressions\":%" PRIu32 ",\"declarations\":%" PRIu32
          ",\"applications\":%" PRIu64 ",\"abstractions\":%" PRIu64
          ",\"wire_edges\":%" PRIu64 ",\"implicit\":%" PRIu64
          ",\"required_explicit_lane_edges\":%" PRIu64
          ",\"owner_references\":%" PRIu64 ",\"referenced_bindings\":%" PRIu64
          ",\"target_names\":%" PRIu64 ",\"target_rows\":%" PRIu64
          ",\"residual_seeds\":%" PRIu64 ",\"cut_instances\":%" PRIu64
          ",\"common_uncut_lanes_for_cuts\":\"%016" PRIx64 "\","
          "\"closure\":true,\"covered\":true}\n",
          a->source,a->body,a->graph.q.active,a->cover,c->hash.n,c->line,
          c->used[NAME]-1u,c->used[LEVEL]-1u,c->used[EXPR],c->used[DECL],
          a->applications,a->abstractions,a->edges,a->implicit,a->member_edges,
          a->references,a->bindings,a->graph.named,a->targets,a->residual,
          a->stubs,a->stubs ? a->providers : UINT64_C(0)) < 0 || fflush(f))
        fail("coverage report failed");
}

static void release_audit(Audit *a)
{
    unsigned i;
    for (i = 0; i < 4; ++i) {
        free(a->map[i].end);
        free(a->map[i].mask);
        free(a->map[i].block);
    }
    free(a->graph.names);
    free(a->graph.decls);
    free(a->hit);
    free(a->required);
    free_query(&a->graph.q);
}

int main(int argc, char **argv)
{
    Audit a;
    Counts source;
    if (argc < 4 || argc > 5 || (argc == 5 && strcmp(argv[4],"--theorems")))
        fail("use verify_memberships PLAN REQUESTS BODY_SHA256 [--theorems]");
    memset(&a,0,sizeof a);
    a.list = argc == 5;
    prepare(&a,argv[1],argv[2],argv[3]);
    source = walk(audit_row,&a);
    finish_audit(&a,&source);
    ledger(&a,&source);
    release_audit(&a);
    return 0;
}
