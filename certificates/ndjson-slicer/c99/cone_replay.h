/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
 * https://copull.ai | https://github.com/copull-ai/proofs
 *
 * Shared by both C99 readers after their table, selection and row types.
 * Both issue the same ordered edge, row and end events to the Lean code.
 */
#ifndef COPULL_CONE_REPLAY_H
#define COPULL_CONE_REPLAY_H

/* Map a dense ID back to its physical ordinal in the output, excluding
 * the header. Non-expression rows are sparse in these exports. For each
 * such row record the number of earlier expressions. Then the physical
 * ordinal of expression j equals j plus the count of gaps at or before j.
 * A sample every 64 expressions bounds the usual search to one block. */
typedef struct {
    U32 *named[2], *gaps, *sample;
    U32 count;
    Byte *owners;
} Positions;

typedef struct {
    const Selection *sel;
    Positions pos;
    Text line;
    Sha hash;
    U64 word, cursor, links, implicit, stubs, thms, axioms, owners;
    U32 seen[4];
    int canonical, emit;
} Replay;

static void start_positions(Replay *w)
{
    const Selection *s = w->sel;
    unsigned k;
    for (k = 0; k < 2; ++k) {
        w->seen[k] = 1;
        w->pos.named[k] = zeros(s->rank[k].total,sizeof(U32));
    }
    w->pos.gaps = zeros((size_t)(s->rows-s->rank[EXPR].total),sizeof(U32));
    w->pos.sample = zeros(s->rank[EXPR].total/64u+1u,sizeof(U32));
    w->pos.owners = zeros(s->rank[NAME].size,1);
}

static U32 position(const Replay *w, enum Space k, U32 j)
{
    const Positions *p = &w->pos;
    U32 lo, hi;
    if (k > EXPR || j >= w->seen[k]) fail("unknown projected record");
    if (k != EXPR) return p->named[k][j];
    lo = p->sample[j >> 6];
    hi = ((j >> 6)+1u)*64u < w->seen[EXPR] ? p->sample[(j >> 6)+1u] : p->count;
    if (lo == hi || p->gaps[lo] > j) return j+lo;
    while (lo < hi) {
        U32 mid = lo + (hi-lo)/2u;
        if (p->gaps[mid] <= j) lo = mid+1u;
        else hi = mid;
    }
    return j+lo;
}

static void remember(Replay *w, enum Space k, U32 at)
{
    Positions *p = &w->pos;
    if (at >= w->sel->rank[k].total) fail("ordinal past selection");
    if (k == EXPR) {
        if (!(at & 63u)) p->sample[at >> 6] = p->count;
    } else {
        if (p->count >= w->sel->rows-w->sel->rank[EXPR].total) fail("extra gap");
        p->gaps[p->count++] = w->seen[EXPR];
        if (k < EXPR) p->named[k][at] = (U32)w->cursor;
    }
}

static void validate_names(Replay *w, const Row *r, int kept)
{
    size_t i;
    for (i = 0; i < r->n; ++i) {
        const Ref *x = &r->v[i];
        if (x->role == MEMBER || x->role == OWNER) {
            Byte *b;
            if (x->id >= w->sel->rank[NAME].size) bad_row(r,"unknown binding");
            b = w->pos.owners+x->id;
            if (x->role == MEMBER) {
                if ((*b & 1u) != 0u) bad_row(r,"repeated binding");
                *b |= (Byte)(kept ? 3u : 1u);
            } else {
                *b |= (Byte)(kept ? 12u : 8u);
                if (kept) ++w->owners;
            }
        }
    }
}

static void visit_edge(Replay *w, const Row *r, const Ref *x)
{
    const Selection *s = w->sel;
    enum Space k = ref_space(x->role);
    const Rank *table = &s->rank[k];
    U32 id = x->id, rank = prefix(table,id);
    U64 mark = (U64)selected(table,id);
    if (!earlier(mark,rank,w->seen[k])) bad_row(r,"missing or unordered address");
    if (k < EXPR && !id) {
        ++w->implicit;
        return;
    }
    w->word = l_ConeReplay_exportConeStepKernel(w->word,mark,2,position(w,k,rank),
                                                w->cursor,s->rows,w->seen[EXPR]);
    if (!w->word) bad_row(r,"global edge rejected");
    ++w->links;
}

/* This is the events traversal of the Lean proof. Check all retained
 * prerequisites before their source and issue a row event even on a skip.
 * The physical ordinal is independently reconstructed from table ranks. */
static void replay_row(Replay *w, const Row *r, const Counts *c)
{
    enum Space k = r->space;
    const Selection *s = w->sel;
    const Rank *table = &s->rank[k];
    U32 id = c->used[k]-1u, at = prefix(table,id);
    int kept = selected(table,id);
    U64 ordinal = (U64)w->seen[0]+w->seen[1]+w->seen[2]+w->seen[3]+at-w->seen[k]-2u;
    size_t i;
    validate_names(w,r,kept);
    if (kept) {
        for (i = 0; i < r->n; ++i) {
            const Ref *x = &r->v[i];
            if (x->role >= NID) continue;
            if (r->kind == THM && stub_at(s,r->line) && x->role == VALUE_REF) continue;
            visit_edge(w,r,x);
        }
    }
    w->word = l_ConeReplay_exportConeStepKernel(w->word,(U64)kept,(U64)(k == EXPR),
                                                ordinal,w->cursor,s->rows,w->seen[EXPR]);
    if (!w->word || at != w->seen[k]) bad_row(r,"row or rank rejected");
    if (!kept) return;
    remember(w,k,at);
    ++w->seen[k];
    ++w->cursor;
    if ((U32)w->word != w->cursor || (w->word >> 32) != (U64)w->seen[EXPR]+1u)
        bad_row(r,"readback mismatch");
}

static void visit(void *ctx, const Row *r, const Counts *c)
{
    Replay *w = ctx;
    if (r->space != HEADER) {
        U64 prior = w->cursor;
        replay_row(w,r,c);
        if (w->cursor == prior) return;
    }
    if (r->kind == THM) {
        if (stub_at(w->sel,r->line)) ++w->stubs;
        else ++w->thms;
    } else if (r->kind == AXIOM) ++w->axioms;
    render(&w->line,r,w->sel,w->canonical);
    if (w->emit) write_all(stdout,w->line.buf,w->line.len);
    sha_update(&w->hash,w->line.buf,w->line.len);
}

static void finish(Replay *w, const Counts *c)
{
    const Selection *s = w->sel;
    char raw[65];
    U32 i;
    unsigned k;
    sha_hex(&c->hash,raw);
    if (strcmp(s->source,raw)) fail("source digest differs from plan");
    for (k = 0; k < 4; ++k) {
        if (c->used[k] != s->rank[k].size || w->seen[k] != s->rank[k].total)
            fail("incomplete table");
    }
    for (i = 1; i < c->used[NAME]; ++i) {
        unsigned b = w->pos.owners[i];
        if ((b & 8u) && !(b & 1u)) fail("owner not declared in source");
        if ((b & 4u) && !(b & 2u)) fail("owner omitted by plan");
    }
    w->word = l_ConeReplay_exportConeStepKernel(w->word,1,3,s->rank[EXPR].total,
                                                w->cursor,s->rows,w->seen[EXPR]);
    if (!w->word || (U32)w->word != s->rows ||
        (w->word >> 32) != (U64)s->rank[EXPR].total+1u) fail("final check failed");
    if (w->emit && fflush(stdout)) fail("output flush failed");
}

#endif
