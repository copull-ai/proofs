/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "cut.h"
#include <string.h>

extern uint16_t epfl_voter_pin(unsigned cell, unsigned pin);
extern uint64_t epfl_majority(uint64_t a, uint64_t b, uint64_t c);

enum { FIRST = PEOPLE + 1, COUNT = 2964, END = FIRST + COUNT };

static unsigned value(const Signal *s, unsigned row)
{
    return (unsigned)((s->table >> row) & 1u);
}

static unsigned sum3(unsigned row)
{
    return (row & 1u) + ((row >> 1) & 1u) + (row >> 2);
}

static void pins(const Network *n, unsigned id)
{
    const Signal *s = &n->s[id];
    unsigned p, row, phase = 0;
    char name[32];
    (void)snprintf(name,sizeof(name),"n%u",id);
    require(!strcmp(s->name,name) && s->count == 3 && s->live, "cell identity");
    for (p = 0; p < 3; ++p) {
        unsigned code = epfl_voter_pin(id-FIRST,p);
        unsigned wire = code >> 1;
        if (wire >= PEOPLE) ++wire;
        require(wire < id && s->pin[p] == wire, "C wiring");
        phase |= (code & 1u) << p;
    }
    for (row = 0; row < 8; ++row) {
        unsigned x = row ^ phase;
        unsigned expected = (unsigned)(sum3(x) >= 2u);
        require(value(s,row) == expected &&
                epfl_majority(x & 1u,(x >> 1) & 1u,x >> 2) == expected, "majority row");
    }
}

static void consume(const Signal *s, unsigned char current[END])
{
    unsigned i;
    for (i = 0; i < 3; ++i) {
        unsigned w = s->pin[i];
        require(w < END && current[w] == 1, "input multiplicity");
        current[w] = 0;
    }
}

static void conservation(const Network *n, unsigned id)
{
    const Signal *a = &n->s[id], *b = &n->s[id+1u], *r = &n->s[id+2u];
    unsigned p, row;
    for (p = 0; p < 3; ++p) require(a->pin[p] == b->pin[p], "shared inputs");
    require(r->pin[0] == a->pin[0] && r->pin[1] == id && r->pin[2] == id+1u,
            "local inputs");
    for (row = 0; row < 8; ++row) {
        unsigned carry = value(a,row);
        unsigned address = (row & 1u) + 2u*carry + 4u*value(b,row);
        require(sum3(row) == 2u*carry + value(r,address), "conservation");
    }
}

void schedule_check(const Network *n)
{
    static const unsigned tail[] = {2499,3247,3620,3804,3895,3938,3957,3964,3965};
    static const unsigned round_up[] = {1,1,0,1,0,0,0,0,0};
    unsigned char current[END] = {0};
    unsigned id, i, threshold = 501u;
    const Signal *y;
    require(n->ni == PEOPLE && n->no == 1 && n->po[0] == PEOPLE && n->used == COUNT+1 &&
            n->n == END && n->size == COUNT && n->depth == 25, "network metrics");
    for (i = 0; i < PEOPLE; ++i) {
        require(n->pi[i] == i, "input position");
        current[i] = 1;
    }
    for (id = FIRST; id < END; ++id) pins(n,id);
    id = FIRST;
    for (i = 0; i < sizeof(tail)/sizeof(tail[0]); ++i) {
        unsigned char next[END] = {0};
        unsigned j, row, up = round_up[i];
        const Signal *last = &n->s[tail[i]];
        require(threshold % 2u == up && tail[i] < END, "threshold parity");
        for (; id < tail[i]; id += 3u) {
            require(id + 2u < tail[i], "group boundary");
            consume(&n->s[id],current);
            conservation(n,id);
            next[id] = 1;
            current[id+2u] = 1;
        }
        require(id == tail[i], "group end");
        consume(last,current);
        for (j = 0; j < END; ++j) require(!current[j], "unconsumed input");
        for (row = 0; row < 8; ++row)
            require((sum3(row) + up)/2u == value(last,row) + up*(row & 1u), "rounding");
        if (up) {
            require(!next[last->pin[0]], "repeated output");
            next[last->pin[0]] = 1;
        }
        next[id++] = 1;
        for (j = 0; j < END; ++j) current[j] = next[j];
        threshold = (threshold + up)/2u;
    }
    require(id == END && threshold == 1u && current[END-1u], "terminal sum");
    y = &n->s[n->po[0]];
    require(y->count == 1 && y->pin[0] == END-1u && y->table == 2u, "output polarity");
    (void)puts("PASS  2964 live MAJ3  8892 pin codes  23712 table rows  9 columns");
}
