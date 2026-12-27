/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
extern uint16_t epfl_cavlc(uint16_t input);
extern uint8_t epfl_corner(uint8_t input, uint8_t output);
extern uint8_t epfl_helper(uint8_t which, uint8_t local);
#include <stdlib.h>
#include <string.h>

static void original_order(const Network *ref, const Network *net)
{
    unsigned i;
    for (i = 0; i < ref->ni; ++i)
        require(!strcmp(ref->s[ref->pi[i]].name, net->s[net->pi[i]].name), "input order");
    for (i = 0; i < ref->no; ++i)
        require(!strcmp(ref->s[ref->po[i]].name, net->s[net->po[i]].name), "output order");
}

static void check_size(const Network *net, int decoder)
{
    unsigned i;
    require(net->used == net->scheduled && net->size == net->used, "unused or non-LUT nodes");
    require(net->size == (decoder ? 258u : 42u), "candidate size");
    require(net->depth == (decoder ? 2u : 5u), "candidate depth");
    for (i = 0; i < net->scheduled; ++i) {
        const Signal *s = &net->s[net->order[i]];
        unsigned j;
        require(s->count == 6u, "expected six driven pins");
        for (j = 0; j < s->count; ++j) {
            unsigned k;
            for (k = 0; k < 64u; ++k)
                if (((s->table >> k) ^ (s->table >> (k ^ (1u << j)))) & 1u) break;
            require(k != 64u, "fictitious pin");
        }
    }
}

static void bind_decoder(const Network *n)
{
    unsigned i, j, k, ids[2] = {NODES,NODES};
    for (i = 0; i < n->n; ++i) {
        if (!strcmp(n->s[i].name, "left")) ids[0] = i;
        if (!strcmp(n->s[i].name, "right")) ids[1] = i;
    }
    for (k = 0; k < 2; ++k) {
        const Signal *s;
        require(ids[k] < n->n, "helper missing");
        s = &n->s[ids[k]];
        require(!s->output && s->count == 6u, "helper size");
        for (j = 0; j < 6; ++j)
            require(s->pin[j] == n->pi[j < 2 ? j + k * 6u : j], "helper wiring");
        for (i = 0; i < 64; ++i)
            require(((s->table >> i) & 1u) == epfl_helper((uint8_t)k, (uint8_t)i), "helper table");
    }
}

static void exhaustive(const Network *net, int decoder)
{
    unsigned char v[NODES] = {0};
    unsigned x, i;
    for (x = 0; x < (1u << net->ni); ++x) {
        unsigned word = decoder ? 0u : (unsigned)epfl_cavlc((uint16_t)x);
        for (i = 0; i < net->ni; ++i) v[net->pi[i]] = (unsigned char)((x >> i) & 1u);
        evaluate(net, v);
        for (i = 0; i < net->no; ++i) {
            unsigned expected;
            if (decoder) {
                expected = epfl_corner((uint8_t)x, (uint8_t)i);
                require(expected == (unsigned)(x == (i ^ 128u)), "decoder formula");
            } else expected = (word >> i) & 1u;
            if (expected != v[net->po[i]]) {
                (void)fprintf(stderr, "Input %u output %u expected %u observed %u\n",
                              x, i, expected, (unsigned)v[net->po[i]]);
                require(0, "functional mismatch");
            }
        }
    }
}

int main(int argc, char **argv)
{
    int i, decoder;
    Network *ref;
    require(argc >= 4, "usage small {cavlc|dec} original candidate [reference ...]");
    decoder = !strcmp(argv[1], "dec");
    require(decoder || !strcmp(argv[1], "cavlc"), "unknown circuit");
    ref = blif(argv[2]);
    require(ref->ni == (decoder ? 8u : 10u) && ref->no == (decoder ? 256u : 11u), "reference port count");
    for (i = 2; i < argc; ++i) {
        Network *net = i == 2 ? ref : blif(argv[i]);
        require(net->ni == ref->ni && net->no == ref->no, "port count");
        inspect(net, argv[i]);
        if (i == 3) {
            original_order(ref, net);
            check_size(net, decoder);
            if (decoder) bind_decoder(net);
        }
        exhaustive(net, decoder);
        if (i != 2) free(net);
    }
    (void)printf("PASS  %s  %d networks  %u inputs x %u outputs each\n",
                 argv[1], argc-2, 1u << ref->ni, ref->no);
    free(ref);
    return 0;
}
