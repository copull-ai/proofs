/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>
#include "../formal/lower/limits_slice.c"

struct witness {
    unsigned output, pin;
    uint64_t word[3];
};

#include "../formal/lower/witnesses.h"

static unsigned observed(const Network *n, unsigned output, const uint8_t x[192])
{
    unsigned char values[NODES] = {0};
    unsigned i;
    for (i = 0; i < n->ni; ++i) values[n->pi[i]] = x[i];
    evaluate(n,values);
    return values[n->po[output]];
}

static void control(const Network *n)
{
    uint8_t x[192] = {0};
    unsigned r, k;
    require(n->ni == 7 && n->no == 26 && !strcmp(n->s[n->po[23]].name,"sign"),
            "control interface");
    for (r = 0; r < 128; ++r) {
        for (k = 0; k < 7; ++k) x[k] = (uint8_t)((r >> k) & 1u);
        for (k = 0; k < 25; ++k)
            require(observed(n,k < 23u ? k : k+1u,x) == column(k,x), "control column");
        require(observed(n,23,x) == 1, "control constant");
    }
}

static void edges(const Network *n, unsigned k, unsigned out, const char *name,
                  unsigned in_count, unsigned out_count, unsigned count)
{
    unsigned i, lower = 0, hits = 0;
    require(n->ni == in_count && n->no == out_count && out < n->no &&
            !strcmp(n->s[n->po[out]].name,name), "cone interface");
    for (i = 0; i < sizeof tests / sizeof tests[0]; ++i) {
        const struct witness *w = tests + i;
        uint8_t x[192] = {0};
        unsigned a, b, j;
        if (w->output != k) continue;
        require(w->pin >= lower && w->pin < n->ni, "cone sensitivity index");
        lower = w->pin + 1u;
        for (j = 0; j < n->ni; ++j)
            x[j] = (uint8_t)((w->word[j / 64u] >> (j & 63u)) & 1u);
        a = observed(n,out,x);
        require(a == column(k,x), "first cone value");
        x[w->pin] ^= 1u;
        b = observed(n,out,x);
        require(b == column(k,x) && a != b, "second cone value");
        ++hits;
    }
    require(hits == count, "cone witness count");
}

static void pins(const Signal *s, unsigned a, unsigned b, unsigned c)
{
    require(s->count == 3 && s->pin[0] == a && s->pin[1] == b &&
            s->pin[2] == c, "adder pin order");
}

static void named(const Signal *s, char base, unsigned i)
{
    char buffer[32];
    (void)snprintf(buffer,sizeof(buffer),"%c[%u]",base,i);
    require(!strcmp(s->name,buffer), "adder interface");
}

static void adder(const Network *n)
{
    unsigned i, carry;
    require(n->ni == 256 && n->no == 129 && n->scheduled == 257 && n->used == 257 &&
            !strcmp(n->s[n->po[128]].name,"cOut"), "adder dimensions");
    require(n->s[n->po[0]].count == 3, "adder first column");
    carry = n->s[n->po[0]].pin[2];
    require(!n->s[carry].count && !n->s[carry].table && n->s[carry].kind == LOGIC,
            "adder initial carry");
    for (i = 0; i < 128; ++i) {
        unsigned a = n->pi[i], b = n->pi[i+128], j, next;
        const Signal *sum = &n->s[n->po[i]], *c;
        named(&n->s[a],'a',i);
        named(&n->s[b],'b',i);
        named(sum,'f',i);
        pins(sum,a,b,carry);
        if (i == 127u) next = n->po[128];
        else {
            const Signal *s = &n->s[n->po[i+1u]];
            require(s->count == 3, "adder next column");
            next = s->pin[2];
        }
        c = &n->s[next];
        pins(c,a,b,carry);
        for (j = 0; j < 8; ++j) {
            uint8_t x = (uint8_t)(j & 1u), y = (uint8_t)((j >> 1) & 1u), z = (uint8_t)(j >> 2);
            unsigned s = (unsigned)((sum->table >> j) & 1u), t = (unsigned)((c->table >> j) & 1u);
            require(s == l_Limits_differs(l_Limits_differs(x,y),z) &&
                    t == l_Limits_majority(x,y,z) && s + 2u*t == (unsigned)x + y + z,
                    "adder equation");
        }
        carry = next;
    }
}

int main(int argc, char **argv)
{
    static const char *const labels[] = {"invA","selectp1[0]","coeff_token[5]","E[2]","po131","outport[2]"};
    static const unsigned index[] = {21,25,26,27,28,29};
    static const unsigned position[] = {21,0,5,6,131,2};
    static const unsigned inputs[] = {7,8,10,11,147,60};
    static const unsigned outputs[] = {26,256,11,7,142,30};
    static const unsigned flips[] = {7,8,8,9,7,60};
    unsigned k;
    Network *n;
    require(argc == 8, "expected ctrl dec cavlc int2float i2c router ripple");
    for (k = 0; k < 6; ++k) {
        n = blif(argv[k+1u]);
        if (!k) control(n);
        edges(n,index[k],position[k],labels[k],inputs[k],outputs[k],flips[k]);
        free(n);
    }
    n = blif(argv[7]);
    adder(n);
    free(n);
    (void)puts("PASS  128 control inputs  99 sensitivity witnesses  128 adder columns");
    return 0;
}
