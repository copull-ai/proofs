/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

static void expect(const Tokens *row, unsigned i, const char *s)
{
    require(i < row->count && !strcmp(row->t[i], s), "unexpected Verilog token");
}

static void input_list(Network *net, const Tokens *r, int decl)
{
    unsigned j;
    unsigned base = decl ? 1u : 3u;
    expect(r,0,decl ? "input" : "module");
    if (decl) expect(r,2002,";");
    else {
        expect(r,1,"top");
        expect(r,2,"(");
        expect(r,2005,"y0");
        expect(r,2006,");");
    }
    require(r->count == (decl ? 2003u : 2007u), "voter input count");
    for (j = 0; j < 1001; ++j) {
        char label[32];
        (void)snprintf(label, sizeof(label), "x%u", j);
        expect(r,base + 2u*j,label);
        if (!decl || j < 1000) expect(r,base + 2u*j+1u,",");
        if (decl) {
            unsigned id = symbol(net,label);
            net->pi[net->ni++] = id;
            net->s[id].kind = INPUT;
        }
    }
}

static void wires(Network *net, const Tokens *r)
{
    unsigned j;
    expect(r,0,"wire");
    require(r->count > 2 && r->count % 2u, "wire declaration");
    for (j = 1; j < r->count; j += 2) {
        const char *name = r->t[j];
        unsigned id = symbol(net,name);
        const char *digits = name[0] == 'n' ? name+1 : "";
        require(*digits && !digits[strspn(digits,"0123456789")],
                "wire ID");
        require(!net->s[id].kind, "duplicate wire");
        net->s[id].kind = WIRE;
        expect(r,j+1,j+2 == r->count ? ";" : ",");
    }
}

static void header(Network *net, Tokens *row, FILE *file)
{
    unsigned id;
    require(read_tokens(file,row), "module header");
    input_list(net,row,0);
    require(read_tokens(file,row), "inputs");
    input_list(net,row,1);
    require(read_tokens(file,row) && row->count == 3, "outputs");
    expect(row,0,"output");
    expect(row,1,"y0");
    expect(row,2,";");
    id = symbol(net,"y0");
    net->po[net->no++] = id;
    net->s[id].output = 1;
    net->s[id].kind = WIRE;
    require(read_tokens(file,row), "no wires");
    wires(net,row);
}

static unsigned literal(Network *net, const char *s, unsigned pin, unsigned *phase)
{
    unsigned id;
    if (*s == '~') { *phase |= 1u << pin; ++s; }
    id = symbol(net,s);
    require(net->s[id].kind && !net->s[id].output, "missing or invalid wire");
    return id;
}

static unsigned maj(unsigned x)
{
    return (unsigned)((x & 1u) + ((x >> 1) & 1u) + (x >> 2) >= 2u);
}

static void majority(Network *n, Signal *s, const Tokens *r)
{
    unsigned t, phase = 0, ids[3];
    for (t = 3; t < 20; t += 6) {
        expect(r,t,"(");
        expect(r,t+2,"&");
        expect(r,t+4,")");
        if (t != 15) expect(r,t+5,"|");
    }
    expect(r,10,r->t[4]);
    expect(r,16,r->t[6]);
    expect(r,18,r->t[12]);
    ids[0] = literal(n,r->t[4],0,&phase);
    ids[1] = literal(n,r->t[6],1,&phase);
    ids[2] = literal(n,r->t[12],2,&phase);
    set_pins(s,3,ids);
    for (t = 0; t < 8; ++t) s->table |= (uint64_t)maj(t ^ phase) << t;
}

static void assign(Network *n, const Tokens *r)
{
    unsigned mask = 0, ids[1];
    Signal *s;
    require(r->count == 5 || r->count == 21, "assignment fields");
    expect(r,0,"assign");
    expect(r,2,"=");
    expect(r,r->count-1u,";");
    s = &n->s[symbol(n,r->t[1])];
    require(s->kind == WIRE, "missing wire or multiple drivers");
    if (r->count == 21) { majority(n,s,r); return; }
    ids[0] = literal(n,r->t[3],0,&mask);
    if (r->count == 5) {
        set_pins(s,1,ids);
        s->table = mask ? 1u : 2u;
        return;
    }
}

Network *majorities(const char *file)
{
    FILE *f = fopen(file,"rb");
    Network *net = calloc(1,sizeof(*net));
    Tokens *row = malloc(sizeof(*row));
    int c;
    require(f && net && row, "file or storage");
    while ((c = fgetc(f)) != EOF) require(c != '#' && c != '\\' && c != '\r', "invalid Verilog byte");
    require(!ferror(f) && !fseek(f,0,SEEK_SET), "input error");
    header(net,row,f);
    for (;;) {
        require(read_tokens(f,row), "missing endmodule");
        if (row->count == 1) break;
        assign(net,row);
    }
    expect(row,0,"endmodule");
    require(!read_tokens(f,row) && !fclose(f), "extra lines");
    free(row);
    schedule(net);
    return net;
}
