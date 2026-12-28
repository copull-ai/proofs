/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

void require(int ok, const char *why)
{
    if (!ok) {
        (void)fprintf(stderr, "Rejected %s\n", why);
        exit(EXIT_FAILURE);
    }
}

unsigned symbol(Network *net, const char *name)
{
    size_t i, len = strlen(name);
    unsigned h = 0;
    require(len > 0 && len < NAME_BYTES && name[0] != '.', "wire name");
    for (i = 0; i < len; ++i) h = (h * 127u + (unsigned char)name[i]) % SLOTS;
    while (net->slots[h]) {
        unsigned id = net->slots[h] - 1u;
        if (!strcmp(net->s[id].name, name)) return id;
        h = (h + 1u) % SLOTS;
    }
    require(net->n < NODES, "node limit");
    (void)memcpy(net->s[net->n].name, name, len + 1u);
    net->slots[h] = net->n + 1u;
    return net->n++;
}

/* Comments and escaped newlines are consumed before tokenization. */
static int logical(FILE *f, char *line)
{
    unsigned i = 0, skip = 0, more = 0;
    for (;;) {
        int c = fgetc(f);
        if (c == EOF) {
            require(!ferror(f) && !more, "read error or incomplete continuation");
            if (i == 0) return 0;
            break;
        }
        if (c == '\n') {
            skip = 0;
            while (i && (line[i-1u] == ' ' || line[i-1u] == '\t')) --i;
            if (i && line[i-1u] == '\\') {
                line[i-1u] = ' ';
                more = 1;
                continue;
            }
            if (i) break;
            continue;
        }
        if (c == '#') skip = 1;
        if (skip || c == '\r') continue;
        require(c == '\t' || (c >= 32 && c <= 126), "invalid character");
        require(i + 1u < LINE_BYTES, "line limit");
        line[i++] = (char)c;
        if (c != ' ' && c != '\t') more = 0;
    }
    require(!more, "unfinished continuation");
    line[i] = 0;
    return 1;
}

int read_tokens(FILE *file, Tokens *row)
{
    while (logical(file, row->line)) {
        char *p = row->line;
        row->count = 0;
        for (;;) {
            p += strspn(p, " \t");
            if (!*p) break;
            require(row->count < TOKENS, "token limit");
            row->t[row->count++] = p;
            p += strcspn(p, " \t");
            if (*p) *p++ = 0;
        }
        if (row->count) return 1;
    }
    return 0;
}

void set_pins(Signal *s, unsigned k, const unsigned *ids)
{
    unsigned j, h;
    require(!s->kind || s->kind == WIRE, "duplicate driver");
    require(k <= 6, "fanin over six");
    s->kind = LOGIC;
    s->phase = -1;
    s->count = k;
    for (j = 0; j < k; ++j) {
        for (h = 0; h < j; ++h) require(ids[h] != ids[j], "repeated pin");
        s->pin[j] = ids[j];
    }
}

static void ports(Network *net, const Tokens *row, int in)
{
    unsigned i;
    require(!(in ? net->ni : net->no) && row->count > 1 &&
            row->count <= PORTS + 1, "port declaration");
    for (i = 1; i < row->count; ++i) {
        unsigned id = symbol(net, row->t[i]);
        Signal *s = &net->s[id];
        if (in) {
            require(!s->kind, "duplicate input");
            net->pi[net->ni++] = id;
            s->kind = INPUT;
        } else {
            require(!s->output, "duplicate output");
            net->po[net->no++] = id;
            s->output = 1;
        }
    }
}

static Signal *definition(Network *net, const Tokens *row)
{
    unsigned ids[6] = {0}, j;
    Signal *s;
    require(row->count >= 2 && row->count <= 8, "invalid .names");
    s = &net->s[symbol(net, row->t[row->count - 1u])];
    for (j = 0; j + 2u < row->count; ++j) ids[j] = symbol(net, row->t[1u+j]);
    set_pins(s, row->count - 2u, ids);
    net->def[net->defined++]=(unsigned)(s-net->s);
    return s;
}

static void cube(Signal *s, const Tokens *row)
{
    unsigned i, mask = 0, value = 0;
    int phase;
    const char *pattern = row->t[0], *bit = row->t[row->count-1u];
    require(s && row->count == (s->count ? 2u : 1u), "cube outside cover or invalid fields");
    require(!strcmp(bit, "0") || !strcmp(bit, "1"), "invalid phase");
    require(!s->count || strlen(pattern) == s->count, "cube width");
    phase = bit[0] - '0';
    require(s->phase == -1 || s->phase == phase, "mixed phases");
    s->phase = phase;
    for (i = 0; i < s->count; ++i) {
        char c = pattern[i];
        require(c == '1' || c == '0' || c == '-', "cube character");
        if (c != '-') mask |= 1u << i;
        if (c == '1') value |= 1u << i;
    }
    for (i = 0; i < (1u << s->count); ++i)
        if ((i & mask) == value) s->table |= UINT64_C(1) << i;
}

static void finish(Signal *s)
{
    if (s && s->phase == 0)
        s->table ^= UINT64_MAX >> (64u - (1u << s->count));
}

static int ready(Network *net, Signal *s)
{
    unsigned j, level = 0;
    for (j = 0; j < s->count; ++j) {
        const Signal *p = &net->s[s->pin[j]];
        if (!p->ready) return 0;
        if (p->level > level) level = p->level;
    }
    if (s->count > 1u) { ++level; ++net->size; }
    else if (s->count == 1u) ++net->unary;
    else ++net->zeros;
    s->level = level;
    s->ready = 1;
    return 1;
}

void schedule(Network *net)
{
    unsigned i;
    require(net->ni && net->no, "missing ports");
    for (i = 0; i < net->n; ++i) {
        Signal *s = &net->s[i];
        require(s->kind == INPUT || s->kind == LOGIC, "undriven signal");
        if (s->kind == INPUT) s->ready = 1;
    }
    require(net->defined + net->ni == net->n, "driver count");
    {
        unsigned *path=calloc(net->n,sizeof(*path)),*next=calloc(net->n,sizeof(*next));
        require(path && next,"schedule storage");
        for(i=0;i<net->defined;++i){
            unsigned size=0,v=net->def[i];
            if(net->s[v].ready)continue;
            path[size++]=v;net->s[v].ready=2;
            while(size){
                unsigned id=path[size-1u];
                Signal *g=&net->s[id];
                if(next[id]<g->count){
                    unsigned p=g->pin[next[id]++];
                    require(net->s[p].ready!=2,"cycle");
                    if(net->s[p].ready==0){
                        require(size<net->n,"path overflow");
                        net->s[p].ready=2;
                        path[size++]=p;
                    }
                }else{
                    require(ready(net,g),"unfinished input");
                    net->order[net->scheduled++]=id;
                    --size;
                }
            }
        }
        free(path);free(next);
        require(net->scheduled==net->defined,"schedule coverage");
    }
    for (i = 0; i < net->no; ++i) {
        Signal *s = &net->s[net->po[i]];
        s->live = 1;
        if (s->level > net->depth) net->depth = s->level;
    }
    for (i = net->scheduled; i; --i) {
        Signal *s = &net->s[net->order[i-1u]];
        if (s->live) {
            unsigned j;
            for (j = 0; j < s->count; ++j) net->s[s->pin[j]].live = 1;
            ++net->used;
        }
    }
}

Network *blif(const char *file)
{
    FILE *f = fopen(file, "rb");
    Network *net = calloc(1, sizeof(*net));
    Tokens *row = malloc(sizeof(*row));
    Signal *s = NULL;
    int model = 0, done = 0;
    require(f && net && row, "file or storage");
    while (read_tokens(f, row)) {
        const char *op = row->t[0];
        require(!done, "trailing data");
        if (!model) {
            require(!strcmp(op, ".model") && row->count == 2, "model header");
            model = 1;
        } else if (op[0] != '.') cube(s, row);
        else {
            finish(s);
            s = NULL;
            if (!strcmp(op, ".inputs")) ports(net, row, 1);
            else if (!strcmp(op, ".outputs")) ports(net, row, 0);
            else if (!strcmp(op, ".names")) s = definition(net, row);
            else if (!strcmp(op, ".end") && row->count == 1) done = 1;
            else require(0, "unsupported directive");
        }
    }
    require(done && !fclose(f), "incomplete BLIF");
    free(row);
    schedule(net);
    return net;
}

void evaluate(const Network *net, unsigned char *values)
{
    unsigned i;
    for (i = 0; i < net->scheduled; ++i) {
        unsigned id = net->order[i], j, address = 0;
        const Signal *s = &net->s[id];
        for (j = 0; j < s->count; ++j)
            address |= (unsigned)values[s->pin[j]] << j;
        values[id] = (unsigned char)((s->table >> address) & 1u);
    }
}

void inspect(const Network *net, const char *file)
{
    (void)printf("%s  inputs %u  outputs %u  size %u  depth %u  constants %u  unary %u  unused %u\n",
                 file, net->ni, net->no, net->size, net->depth, net->zeros, net->unary,
                 net->scheduled - net->used);
}
