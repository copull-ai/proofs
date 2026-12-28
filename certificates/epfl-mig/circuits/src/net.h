/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef REVIEW_NET_H
#define REVIEW_NET_H

#include <stdint.h>
#include <stdio.h>

/* Bounded, hosted review tool. Gate table address bit zero is pin zero. */
enum { NODES = 240000, PORTS = 2048, NAME_BYTES = 64, SLOTS = 524288,
       LINE_BYTES = 1048576, TOKENS = 196608 };

typedef struct {
    char name[NAME_BYTES];
    uint64_t table;
    unsigned pin[6], count, level, kind, output, ready, live;
    int phase;
} Signal;

typedef struct {
    Signal s[NODES];
    unsigned slots[SLOTS], order[NODES], pi[PORTS], po[PORTS];
    unsigned def[NODES], defined;
    unsigned n, ni, no, size, depth, unary, zeros, used, scheduled;
} Network;

typedef struct {
    char line[LINE_BYTES];
    char *t[TOKENS];
    unsigned count;
} Tokens;

enum { INPUT = 1, WIRE, LOGIC };

void require(int ok, const char *why);
unsigned symbol(Network *net, const char *name);
int read_tokens(FILE *file, Tokens *row);
void set_pins(Signal *s, unsigned k, const unsigned *ids);
void schedule(Network *net);
Network *blif(const char *file);
Network *majorities(const char *file,unsigned n,unsigned m);
void evaluate(const Network *net, unsigned char *values);
void inspect(const Network *net, const char *file);

#endif
