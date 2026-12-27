/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#ifndef CUT_H
#define CUT_H
#include "net.h"

enum { PEOPLE = 1001, UNREACHED = 1002, PATTERNS = 64 };
typedef struct { unsigned lo, hi; } Range;
typedef struct { unsigned node; Range row[PATTERNS]; } Cut;
void exact_weights(const Network *n, const char *path, Cut *cut);
void schedule_check(const Network *n);
void miter(const Network *ref, const Cut *cut, const Network *proposal, const char *path, int mutation);
#endif
