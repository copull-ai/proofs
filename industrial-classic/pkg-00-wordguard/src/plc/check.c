/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Host-only test driver for the MatIEC translation, with EN and ENO enabled. */
#include <inttypes.h>
#include <stdio.h>
#ifdef COPULL_USE_MATIEC
#include "iec_std_lib.h"
#include "accessor.h"
#include "POUS.h"
#include "POUS.c"

TIME __CURRENT_TIME;

int main(void) {
    uint32_t a, b, x, y;
    if (sizeof(DWORD) != sizeof(uint32_t)) return 1;
    for (;;) {
        const int got = scanf("%" SCNx32 "%" SCNx32 "%" SCNx32 "%" SCNx32, &a, &b, &x, &y);
        if (got == EOF) break;
        if (got != 4) return 2;
        BOOL ok = 0;
        const uint32_t mask = ___WGEQUALMASK(1, &ok, a, b);
        if (!ok) return 3;
        ok = 0;
        const uint32_t chosen = ___WGCHOOSE(1, &ok, a, b, x, y);
        if (!ok) return 4;
        ok = 0;
        const uint32_t erased = ___WGERASEWORD(1, &ok, x);
        if (!ok) return 5;
        ok = 0;
        if (___WGNEXTWORD(1, &ok, a, b, x, y, 0) != chosen || !ok) return 6;
        ok = 0;
        if (___WGNEXTWORD(1, &ok, a, b, x, y, 1) != 0 || !ok) return 7;
        (void)___WGNEXTWORD(0, &ok, a, b, x, y, 0);
        if (ok) return 8;
        printf("%08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n", mask, chosen, erased);
    }
    return ferror(stdin) || ferror(stdout);
}

#else
/* Portable reference for the same input sequence. */
#include "../c99/wordguard.h"
int main(void) {
    uint32_t a, b, x, y;
    for (;;) {
        const int got = scanf("%8" SCNx32 "%8" SCNx32 "%8" SCNx32 "%8" SCNx32, &a, &b, &x, &y);
        if (got == EOF) break;
        if (got != 4) return 2;
        if (printf("%08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n",
                   wg_equal_mask(a,b), wg_choose(a,b,x,y), wg_erase_word(x)) < 0) return 3;
    }
    return ferror(stdin) || fflush(stdout) == EOF;
}
#endif
