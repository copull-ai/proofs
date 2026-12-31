/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#ifndef RAMP_TEST_DRIVER_H
#define RAMP_TEST_DRIVER_H
#include <inttypes.h>
#include <stdio.h>

/* Internal fixture protocol. A leading 1 starts a fresh trajectory.
   On 0 the function receives its own previous result as the first argument. */
static int exercise(uint32_t (*step)(uint32_t, uint32_t, uint32_t, uint32_t)) {
    uint32_t state = 0;
    int first = 1;
    for (;;) {
        unsigned restart;
        uint32_t a, b, c, d;
        const int fields = scanf("%1u %8" SCNx32 " %8" SCNx32 " %8" SCNx32 " %8" SCNx32,
                                 &restart, &a, &b, &c, &d);
        if (fields == EOF) break;
        if (fields != 5 || restart > 1u) return 2;
        if (restart != 0u) state = a;
        else if (first || state != a) return 3;
        state = step(state, b, c, d);
        first = 0;
        if (printf("%08" PRIx32 "\n", state) < 0) return 4;
    }
    return first || ferror(stdin) || fflush(stdout) == EOF;
}
#endif
