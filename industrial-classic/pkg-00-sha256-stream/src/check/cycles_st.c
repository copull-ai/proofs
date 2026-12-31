/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
#include <inttypes.h>
#ifdef COPULL_USE_MATIEC
#include "iec_std_lib.h"
#include "accessor.h"
#include "POUS.h"
#include "POUS.c"
TIME __CURRENT_TIME;
int main(void) {
    SHA256STREAM_data__ s={0};
    SHA256STREAM_init__(&s,0);
    s.EN.value=1;
    for(unsigned j=0;j<=197;j++) {
        const unsigned n=j<196?j:(j==196?511u:4096u);
        unsigned i=0,t=0,sent=0;
        const unsigned blocks=(n+72)/64;
        s.RESETIN.value=1;
        SHA256STREAM_body__(&s);
        s.RESETIN.value=0;
        while(!s.DONE.value) {
            assert(!s.FAILED.value&&t<130*blocks);
            s.VALID.value=s.READY.value&&i<n;
            s.FINISH.value=s.READY.value&&i==n;
            if(s.VALID.value)s.BYTEIN.value=(uint8_t)(17u+73u*i++);
            if(s.FINISH.value)sent++;
            SHA256STREAM_body__(&s);
            t++;
        }
        assert(i==n&&sent==1&&!s.FAILED.value&&t==130*blocks-7);
        printf("%u %u ",n,t);
        for(unsigned k=0;k<8;k++)printf("%08"PRIx32,s.DIGEST.value.table[k].value);
        puts("");
    }
}

#else
/* Portable reference for the same input sequence. */
#include "../c99/sha256.h"
/* The middle field is the specified schedule, not a measured PLC time. */
int main(void) {
    unsigned j;
    for (j = 0; j <= 197; ++j) {
        const unsigned n = j < 196 ? j : (j == 196 ? 511u : 4096u);
        const unsigned blocks = (n + 72u) / 64u;
        uint8_t bytes[4096], one[32], stream[32];
        sha256_ctx a, b;
        unsigned i;
        if (!sha256_init(&a) || !sha256_init(&b)) return 1;
        for (i = 0; i < n; ++i) {
            bytes[i] = (uint8_t)(17u + 73u*i);
            if (!sha256_update(&a, bytes+i, 1)) return 2;
        }
        if (!sha256_update(&b, bytes, n) || !sha256_final(&a,stream) ||
            !sha256_final(&b,one)) return 3;
        for (i = 0; i < sizeof one; ++i) if (one[i] != stream[i]) return 4;
        printf("%u %u ",n,130u*blocks-7u);
        for (i = 0; i < sizeof one; ++i) printf("%02x",(unsigned)one[i]);
        puts("");
    }
    return ferror(stdout) || fflush(stdout) == EOF;
}
#endif
