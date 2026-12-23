/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi */
#include <stdint.h>
#include <stdio.h>
#include <assert.h>
#include <inttypes.h>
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
