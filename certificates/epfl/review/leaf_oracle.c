/* SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull, https://copull.ai, https://github.com/copull-ai/proofs
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "leaf.h"

static const uint64_t varying[] = {
    UINT64_C(0xaaaaaaaaaaaaaaaa), UINT64_C(0xcccccccccccccccc),
    UINT64_C(0xf0f0f0f0f0f0f0f0), UINT64_C(0xff00ff00ff00ff00),
    UINT64_C(0xffff0000ffff0000), UINT64_C(0xffffffff00000000)
};

static void transpose(uint64_t a[64])
{
    unsigned b;
    for (b=0;b<6;++b) {
        unsigned d=1u<<b;
        unsigned r;
        for (r=0;r<64;r+=2*d) {
            unsigned k;
            for (k=r;k<r+d;++k) {
                uint64_t exchange=((a[k]>>d)^a[k+d])&~varying[b];
                a[k+d]^=exchange;
                a[k]^=exchange<<d;
            }
        }
    }
}

static int check_permutation(void)
{
    unsigned i,j;
    for (i=0;i<64;i++) {
        for (j=0;j<64;j++) {
            uint64_t a[64]={0};
            unsigned k;
            a[i]=(uint64_t)1<<j;
            transpose(a);
            for (k=0;k<64;++k)
                if (a[k]!=(k==j?(uint64_t)1<<i:0)) return 0;
        }
    }
    return 1;
}

static int batch(uint64_t x)
{
    uint64_t input[32],output[64];
    unsigned b;
    for (b=0;b<6;++b) input[b]=varying[b];
    for (;b<32;++b) input[b]=0-((x>>b)&1u);
    leaf_compute(input,output);
    transpose(output);
    for (b=0;b<64;++b) {
        uint64_t n=x+b;
        if (output[b]!=n*n) {
            fprintf(stderr,"mismatch at %" PRIu64 " returned %" PRIu64 "\n",n,output[b]);
            return 0;
        }
    }
    return 1;
}

int main(int argc, char **argv)
{
    const uint64_t whole=(uint64_t)1<<32;
    uint64_t end=whole;
    uint64_t x;
    if (argc>2) return 2;
    if (argc==2) {
        char *tail;
        end=strtoull(argv[1],&tail,10);
        if (*tail!='\0' || end==0 || end>whole || end%64!=0) return 2;
    }
    if (!check_permutation() || !leaf_truth(varying)) return 3;
    if (!batch(whole-64) || !batch(0)) return 1;
    puts("PASS all local tables and 4096 transpose basis vectors");
    for (x=0;x<end;x+=64) {
        if (x%((uint64_t)1<<28)==0) {
            printf("covered [0,%" PRIu64 ")\n",x);
            fflush(stdout);
        }
        if (!batch(x)) return 1;
    }
    printf("PASS [0,%" PRIu64 ")\n",end);
    return 0;
}
