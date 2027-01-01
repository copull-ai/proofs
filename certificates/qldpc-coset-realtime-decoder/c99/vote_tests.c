/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Link with the unmodified exported function to exercise its ABI.
 * Compare by unpacking the supplied target, with no polynomial packing.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <inttypes.h>
extern uint64_t l_CosetMemory_vote(uint64_t, uint64_t, uint64_t, uint64_t,
                                  uint64_t, uint64_t, uint64_t, uint64_t);
static uint64_t next_word(uint64_t *state) {
    uint64_t x=*state;
    x^=x<<13u;
    x^=x>>7u;
    x^=x<<17u;
    *state=x;
    return x;
}
static uint64_t spec(const uint64_t *v) {
    unsigned i;
    uint64_t x=v[4], p=v[5], q=v[6], rival=v[7];
    if (((v[0]|v[1]|v[2]|v[3])>>16u) || ((p|q)>>63u)) return 3;
    for (i=0;i<4u;++i) {
        if ((uint16_t)x != v[i]) return 2;
        x >>= 16u;
    }
    if (rival < p) return 1;
    return rival-p < q ? 1u : 0u;
}
static void run(const uint64_t *v, uint64_t *hist) {
    uint64_t result=l_CosetMemory_vote(v[0],v[1],v[2],v[3],v[4],v[5],v[6],v[7]);
    if (result!=spec(v)) {
        fputs("Decision mismatch\n",stderr);
        exit(EXIT_FAILURE);
    }
    ++hist[result];
}
static void edges(uint64_t *hist) {
    const uint64_t x[]={0,1,65534,65535,65536,INT64_MAX,UINT64_MAX};
    const uint64_t w[]={0,1,2,INT64_MAX-1u,INT64_MAX,UINT64_C(1)<<63u,UINT64_MAX-1u,UINT64_MAX};
    uint64_t v[8]={0};
    unsigned i,j,k,m;
    for (i=0;i<2401u;++i) {
        unsigned n=i;
        v[4]=0;
        for (j=0;j<4u;++j) {
            v[j]=x[n%7u];
            n/=7u;
            v[4]|=(v[j]&65535u)<<(16u*j);
        }
        for (j=0;j<8u;++j) for (k=0;k<8u;++k) for (m=0;m<8u;++m) {
            v[5]=w[j]; v[6]=w[k]; v[7]=w[m];
            run(v,hist);
        }
    }
}
int main(void) {
    uint64_t state=UINT64_C(932845710523), hist[4]={0};
    unsigned i,j;
    edges(hist);
    for (i=0;i<1000000u;++i) {
        uint64_t v[8];
        for (j=0;j<8u;++j) v[j]=next_word(&state);
        if (i%10u) {
            for (j=0;j<4u;++j) v[j]=(v[4]>>(j*16u))&65535u;
            v[5]>>=1u;
            v[6]>>=1u;
            if (i%3u==0u) v[4]^=UINT64_C(1)<<(v[7]&63u);
            if (i%5u==0u) v[7]=v[5]+v[6];
        }
        run(v,hist);
    }
    for (i=0;i<4u;++i) if (!hist[i]) return EXIT_FAILURE;
    printf("{\"decisions\":[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 "],\"ok\":true}\n",
           hist[0],hist[1],hist[2],hist[3]);
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
