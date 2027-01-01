/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Check numerical bounds, prior errors, overflow attempts and combined traces.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <stdint.h>
extern uint8_t l_QldpcCongruentProof_flag(uint64_t);
extern uint64_t l_QldpcCongruentProof_bit(uint8_t);
extern uint64_t l_CopullParity_rareSite(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_countStep(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint8_t l_QldpcCongruentProof_toggle(uint8_t, uint8_t);
extern uint8_t l_CopullParity_one(uint64_t);
extern uint8_t l_CopullParity_two(uint64_t);
extern uint64_t l_CopullParity_readEvent(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_rawStep(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_mark(uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_fitsWord(uint64_t, uint64_t);
extern uint8_t l_CopullParity_outsideWord(uint64_t, uint64_t);
extern uint8_t l_CopullParity_shapeWord(uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_capacityWord(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_insideWord(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_groupWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_rejectWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_nextFailure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static void check(int ok)
{
    if (!ok) {
        fputs("group mismatch\n",stderr);
        exit(EXIT_FAILURE);
    }
}

static int allow(uint64_t p,uint64_t h,uint64_t f,uint64_t r,uint64_t v)
{
    if (!p) return v<=(f?0u:3u);
    if (!h || h>3 || f>h || r>3-h) return 0;
    return v<=3*r+(h-f);
}

static int sample(uint64_t p,uint64_t h,uint64_t f,uint64_t r,uint64_t v)
{
    static const uint64_t old[]={0,1,23,UINT64_MAX};
    int a=allow(p,h,f,r,v);
    unsigned b=a?0u:1u;
    check(l_CopullParity_groupWord(p,h,f,r,v)==a);
    check(l_CopullParity_rejectWord(p,h,f,r,v)==b);
    for (unsigned j=0;j<4;++j)
        check(l_CopullParity_nextFailure(old[j],p,h,f,r,v)==(a?old[j]:1));
    return a;
}

static void table(void)
{
    static const uint64_t a[]={0,1,2,3,4,5,UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX};
    unsigned ok=0,bad=0;
    for (unsigned p=0;p<3;++p)
    for (unsigned h=0;h<9;++h) for (unsigned f=0;f<9;++f)
    for (unsigned r=0;r<9;++r) for (unsigned v=0;v<16;++v) {
        uint64_t count=v<14?v:a[v-7];
        int pass=sample(a[p==2?8:p],a[h],a[f],a[r],count);
        if (pass) ++ok;
        else ++bad;
    }
    check(ok && bad && ok+bad==34992);
    printf("group tests %u valid %u rejected %u\n",ok+bad,ok,bad);
}

static void combined(void)
{
    unsigned long count=0;
    for (unsigned pattern=0;pattern<65536;++pattern) {
        uint64_t seen=0;
        unsigned fail=0;
        for (unsigned i=0;i<4;++i) {
            uint64_t charge=0;
            unsigned step=(pattern>>(4*i))&15u;
            for (unsigned j=0;j<2;++j) {
                unsigned bit=(step>>j)&1u;
                unsigned v=3+3*bit+(j&(step>>2));
                unsigned space=bit+1;
                charge=l_CopullParity_rawStep(charge,1,1,1,space);
                seen=l_CopullParity_nextFailure(seen,1,1,1,space,v);
            }
            unsigned pool=step>>3;
            unsigned need=(step&1u)+((step>>1)&1u);
            if ((step&4u)||need>pool) fail=1;
            seen=l_CopullParity_mark(seen,charge,pool);
            check(seen==fail && charge==need);
            ++count;
        }
    }
    printf("combined prefixes %lu\n",count);
}

int main(void)
{
    table();
    combined();
    return 0;
}
