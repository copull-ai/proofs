/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Machine checks for the distinguished-site argument.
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
        fputs("indicator mismatch\n",stderr);
        exit(EXIT_FAILURE);
    }
}

static uint64_t step(uint64_t s,uint64_t p,uint64_t h,uint64_t f,uint64_t r)
{
    unsigned event=(p!=0 && h!=0 && f!=0 && r!=0);
    uint64_t v=l_CopullParity_countStep(s,p,h,f,r);
    check(l_CopullParity_rareSite(p,h,f,r)==event);
    check(v==s+event);
    check(v==l_CopullParity_countStep(s,r,f,h,p));
    check(v-s==event);
    unsigned raw=(p!=0 && h==1 && f==1 && r==2);
    check(l_CopullParity_readEvent(p,h,f,r)==raw);
    check(l_CopullParity_rawStep(s,p,h,f,r)==s+raw);
    check(l_CopullParity_one(h)==(h==1) && l_CopullParity_two(r)==(r==2));
    check(l_CopullParity_mark(s,h,f)==(h>f?1:s));
    return v;
}

static void table(void)
{
    static const uint64_t v[]={0,1,2,31,UINT32_MAX,UINT64_C(1)<<32,
        UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX};
    const size_t n=sizeof v/sizeof v[0];
    unsigned count=0;
    for (size_t i=0;i<n;++i) for (size_t j=0;j<n;++j)
    for (size_t k=0;k<n;++k) for (size_t a=0;a<n;++a)
    for (size_t b=0;b<n;++b) {
        step(v[i],v[j],v[k],v[a],v[b]);
        ++count;
    }
    printf("input tuples %u\n",count);
}

static void traces(void)
{
    unsigned long count=0;
    static const uint64_t init[]={0,1,UINT64_MAX,UINT64_MAX-7};
    for (unsigned m=0;m<65536;++m) for (unsigned j=0;j<4;++j) {
        uint64_t s=init[j];
        unsigned a=0;
        for (unsigned i=0;i<16;++i) {
            uint64_t p[4]={1,UINT64_MAX,UINT64_C(1)<<55,i+1};
            if (m&(1u<<i)) ++a;
            else p[(j+i)%4]=0;
            uint64_t raw=l_CopullParity_rawStep(s,p[0],!!p[1],!!p[2],2u*!!p[3]);
            s=step(s,p[0],p[1],p[2],p[3]);
            check(s==raw);
            check(s==init[j]+a);
            ++count;
        }
    }
    printf("prefixes %lu\n",count);
}

static void groups(void)
{
    unsigned count=0,loss=0;
    for (unsigned h=1;h<=3;++h) for (unsigned f=0;f<=h;++f)
    for (unsigned r=0;r<=3-h;++r) {
        unsigned hits=3*r+h-f;
        unsigned credit=h+f+(f==0?4u:0u)+2u*(h-f+(h==1?1u:0u));
        uint64_t use=step(0,1,h==1,f==1,r==2);
        check(l_CopullParity_rawStep(0,1,h,f,r)==use);
        check(hits<=credit+2*use);
        check((hits>credit)==(use==1));
        if (hits>credit+use) ++loss;
        ++count;
    }
    check(count==16 && loss==1);
    printf("inside groups %u, failures at charge one %u\n",count,loss);
}

static void reserve(void)
{
    unsigned long count=0;
    for (unsigned m=0;m<65536;++m) {
        uint64_t old=0;
        unsigned fail=0;
        for (unsigned i=0;i<8;++i) {
            unsigned bill=(m>>(2*i))&1u;
            unsigned pool=(m>>(2*i+1))&1u;
            if (bill>pool) ++fail;
            old=l_CopullParity_mark(old,bill,pool);
            check(old==(fail!=0));
            ++count;
        }
    }
    printf("audited prefixes %lu\n",count);
}

int main(void)
{
    table();
    traces();
    groups();
    reserve();
    return 0;
}
