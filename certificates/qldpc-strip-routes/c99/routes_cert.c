/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Finite independent controls on the unchanged word functions.
 */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
extern uint8_t l_QldpcCongruentProof_flag(uint64_t);
extern uint64_t l_QldpcCongruentProof_bit(uint8_t);
extern uint64_t l_QldpcCongruentProof_Strips_absentSite(uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_addedSite(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_bothSite(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_hitBit(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_axisClash(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_duplicateCost(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_mix(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_forkSite(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_freshCost(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_reducedCost(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Strips_unionCost(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_gapWord(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_distanceWord(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_stepCount(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_stepWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#define COPULL_CALL(k) l_QldpcCongruentProof_##k

static void demand(int b,unsigned line)
{
    if (!b) {
        fprintf(stderr,"rejected on line %u\n",line);
        exit(1);
    }
}

#define COPULL_NEED(b) demand((b),__LINE__)

static uint64_t value(unsigned i,unsigned j)
{
    static const uint64_t sample[9]={
        0,1,2,31,UINT32_MAX,UINT64_C(1)<<32,UINT64_C(1)<<63,UINT64_MAX-1,UINT64_MAX
    };
    for (;j;j--) i/=9;
    return sample[i%9];
}

static void singles(unsigned i)
{
    uint64_t x=value(i,0);
    COPULL_NEED(COPULL_CALL(Strips_absentSite)(x)==(uint64_t)(x==0));
}

static void pairs(unsigned i)
{
    uint64_t x=value(i,0),y=value(i,1);
    COPULL_NEED(COPULL_CALL(mix)(x,y)==x+y-2*(x*y));
    COPULL_NEED(COPULL_CALL(hitBit)(x,y)==(uint64_t)((x|y)!=0));
    COPULL_NEED(COPULL_CALL(stepCount)(x,y)==x+y);
    COPULL_NEED(COPULL_CALL(gapWord)(x,y)==(x<y?y-x:x-y));
    COPULL_NEED(COPULL_CALL(Strips_bothSite)(x,y)==(uint64_t)(x && y));
    COPULL_NEED(COPULL_CALL(Strips_addedSite)(x,y)==(uint64_t)(!x && y));
    COPULL_NEED(COPULL_CALL(Strips_forkSite)(x,y)==(uint64_t)((x!=0)^(y!=0)));
}

static void quads(unsigned i)
{
    uint64_t a=value(i,0),b=value(i,1),x=value(i,2),y=value(i,3);
    uint64_t u=a-x,v=b-y;
    int left=a || b,right=x || y;
    uint64_t extra=COPULL_CALL(Strips_freshCost)(a,b,x,y);
    uint64_t both=COPULL_CALL(Strips_duplicateCost)(a,b,x,y);
    uint64_t sum=COPULL_CALL(Strips_unionCost)(a,b,x,y);
    uint64_t clash=COPULL_CALL(Strips_axisClash)(a,b,x,y);
    uint64_t reduced=COPULL_CALL(Strips_reducedCost)(a,b,x,y);
    COPULL_NEED(COPULL_CALL(distanceWord)(a,b,x,y)==u*u+v*v);
    COPULL_NEED(extra==(uint64_t)(!left && right));
    COPULL_NEED(both==(uint64_t)(left && right));
    COPULL_NEED(sum==(uint64_t)(left || right));
    COPULL_NEED(clash==(uint64_t)((a && x) || (b && y)));
    COPULL_NEED(reduced==(uint64_t)(((a!=0)^(x!=0)) || ((b!=0)^(y!=0))));
    COPULL_NEED((uint64_t)left+extra==sum && extra+both==(uint64_t)right);
    COPULL_NEED(clash || reduced==sum);
}

static void steps(unsigned i)
{
    uint64_t s=value(i,0),x=value(i,1),z=value(i,2),u=value(i,3),v=value(i,4);
    uint64_t p=(uint64_t)((s!=0)^((x!=0)&&(v!=0))^((z!=0)&&(u!=0)));
    uint64_t t=COPULL_CALL(stepWord)(s,x,z,u,v);
    COPULL_NEED(t==p);
    COPULL_NEED(COPULL_CALL(stepWord)(t,x,z,u,v)==(uint64_t)(s!=0));
}

int main(void)
{
    unsigned i;
    for (i=0;i<9;i++) singles(i);
    for (i=0;i<81;i++) pairs(i);
    for (i=0;i<6561;i++) quads(i);
    for (i=0;i<59049;i++) steps(i);
    printf("%u inputs over 15 roots and 59049 reversal checks\n",
           9u+7*81+6*6561+59049);
    return 0;
}
