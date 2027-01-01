/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Finite independent controls on the unchanged word functions.
 */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
extern uint64_t l_QldpcCongruentProof_Tilted_areaWord(uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_countWord(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_gapWord(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_distanceWord(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_encodedScore(uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_enoughWord(uint64_t, uint64_t, uint64_t);
extern uint8_t l_QldpcCongruentProof_Tilted_flag(uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_bit(uint8_t);
extern uint64_t l_QldpcCongruentProof_Tilted_hitBit(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_indexWord(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_mix(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_overWord(uint64_t, uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_productWord(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_reachedWord(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_siteWord(uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_stepCount(uint64_t, uint64_t);
extern uint64_t l_QldpcCongruentProof_Tilted_stepWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

#define COPULL_CALL(k) l_QldpcCongruentProof_Tilted_##k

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
    COPULL_NEED(COPULL_CALL(siteWord)(x)==1+x*x);
    COPULL_NEED(COPULL_CALL(encodedScore)(x)==2*(x*x));
    COPULL_NEED(COPULL_CALL(areaWord)(x)==x+x);
}

static void pairs(unsigned i)
{
    uint64_t x=value(i,0),y=value(i,1);
    COPULL_NEED(COPULL_CALL(mix)(x,y)==x+y-2*(x*y));
    COPULL_NEED(COPULL_CALL(hitBit)(x,y)==(uint64_t)((x|y)!=0));
    COPULL_NEED(COPULL_CALL(stepCount)(x,y)==x+y);
    COPULL_NEED(COPULL_CALL(gapWord)(x,y)==(x<y?y-x:x-y));
    COPULL_NEED(COPULL_CALL(productWord)(x,y)==x*y);
    COPULL_NEED(COPULL_CALL(countWord)(x,y)==x*y+1);
    COPULL_NEED(COPULL_CALL(indexWord)(x,y)==x*y*y);
    COPULL_NEED(COPULL_CALL(reachedWord)(x,y)==(uint64_t)(y>=x));
}

static void triples(unsigned i)
{
    uint64_t x=value(i,0),y=value(i,1),z=value(i,2);
    COPULL_NEED(COPULL_CALL(enoughWord)(x,y,z)==(uint64_t)(x*y<x*z));
    COPULL_NEED(COPULL_CALL(overWord)(x,y,z)==(uint64_t)(z+z<x*y*y));
}

static void quads(unsigned i)
{
    uint64_t a=value(i,0),b=value(i,1),x=value(i,2),y=value(i,3);
    uint64_t u=a-x,v=b-y;
    COPULL_NEED(COPULL_CALL(distanceWord)(a,b,x,y)==u*u+v*v);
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
    for (i=0;i<729;i++) triples(i);
    for (i=0;i<6561;i++) quads(i);
    for (i=0;i<59049;i++) steps(i);
    printf("%u inputs over 15 roots and 59049 reversal checks\n",
           3u*9+8*81+2*729+6561+59049);
    return 0;
}
