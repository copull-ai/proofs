/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#ifdef __cplusplus
#include "sha256.hpp"
using Context = sha2::sha256;
#define INIT(c) ((c).reset(),1)
#define PUSH(c,p,n) (c).update((p),(n))
#define FINAL(c,p) (c).finish((p))
#else
#include "sha256.h"
typedef sha256_ctx Context;
#define INIT(c) sha256_init(&(c))
#define PUSH(c,p,n) sha256_update(&(c),(p),(n))
#define FINAL(c,p) sha256_final(&(c),(p))
#endif
static uint8_t input[1000000+2], result[34];
static uint32_t word(void) {
    uint8_t octets[4];
    assert(fread(octets,1,4,stdin)==4);
    return ((uint32_t)octets[3]<<24) | ((uint32_t)octets[2]<<16)
        | ((uint32_t)octets[1]<<8) | (uint32_t)octets[0];
}
#ifndef __cplusplus
static void errors(void) {
    Context c,old;
    uint8_t byte=7;
    memset(&c,0,sizeof(c));
    assert(!sha256_init(NULL)&&!sha256_update(NULL,&byte,1)&&!sha256_final(NULL,result+1));
    assert(INIT(c));
    old=c;
    assert(!PUSH(c,NULL,1)&&!memcmp(&old,&c,sizeof(c)));
    assert(!FINAL(c,NULL)&&!memcmp(&old,&c,sizeof(c)));
    c.lo=0xffffffffu;
    c.hi=0x1fffffffu;
    old=c;
    assert(!PUSH(c,&byte,1)&&!memcmp(&old,&c,sizeof(c)));
    assert(PUSH(c,NULL,0)&&!memcmp(&old,&c,sizeof(c)));
    c.hi=0x80000000u;
    old=c;
    assert(!PUSH(c,&byte,1)&&!FINAL(c,result+1)&&!memcmp(&old,&c,sizeof(c)));
    /* Synthetic fixture for the low-word carry path. */
    c.hi=0x1ffffffeu;
    assert(PUSH(c,&byte,1)&&c.lo==0u&&c.hi==0x1fffffffu);
    assert(PUSH(c,&byte,1)&&c.lo==1u&&c.hi==0x1fffffffu);
}
#endif
int main(void) {
    uint32_t rows=word(),j;
    Context c;
    assert(sizeof(c)==104);
#ifndef __cplusplus
    errors();
#endif
    for(j=0;j<rows;++j) {
        uint32_t n=word(), pieces=word(), total=0, i;
        uint8_t saved[34];
        assert(n<=1000000&&pieces>0);
        input[0]=0xbc;input[n+1]=0x28;
        assert(fread(input+1,1,n,stdin)==n);
        assert(INIT(c)&&PUSH(c,NULL,0)&&!PUSH(c,NULL,1)&&!FINAL(c,NULL));
#if SIZE_MAX > 0xffffffffu
        assert(!PUSH(c,input+1,((size_t)0xffffffffu)+1u));
#endif
        for(i=0;i<pieces;++i) {
            uint32_t count=word();
            assert(count<=65536 && count<=n-total);
            assert(PUSH(c,input+1+total,count));
            total+=count;
        }
        assert(total==n&&input[0]==0xbc&&input[n+1]==0x28);
        memset(result,0xcd,sizeof(result));
        assert(FINAL(c,result+1));
        assert(result[0]==0xcd&&result[33]==0xcd);
        for (i=0;i<sizeof(result);++i) saved[i]=result[i];
        assert(!FINAL(c,result+1)&&!PUSH(c,NULL,0)&&!memcmp(saved,result,sizeof(result)));
        assert(fwrite(result+1,1,32,stdout)==32);
    }
    assert(fgetc(stdin)==EOF&&!ferror(stdin));
    return 0;
}
