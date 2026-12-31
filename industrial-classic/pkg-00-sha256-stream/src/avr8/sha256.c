/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include "../c99/sha256.h"
#if defined(__AVR_ATmega328P__)
#include <avr/pgmspace.h>
#define TABLE_MEMORY PROGMEM
#define READ_WORD(addr) pgm_read_dword(addr)
#elif defined(__AVR__)
#error "This layout targets the ATmega328P"
#else
/* The host replay reads the same tables through ordinary C pointers. */
#define TABLE_MEMORY
#define READ_WORD(addr) (*(addr))
#endif

/* Handwritten reference implementation for arithmetic model tests.
   The compiler and harness are trusted for execution. The Lean proof
   does not certify compiler output equivalence, hardware constant-time
   behavior or physical memory erasure. */
/* SHA-256 on whole bytes, FIPS 180-4, sections 4 to 6. */
static const uint32_t initial[8] TABLE_MEMORY = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};
static const uint32_t round_word[64] TABLE_MEMORY = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

/* All call sites have 1 <= r <= 31. */
static uint32_t rotr(uint32_t x, unsigned int r) {
    return (x >> (r & 31u)) | (x << ((0u - r) & 31u));
}

static uint32_t load_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) |
           ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
}

static void store_be(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24u);
    p[1] = (uint8_t)(x >> 16u);
    p[2] = (uint8_t)(x >> 8u);
    p[3] = (uint8_t)x;
}

static void compress(sha256_ctx *ctx) {
    uint32_t w[16];
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    unsigned int j;
    for (j = 0; j < 64u; ++j) {
        const unsigned int i = j & 15u;
        uint32_t t1, t2;
        if (j < 16u) {
            w[i] = load_be(ctx->bytes + 4u * i);
        } else {
            const uint32_t x = w[(i + 1u) & 15u];
            const uint32_t y = w[(i + 14u) & 15u];
            const uint32_t s0 = rotr(x, 7u) ^ rotr(x, 18u) ^ (x >> 3u);
            const uint32_t s1 = rotr(y, 17u) ^ rotr(y, 19u) ^ (y >> 10u);
            w[i] += s0 + w[(i + 9u) & 15u] + s1;
        }
        t1 = h + (rotr(e, 6u) ^ rotr(e, 11u) ^ rotr(e, 25u))
             + ((e & f) ^ (~e & g)) + READ_WORD(&round_word[j]) + w[i];
        t2 = (rotr(a, 2u) ^ rotr(a, 13u) ^ rotr(a, 22u))
             + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

int sha256_init(sha256_ctx *ctx) {
    unsigned int i;
    if (ctx == NULL) return 0;
    for (i = 0; i < 8u; ++i) ctx->h[i] = READ_WORD(&initial[i]);
    ctx->lo = 0u;
    ctx->hi = 0u;
    return 1;
}

int sha256_update(sha256_ctx *ctx, const uint8_t *data, size_t n) {
    uint32_t lo, hi;
    unsigned int i;
    if (ctx == NULL || (n != 0u && data == NULL)) return 0;
#if SIZE_MAX > 0xffffffffu
    if (n > 0xffffffffu) return 0;
#endif
    if (ctx->hi > 0x1fffffffu) return 0;
    lo = ctx->lo + (uint32_t)n;
    hi = ctx->hi + (uint32_t)(lo < ctx->lo);
    if (hi > 0x1fffffffu) return 0;
    i = (unsigned int)(ctx->lo & 63u);
    ctx->lo = lo;
    ctx->hi = hi;
    while (n != 0u) {
        ctx->bytes[i++] = *data++;
        --n;
        if (i == 64u) {
            compress(ctx);
            i = 0;
        }
    }
    return 1;
}

int sha256_final(sha256_ctx *ctx, uint8_t *out) {
    unsigned int i;
    if (ctx == NULL || out == NULL || ctx->hi > 0x1fffffffu) return 0;
    i = (unsigned int)(ctx->lo & 63u);
    ctx->bytes[i++] = 0x80u;
    if (i > 56u) {
        while (i < 64u) ctx->bytes[i++] = 0;
        compress(ctx);
        i = 0;
    }
    while (i < 56u) ctx->bytes[i++] = 0;
    store_be(ctx->bytes + 56u, (ctx->hi << 3u) | (ctx->lo >> 29u));
    store_be(ctx->bytes + 60u, ctx->lo << 3u);
    compress(ctx);
    for (i = 0; i < 8u; ++i) store_be(out + 4u * i, ctx->h[i]);
    ctx->hi = 0x80000000u;
    return 1;
}
