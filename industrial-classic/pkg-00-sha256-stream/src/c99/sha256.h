/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#ifndef SHA256_STREAM_H
#define SHA256_STREAM_H

#include <limits.h>
#include <stddef.h>
#include <stdint.h>

#if CHAR_BIT != 8 || UINT_MAX > 0xffffffffu
#error "SHA-256 requires 8-bit bytes and unsigned int no wider than 32 bits"
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* A context belongs to one stream. Its fields are private to the functions below.
   Initialize before the first update or finalization of each stream. */
typedef struct {
    uint32_t h[8];
    uint32_t lo, hi;
    uint8_t bytes[64];
} sha256_ctx;

/* Return 1 on success. A null context returns 0. */
int sha256_init(sha256_ctx *ctx);

/* Supply n bytes in order, at most 2^32 - 1 per call and 2^61 - 1 in total.
   data may be null for n == 0. Input must be readable and disjoint from ctx.
   Return 1 on success. A null required pointer, length overflow or finalized
   context returns 0 and leaves the context unchanged. */
int sha256_update(sha256_ctx *ctx, const uint8_t *data, size_t n);

/* Pad and finalize once. Supply 32 writable bytes disjoint from ctx.
   Return 1 on success, in canonical big-endian digest order.
   Null pointers or a finalized context return 0 without writing. */
int sha256_final(sha256_ctx *ctx, uint8_t *out);

#ifdef __cplusplus
}
#endif
#endif
