/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#include "gfold_bytes.h"
#include <limits.h>

#if CHAR_BIT != 8 || GFOLD_N != 32
#error This encoding requires eight-bit bytes and 32 intervals.
#endif

/* Conversion to the unsigned type takes the residue modulo 2^64. */
static void put(uint8_t *out, int64_t value)
{
    uint64_t n = (uint64_t)value;
    int i;
    for (i = 7; i >= 0; --i) {
        out[i] = (uint8_t)(n & UINT64_C(255));
        n >>= 8;
    }
}

/* Both casts to the signed type have arguments in [0,INT64_MAX].
 * At the most negative input the subtraction gives exactly INT64_MIN.
 */
static int64_t get(const uint8_t *in)
{
    uint64_t n = 0;
    int i;
    for (i = 0; i < 8; ++i) n = (n << 8) | (uint64_t)in[i];
    if (n <= (uint64_t)INT64_MAX) return (int64_t)n;
    return -INT64_C(1) - (int64_t)(UINT64_MAX-n);
}

static void write_vector(uint8_t *out, const int64_t x[3])
{
    int i;
    for (i = 0; i < 3; ++i) put(out+8*i,x[i]);
}

static void read_vector(int64_t x[3], const uint8_t *in)
{
    int i;
    for (i = 0; i < 3; ++i) x[i] = get(in+8*i);
}

static void write_problem(uint8_t *out, const GFoldProblem *p)
{
    write_vector(out,p->r0);
    write_vector(out+24,p->v0);
    put(out+48,p->z0);
    put(out+56,p->z_dry);
    put(out+64,p->g0);
    put(out+72,p->amin);
    put(out+80,p->amax);
    put(out+88,p->p_gs);
    put(out+96,p->q_gs);
    put(out+104,p->p_tilt);
    put(out+112,p->q_tilt);
}

static void read_problem(GFoldProblem *p, const uint8_t *in)
{
    read_vector(p->r0,in);
    read_vector(p->v0,in+24);
    p->z0 = get(in+48);
    p->z_dry = get(in+56);
    p->g0 = get(in+64);
    p->amin = get(in+72);
    p->amax = get(in+80);
    p->p_gs = get(in+88);
    p->q_gs = get(in+96);
    p->p_tilt = get(in+104);
    p->q_tilt = get(in+112);
}

static void write_certificate(uint8_t *out, const GFoldCertificate *c)
{
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        write_vector(out+24*k,c->u[k]);
        put(out+768+8*k,c->sigma[k]);
    }
    write_vector(out+1024,c->d);
}

static void read_certificate(GFoldCertificate *c, const uint8_t *in)
{
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        read_vector(c->u[k],in+24*k);
        c->sigma[k] = get(in+768+8*k);
    }
    read_vector(c->d,in+1024);
}

uint32_t gfold_encode_problem(uint8_t *out, size_t size, const GFoldProblem *p)
{
    if (!out || !p) return GFOLD_BYTES_NULL;
    if (size != GFOLD_PROBLEM_BYTES) return GFOLD_BYTES_SIZE;
    write_problem(out,p);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_decode_problem(GFoldProblem *p, const uint8_t *in, size_t size)
{
    if (!p || !in) return GFOLD_BYTES_NULL;
    if (size != GFOLD_PROBLEM_BYTES) return GFOLD_BYTES_SIZE;
    read_problem(p,in);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_encode_certificate(uint8_t *out, size_t size, const GFoldCertificate *c)
{
    if (!out || !c) return GFOLD_BYTES_NULL;
    if (size != GFOLD_CERTIFICATE_BYTES) return GFOLD_BYTES_SIZE;
    write_certificate(out,c);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_decode_certificate(GFoldCertificate *c, const uint8_t *in, size_t size)
{
    if (!c || !in) return GFOLD_BYTES_NULL;
    if (size != GFOLD_CERTIFICATE_BYTES) return GFOLD_BYTES_SIZE;
    read_certificate(c,in);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_encode_record(uint8_t *out, size_t size, const GFoldProblem *p,
                             const GFoldCertificate *c)
{
    if (!out || !p || !c) return GFOLD_BYTES_NULL;
    if (size != GFOLD_RECORD_BYTES) return GFOLD_BYTES_SIZE;
    write_problem(out,p);
    write_certificate(out+GFOLD_PROBLEM_BYTES,c);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_decode_record(GFoldProblem *p, GFoldCertificate *c,
                             const uint8_t *in, size_t size)
{
    if (!p || !c || !in) return GFOLD_BYTES_NULL;
    if (size != GFOLD_RECORD_BYTES) return GFOLD_BYTES_SIZE;
    read_problem(p,in);
    read_certificate(c,in+GFOLD_PROBLEM_BYTES);
    return GFOLD_BYTES_OK;
}

#ifdef GFOLD_AFFINE_API
static void write_direction(uint8_t *out, const GFoldAffineDirection *d)
{
    write_vector(out,d->left);
    write_vector(out+24,d->right);
}

static void read_direction(GFoldAffineDirection *d, const uint8_t *in)
{
    read_vector(d->left,in);
    read_vector(d->right,in+24);
}

static void write_affine(uint8_t *out, const GFoldAffinePacket *c)
{
    write_certificate(out,&c->base);
    write_direction(out+GFOLD_CERTIFICATE_BYTES,&c->direction);
}

static void read_affine(GFoldAffinePacket *c, const uint8_t *in)
{
    read_certificate(&c->base,in);
    read_direction(&c->direction,in+GFOLD_CERTIFICATE_BYTES);
}

uint32_t gfold_encode_direction(uint8_t *out, size_t size, const GFoldAffineDirection *d)
{
    if (!out || !d) return GFOLD_BYTES_NULL;
    if (size != GFOLD_DIRECTION_BYTES) return GFOLD_BYTES_SIZE;
    write_direction(out,d);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_decode_direction(GFoldAffineDirection *d, const uint8_t *in, size_t size)
{
    if (!d || !in) return GFOLD_BYTES_NULL;
    if (size != GFOLD_DIRECTION_BYTES) return GFOLD_BYTES_SIZE;
    read_direction(d,in);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_encode_affine_packet(uint8_t *out, size_t size, const GFoldAffinePacket *c)
{
    if (!out || !c) return GFOLD_BYTES_NULL;
    if (size != GFOLD_AFFINE_PACKET_BYTES) return GFOLD_BYTES_SIZE;
    write_affine(out,c);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_decode_affine_packet(GFoldAffinePacket *c, const uint8_t *in, size_t size)
{
    if (!c || !in) return GFOLD_BYTES_NULL;
    if (size != GFOLD_AFFINE_PACKET_BYTES) return GFOLD_BYTES_SIZE;
    read_affine(c,in);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_encode_affine_record(uint8_t *out, size_t size, const GFoldProblem *p,
                                    const GFoldAffinePacket *c)
{
    if (!out || !p || !c) return GFOLD_BYTES_NULL;
    if (size != GFOLD_AFFINE_RECORD_BYTES) return GFOLD_BYTES_SIZE;
    write_problem(out,p);
    write_affine(out+GFOLD_PROBLEM_BYTES,c);
    return GFOLD_BYTES_OK;
}

uint32_t gfold_decode_affine_record(GFoldProblem *p, GFoldAffinePacket *c,
                                    const uint8_t *in, size_t size)
{
    if (!p || !c || !in) return GFOLD_BYTES_NULL;
    if (size != GFOLD_AFFINE_RECORD_BYTES) return GFOLD_BYTES_SIZE;
    read_problem(p,in);
    read_affine(c,in+GFOLD_PROBLEM_BYTES);
    return GFOLD_BYTES_OK;
}
#endif
