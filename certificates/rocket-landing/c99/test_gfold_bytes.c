/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted checks of the byte formats, lengths and signed word map.
 */
#include "gfold_bytes.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef GFOLD_AFFINE_API
typedef GFoldAffinePacket Packet;
enum { BYTES = GFOLD_AFFINE_RECORD_BYTES, FORMS = 6 };
#else
typedef struct { GFoldCertificate base; } Packet;
enum { BYTES = GFOLD_RECORD_BYTES, FORMS = 3 };
#endif

typedef struct {
    GFoldProblem problem;
    Packet packet;
} Entry;

enum { WORDS = BYTES/8, BUFFER = BYTES+2 };

static void check(int ok, int line)
{
    if (!ok) {
        fprintf(stderr,"Byte comparison failed on line %d\n",line);
        exit(EXIT_FAILURE);
    }
}
#define REQUIRE(p) check((p),__LINE__)

/* Independent word map. No conversion relies on the layout of a struct. */
static int64_t *field(Entry *x, int i)
{
    GFoldProblem *p = &x->problem;
    GFoldCertificate *c = &x->packet.base;
    int64_t *initial[15] = {&p->r0[0],&p->r0[1],&p->r0[2],&p->v0[0],&p->v0[1],
        &p->v0[2],&p->z0,&p->z_dry,&p->g0,&p->amin,&p->amax,&p->p_gs,&p->q_gs,
        &p->p_tilt,&p->q_tilt};
    REQUIRE(i >= 0 && i < WORDS);
    if (i < 15) return initial[i];
    if (i < 111) return &c->u[(i-15)/3][(i-15)%3];
    if (i < 143) return &c->sigma[i-111];
    if (i < 146) return &c->d[i-143];
#ifdef GFOLD_AFFINE_API
    if (i < 149) return &x->packet.direction.left[i-146];
    return &x->packet.direction.right[i-149];
#else
    return NULL;
#endif
}

/* For negative inputs take the nonnegative magnitude of value+1, then
 * complement each base-256 digit. The most negative input is included.
 */
static void independent(uint8_t *out, Entry *x)
{
    int i,j;
    for (i = 0; i < WORDS; ++i) {
        int64_t v = *field(x,i);
        uint64_t n = (uint64_t)(v < 0 ? -(v+1) : v);
        for (j = 7; j >= 0; --j) {
            uint32_t d = (uint32_t)(n%256u);
            out[8*i+j] = (uint8_t)(v < 0 ? 255u-d : d);
            n /= 256u;
        }
        REQUIRE(n == 0);
    }
}

static void equal_bytes(const uint8_t *a, const uint8_t *b, size_t count)
{
    size_t i;
    for (i = 0; i < count; ++i) REQUIRE(a[i] == b[i]);
}

static void equal_words(Entry *a, Entry *b)
{
    int i;
    for (i = 0; i < WORDS; ++i) REQUIRE(*field(a,i) == *field(b,i));
}

static uint32_t encode(uint8_t *out, size_t n, const Entry *x, int form)
{
    const GFoldProblem *p = &x->problem;
    const GFoldCertificate *c = &x->packet.base;
    if (form == 0) return gfold_encode_problem(out,n,p);
    if (form == 1) return gfold_encode_certificate(out,n,c);
    if (form == 2) return gfold_encode_record(out,n,p,c);
#ifdef GFOLD_AFFINE_API
    if (form == 3) return gfold_encode_direction(out,n,&x->packet.direction);
    if (form == 4) return gfold_encode_affine_packet(out,n,&x->packet);
    return gfold_encode_affine_record(out,n,p,&x->packet);
#else
    return GFOLD_BYTES_SIZE;
#endif
}

static uint32_t decode(Entry *x, const uint8_t *in, size_t n, int form)
{
    GFoldProblem *p = &x->problem;
    GFoldCertificate *c = &x->packet.base;
    if (form == 0) return gfold_decode_problem(p,in,n);
    if (form == 1) return gfold_decode_certificate(c,in,n);
    if (form == 2) return gfold_decode_record(p,c,in,n);
#ifdef GFOLD_AFFINE_API
    if (form == 3) return gfold_decode_direction(&x->packet.direction,in,n);
    if (form == 4) return gfold_decode_affine_packet(&x->packet,in,n);
    return gfold_decode_affine_record(p,&x->packet,in,n);
#else
    return GFOLD_BYTES_SIZE;
#endif
}

static void fill(Entry *x, int offset)
{
    const int64_t pattern[10] = {INT64_MIN,INT64_MAX,-1,0,1,-256,256,
        INT64_C(0x0123456789abcdef),-INT64_C(0x0123456789abcdef),INT64_MIN+1};
    int i;
    for (i = 0; i < WORDS; ++i) *field(x,i) = pattern[(offset+i)%10];
}

static void lengths(void)
{
    const size_t size[6] = {120,1048,1168,48,1096,1216};
    const int begin[6] = {0,15,0,146,15,0};
    uint8_t expected[BYTES], original[BUFFER], out[BUFFER];
    Entry x,y,saved;
    int f,i;
    size_t j;
    fill(&x,3);
    independent(expected,&x);
    fill(&saved,8);
    for (i = 0; i < BUFFER; ++i) original[i] = out[i] = 165u;
    for (f = 0; f < FORMS; ++f) {
        size_t n = size[f];
        const uint8_t *src = expected+8*begin[f];
        y = saved;
        REQUIRE(encode(NULL,n,&x,f) == GFOLD_BYTES_NULL);
        REQUIRE(decode(&y,NULL,n,f) == GFOLD_BYTES_NULL);
        for (j = 0; j <= n+2; ++j) {
            size_t wrong = j == n ? SIZE_MAX : j;
            REQUIRE(encode(out+1,wrong,&x,f) == GFOLD_BYTES_SIZE);
            REQUIRE(decode(&y,src,wrong,f) == GFOLD_BYTES_SIZE);
            equal_bytes(out,original,BUFFER);
            equal_words(&y,&saved);
        }
        REQUIRE(encode(out+1,n,&x,f) == GFOLD_BYTES_OK);
        REQUIRE(out[0] == 165u && out[n+1] == 165u);
        equal_bytes(out+1,src,n);
        REQUIRE(decode(&y,out+1,n,f) == GFOLD_BYTES_OK);
        for (i = 0; i < WORDS; ++i) {
            Entry *want = i >= begin[f] && (size_t)(i-begin[f]) < n/8u ? &x : &saved;
            REQUIRE(*field(&y,i) == *field(want,i));
        }
        for (i = 0; i < BUFFER; ++i) out[i] = original[i];
    }
    REQUIRE(gfold_encode_problem(out,120,NULL) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_problem(NULL,out,120) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_certificate(out,1048,NULL) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_certificate(NULL,out,1048) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_record(out,1168,NULL,&x.packet.base) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_record(out,1168,&x.problem,NULL) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_record(NULL,&x.packet.base,out,1168) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_record(&x.problem,NULL,out,1168) == GFOLD_BYTES_NULL);
#ifdef GFOLD_AFFINE_API
    REQUIRE(gfold_encode_direction(out,48,NULL) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_direction(NULL,out,48) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_affine_packet(out,1096,NULL) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_affine_packet(NULL,out,1096) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_affine_record(out,1216,NULL,&x.packet) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_affine_record(out,1216,&x.problem,NULL) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_affine_record(NULL,&x.packet,out,1216) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_decode_affine_record(&x.problem,NULL,out,1216) == GFOLD_BYTES_NULL);
    REQUIRE(gfold_encode_record(out,1216,&x.problem,&x.packet.base) == GFOLD_BYTES_SIZE);
    REQUIRE(gfold_decode_record(&y.problem,&y.packet.base,out,1216) == GFOLD_BYTES_SIZE);
#endif
    equal_bytes(out,original,BUFFER);
}

static void patterns(void)
{
    Entry x,y;
    uint8_t expected[BYTES], raw[BYTES], other[BYTES];
    uint64_t state = UINT64_C(16869373139);
    int i,j;
    for (i = 0; i < 10; ++i) {
        fill(&x,i);
        independent(expected,&x);
        REQUIRE(encode(raw,BYTES,&x,FORMS-1) == GFOLD_BYTES_OK);
        equal_bytes(expected,raw,BYTES);
        REQUIRE(decode(&y,raw,BYTES,FORMS-1) == GFOLD_BYTES_OK);
        equal_words(&x,&y);
    }
    for (i = 0; i < 512; ++i) {
        for (j = 0; j < BYTES; ++j) {
            state = state*UINT64_C(6364136223846793005)+UINT64_C(1442695040888963407);
            raw[j] = (uint8_t)(state >> 56);
        }
        REQUIRE(decode(&x,raw,BYTES,FORMS-1) == GFOLD_BYTES_OK);
        independent(expected,&x);
        equal_bytes(expected,raw,BYTES);
        REQUIRE(encode(other,BYTES,&x,FORMS-1) == GFOLD_BYTES_OK);
        equal_bytes(other,raw,BYTES);
    }
    printf("%d words, %d octets, %d forms, 522 signed and random records\n",
           WORDS,BYTES,FORMS);
}

int main(void)
{
    lengths();
    patterns();
    return EXIT_SUCCESS;
}
