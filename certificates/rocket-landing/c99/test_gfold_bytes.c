/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted test and binary record generator. Run without arguments for
 * tests. The single-letter modes b and a write six sample records. With
 * GFOLD_WITH_SYMMETRIC, mode s writes two nonconstant affine records.
 */
#include "gfold_bytes.h"
#include "gfold_record_vote.h"
#include "gfold_int_solver.h"
#include "gfold_example.h"
#ifdef GFOLD_WITH_SYMMETRIC
#include "gfold_symmetric.h"
#endif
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

static void example(Entry *x, int index)
{
    GFoldProblem *p = &x->problem;
    GFoldCertificate *c = &x->packet.base;
    GFoldSolverReport r;
    gfold_default_problem(p);
#ifdef GFOLD_WITH_SYMMETRIC
    if (index >= 6) {
        p->v0[1] = (index == 6 ? 20 : -20)*GFOLD_S;
        REQUIRE(gfold_symmetric_recover_affine(p,c,&x->packet.direction) ==
                GFOLD_SYMMETRIC_FOUND);
        REQUIRE(gfold_flight_gate_continuous(p,c) == GFOLD_GAP);
        REQUIRE(gfold_flight_gate_affine_continuous(p,c,&x->packet.direction) ==
                GFOLD_OK);
        return;
    }
#endif
    REQUIRE(index >= 0 && index < 6);
    if (index == 1 || index == 2) p->v0[1] = 4*GFOLD_S;
    if (index == 2) {
        p->r0[2] = INT64_C(46400000000);
        p->amin = 4749980;
        p->amax = 11874950;
    }
    if (index >= 3) {
        p->r0[0] = INT64_C(16834150400);
        p->r0[1] = INT64_C(7350528000);
        p->r0[2] = INT64_C(198889267200);
        p->v0[0] = -90823680;
        p->v0[1] = index == 3 ? -39657600 : (index == 4 ? -23657600 : -55657600);
        p->v0[2] = -858378240;
    }
    REQUIRE(gfold_int_solve(p,c,&r) == GFOLD_SOLVED);
    REQUIRE(gfold_flight_gate_continuous(p,c) == GFOLD_OK);
#ifdef GFOLD_AFFINE_API
    {
        int i;
        for (i = 0; i < 3; ++i) {
            x->packet.direction.left[i] = c->d[i];
            x->packet.direction.right[i] = c->d[i];
        }
        REQUIRE(gfold_flight_gate_affine_continuous(p,c,&x->packet.direction) ==
                GFOLD_OK);
    }
#endif
}

static uint32_t vote_packets(const GFoldProblem *p, const Packet *a, const Packet *b,
                             const Packet *c, uint32_t *chosen)
{
#ifdef GFOLD_AFFINE_API
    return gfold_flight_vote_affine_continuous(p,a,b,c,chosen);
#else
    return gfold_flight_vote_continuous(p,a ? &a->base : NULL,b ? &b->base : NULL,
                                       c ? &c->base : NULL,chosen);
#endif
}

static uint32_t vote_records(const GFoldProblem *p, const GFoldRecord r[3],
                             uint32_t *chosen)
{
#ifdef GFOLD_AFFINE_API
    return gfold_vote_affine_records_continuous(p,r,chosen);
#else
    return gfold_vote_records_continuous(p,r,chosen);
#endif
}

/* The trusted problem is unchanged while a single replica changes. */
static void mutations(void)
{
    Entry good,copy,changed;
    uint8_t raw[BYTES], pristine[BYTES], twin[BYTES], other[BYTES];
    const GFoldRecord a = {pristine,BYTES}, b = {twin,BYTES};
    const GFoldRecord c = {raw,BYTES}, missing = {NULL,0};
    const GFoldProblem *p = &good.problem;
    int i,bit;
    example(&good,0);
    REQUIRE(encode(pristine,BYTES,&good,FORMS-1) == GFOLD_BYTES_OK);
    REQUIRE(decode(&copy,pristine,BYTES,FORMS-1) == GFOLD_BYTES_OK);
    REQUIRE(encode(twin,BYTES,&copy,FORMS-1) == GFOLD_BYTES_OK);
    equal_words(&copy,&good);
    equal_bytes(pristine,twin,BYTES);
    for (i = 0; i < BYTES; ++i) raw[i] = pristine[i];
    for (i = 0; i < BYTES; ++i) {
        for (bit = 0; bit < 8; ++bit) {
            const uint8_t mask = (uint8_t)(1u << bit);
            const GFoldRecord r[5][3] = {
                {c,a,b}, {a,c,b}, {a,b,c}, {a,c,missing}, {c,c,a}
            };
            uint32_t lane;
            int k;
            raw[i] ^= mask;
            REQUIRE(decode(&changed,raw,BYTES,FORMS-1) == GFOLD_BYTES_OK);
            independent(other,&changed);
            equal_bytes(other,raw,BYTES);
            REQUIRE(*field(&changed,i/8) != *field(&good,i/8));
            for (k = 0; k < 3; ++k) {
                lane = GFOLD_NO_LANE;
                REQUIRE(vote_records(p,r[k],&lane) == GFOLD_OK);
                REQUIRE(lane == (k == 0 ? 1u : 0u));
            }
            lane = 0;
            REQUIRE(vote_records(p,r[3],&lane) == GFOLD_NO_MAJORITY);
            REQUIRE(lane == GFOLD_NO_LANE);
            if ((size_t)i < GFOLD_PROBLEM_BYTES) {
                lane = 0;
                REQUIRE(vote_records(p,r[4],&lane) == GFOLD_NO_MAJORITY);
                REQUIRE(lane == GFOLD_NO_LANE);
            } else {
                const Packet *u = &good.packet, *v = &copy.packet, *w = &changed.packet;
                const Packet *t[4][3] = {{w,u,v},{u,w,v},{u,v,w},{u,w,NULL}};
                for (k = 0; k < 3; ++k) {
                    lane = GFOLD_NO_LANE;
                    REQUIRE(vote_packets(p,t[k][0],t[k][1],t[k][2],&lane) == GFOLD_OK);
                    REQUIRE(lane == (k == 0 ? 1u : 0u));
                }
                lane = 0;
                REQUIRE(vote_packets(p,u,w,NULL,&lane) == GFOLD_NO_MAJORITY);
                REQUIRE(lane == GFOLD_NO_LANE);
                /* An altered majority must still pass the same numerical gate. */
                {
                    uint32_t left = 0, right = 0;
                    uint32_t packet_status = vote_packets(p,w,w,u,&left);
                    uint32_t record_status = vote_records(p,r[4],&right);
                    REQUIRE(packet_status == record_status);
                    REQUIRE(left == right);
                    REQUIRE(left == (packet_status == GFOLD_OK ? 0u : GFOLD_NO_LANE));
                }
            }
            raw[i] ^= mask;
        }
    }
    equal_bytes(pristine,raw,BYTES);
    printf("%d problem bits, %d packet bits, single-bit changes in all lanes\n",
           8*(int)GFOLD_PROBLEM_BYTES,8*(BYTES-(int)GFOLD_PROBLEM_BYTES));
}

static void ballot_errors(void)
{
    Entry x;
    uint8_t raw[BUFFER];
    GFoldRecord r[3] = {{raw,BYTES},{raw,BYTES},{NULL,0}};
    uint32_t lane = 0;
    size_t i;
    example(&x,0);
    REQUIRE(encode(raw,BYTES,&x,FORMS-1) == GFOLD_BYTES_OK);
    raw[BYTES] = 0;
    raw[BYTES+1] = 0;
    REQUIRE(vote_records(NULL,r,&lane) == GFOLD_NULL && lane == GFOLD_NO_LANE);
    lane = 0;
    REQUIRE(vote_records(&x.problem,NULL,&lane) == GFOLD_NULL && lane == GFOLD_NO_LANE);
    REQUIRE(vote_records(&x.problem,r,NULL) == GFOLD_NULL);
    for (i = 0; i <= BUFFER; ++i) {
        uint32_t status;
        r[0].size = i;
        lane = 2;
        status = vote_records(&x.problem,r,&lane);
        if (i == BYTES) REQUIRE(status == GFOLD_OK && lane == 0u);
        else REQUIRE(status == GFOLD_NO_MAJORITY && lane == GFOLD_NO_LANE);
    }
    r[0].size = BYTES;
#ifdef GFOLD_AFFINE_API
    REQUIRE(gfold_vote_records_continuous(&x.problem,r,&lane) == GFOLD_NO_MAJORITY);
    REQUIRE(lane == GFOLD_NO_LANE);
    r[0].size = r[1].size = GFOLD_RECORD_BYTES;
    REQUIRE(gfold_vote_records_continuous(&x.problem,r,&lane) == GFOLD_OK && lane == 0u);
    REQUIRE(vote_records(&x.problem,r,&lane) == GFOLD_NO_MAJORITY);
    REQUIRE(lane == GFOLD_NO_LANE);
    r[0].size = r[1].size = BYTES;
    x.packet.direction.right[2] = INT64_MIN;
#else
    x.packet.base.d[2] = INT64_MIN;
#endif
    REQUIRE(encode(raw,BYTES,&x,FORMS-1) == GFOLD_BYTES_OK);
    lane = 0;
    REQUIRE(vote_records(&x.problem,r,&lane) == GFOLD_DUAL_RANGE);
    REQUIRE(lane == GFOLD_NO_LANE);
}

static void records(int mode)
{
    int first = mode == 's' ? 6 : 0;
    int last = mode == 's' ? 8 : 6;
    int i;
    for (i = first; i < last; ++i) {
        Entry x,y;
        uint8_t raw[BYTES], expected[BYTES], base[GFOLD_RECORD_BYTES];
        const GFoldRecord r[3] = {{NULL,0},{raw,BYTES},{expected,BYTES}};
        uint32_t lane = GFOLD_NO_LANE;
        example(&x,i);
        independent(expected,&x);
        REQUIRE(encode(raw,BYTES,&x,FORMS-1) == GFOLD_BYTES_OK);
        equal_bytes(expected,raw,BYTES);
        REQUIRE(decode(&y,raw,BYTES,FORMS-1) == GFOLD_BYTES_OK);
        equal_words(&x,&y);
        REQUIRE(encode(base,GFOLD_RECORD_BYTES,&x,2) == GFOLD_BYTES_OK);
        equal_bytes(base,raw,GFOLD_RECORD_BYTES);
        REQUIRE(vote_records(&x.problem,r,&lane) == GFOLD_OK && lane == 1u);
        if (mode == 'b') REQUIRE(fwrite(base,1,sizeof base,stdout) == sizeof base);
        else if (mode > 0) REQUIRE(fwrite(raw,1,sizeof raw,stdout) == sizeof raw);
    }
}

int main(int argc, char **argv)
{
    if (argc == 1) {
        lengths();
        patterns();
        mutations();
        ballot_errors();
        records(0);
#ifdef GFOLD_WITH_SYMMETRIC
        {
            Entry x;
            example(&x,6);
            example(&x,7);
        }
#endif
        puts("PASS");
    } else {
        int valid;
        if (argc != 2 || !argv[1][0] || argv[1][1]) return EXIT_FAILURE;
        valid = argv[1][0] == 'b';
#ifdef GFOLD_AFFINE_API
        valid |= argv[1][0] == 'a';
#endif
#ifdef GFOLD_WITH_SYMMETRIC
        valid |= argv[1][0] == 's';
#endif
        if (!valid) return EXIT_FAILURE;
        records(argv[1][0]);
    }
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
