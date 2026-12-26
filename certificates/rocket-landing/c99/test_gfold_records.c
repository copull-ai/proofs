/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Hosted test of three-lane decisions. The fixture writer does not use
 * the public encoder. Expected outcomes are set before invoking a voter.
 */
#include "gfold_record_vote.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    uint32_t checks, mask, accepted, disagreements;
} Counts;

typedef struct {
    uint8_t bytes[1217];
} Frame;

typedef uint32_t (*Voter)(const GFoldProblem *, const GFoldRecord *, uint32_t *);

typedef struct {
    size_t size;
    Voter vote;
} Format;

static void check(int ok, int line)
{
    if (!ok) {
        fprintf(stderr,"Record test failed on line %d\n",line);
        exit(EXIT_FAILURE);
    }
}
#define REQUIRE(p) check((p),__LINE__)

/* Repeated division with a nonnegative remainder, even for INT64_MIN. */
static void word(Frame *f, int index, int64_t v)
{
    int i;
    const int64_t sign = v < 0 ? -1 : 0;
    REQUIRE(index >= 0 && index < 152);
    for (i = 7; i >= 0; --i) {
        int64_t r = v%256;
        v = v/256-(r < 0);
        f->bytes[8*index+i] = (uint8_t)(r < 0 ? r+256 : r);
    }
    REQUIRE(v == sign);
}

static void prefix(Frame *f, const GFoldProblem *p)
{
    int i;
    const int64_t values[15] = {
        p->r0[0],p->r0[1],p->r0[2],p->v0[0],p->v0[1],p->v0[2],
        p->z0,p->z_dry,p->g0,p->amin,p->amax,p->p_gs,p->q_gs,p->p_tilt,p->q_tilt
    };
    for (i = 0; i < 15; ++i) word(f,i,values[i]);
}

static void vertical(Frame *f, GFoldProblem *p)
{
    const GFoldProblem model = {{0,0,INT64_C(51200000000)}, {0,0,-320000000},
        0,-600000000,10000000,8000000,20000000,1,1,966,1000};
    int i;
    *p = model;
    for (i = 0; i < 1217; ++i) f->bytes[i] = 0;
    prefix(f,p);
    for (i = 0; i < 32; ++i) {
        word(f,17+3*i,12000000);
        word(f,111+i,12000000);
    }
    word(f,145,1000000);
    word(f,148,1000000);
    word(f,151,1000000);
}

static void expect(Counts *s, Format fmt, const GFoldProblem *p,
                   const GFoldRecord row[3], uint32_t status, uint32_t lane)
{
    uint32_t chosen = 2;
    const uint32_t got = fmt.vote(p,row,&chosen);
    ++s->checks;
    if (got != status || chosen != lane) {
        fprintf(stderr,"Check %" PRIu32 ", expected (%" PRIu32 ",%" PRIu32
                "), got (%" PRIu32 ",%" PRIu32 ")\n",
                s->checks,status,lane,got,chosen);
        exit(EXIT_FAILURE);
    }
    REQUIRE(got <= GFOLD_NO_MAJORITY);
    s->mask |= UINT32_C(1) << got;
    s->accepted += got == GFOLD_OK;
    s->disagreements += got == GFOLD_NO_MAJORITY;
}

/* The trusted problem and both frame prefixes change together here. */
static void statuses(Counts *s, Format fmt)
{
    uint32_t status;
    for (status = 0; status < GFOLD_NO_MAJORITY; ++status) {
        GFoldProblem p;
        Frame f,twin;
        GFoldRecord row[3] = {{NULL,SIZE_MAX},{f.bytes,fmt.size},{twin.bytes,fmt.size}};
        vertical(&f,&p);
        switch (status) {
        case GFOLD_OK: break;
        case GFOLD_NULL:
            expect(s,fmt,NULL,row,GFOLD_NULL,GFOLD_NO_LANE);
            expect(s,fmt,&p,NULL,GFOLD_NULL,GFOLD_NO_LANE);
            REQUIRE(fmt.vote(&p,row,NULL) == GFOLD_NULL);
            continue;
        case GFOLD_STATE_RANGE: p.v0[0] = INT64_MIN; break;
        case GFOLD_LOG_RANGE: p.z_dry = INT64_MAX; break;
        case GFOLD_PARAMETER_RANGE: p.g0 = 0; break;
        case GFOLD_RATIO_RANGE: p.q_tilt = p.p_tilt; break;
        case GFOLD_DUAL_RANGE: word(&f,145,INT64_MIN); break;
        case GFOLD_DUAL_BALL: word(&f,143,1); break;
        case GFOLD_GROUND: p.r0[2] = -1; break;
        case GFOLD_GLIDE: p.r0[0] = p.r0[2]+1; break;
        case GFOLD_CONTROL_RANGE: word(&f,17,INT64_MAX); break;
        case GFOLD_SIGMA_RANGE: word(&f,111,0); break;
        case GFOLD_CONE: word(&f,111,11999999); break;
        case GFOLD_SLACK: word(&f,111,12000001); break;
        case GFOLD_TILT: word(&f,16,12000000); word(&f,17,0); break;
        case GFOLD_LINEAR_MIN: p.amin = 12000001; break;
        case GFOLD_LINEAR_MAX: p.amax = 11999999; break;
        case GFOLD_FORCE_MIN: p.amin = 11200000; break;
        case GFOLD_FORCE_MAX:
            p.amax = 12000000;
            word(&f,20,12000001);
            word(&f,112,12000001);
            break;
        case GFOLD_DRY: p.z_dry = -383999999; break;
        case GFOLD_TERMINAL_POSITION: ++p.r0[2]; break;
        case GFOLD_TERMINAL_VELOCITY:
            --p.v0[2];
            p.r0[2] += 320;
            break;
        case GFOLD_DUAL_SIGN: word(&f,145,0); break;
        case GFOLD_GAP:
            word(&f,145,999900);
            word(&f,148,999900);
            word(&f,151,999900);
            break;
        default: REQUIRE(0);
        }
        prefix(&f,&p);
        twin = f;
        expect(s,fmt,&p,row,status,status == GFOLD_OK ? 1u : GFOLD_NO_LANE);
        row[1].size = fmt.size-1;
        expect(s,fmt,&p,row,GFOLD_NO_MAJORITY,GFOLD_NO_LANE);
    }
}

/* Each identical pair passes all discrete checks. Only the separate
 * interval check catches the indicated violation. Integrate backward
 * from the terminal origin so all position and velocity nodes agree. */
static void holds(Counts *s, Format fmt)
{
    const uint32_t decisions[4] = {GFOLD_GROUND,GFOLD_GLIDE,GFOLD_FORCE_MIN,GFOLD_FORCE_MAX};
    int mode;
    for (mode = 0; mode < 4; ++mode) {
        GFoldProblem p;
        Frame a,b;
        const GFoldRecord row[3] = {{a.bytes,fmt.size},{NULL,0},{b.bytes,fmt.size}};
        int k,i;
        vertical(&a,&p);
        p.r0[2] = p.v0[2] = 0;
        p.amin = 7000000;
        if (mode == 2) {
            p.g0 = 9000000;
            p.amin = 8712000;
        } else if (mode == 3) {
            p.g0 = 9000000;
            p.amin = 6000000;
            p.amax = 10100000;
        }
        for (k = 31; k >= 0; --k) {
            int64_t u[3] = {0,0,0};
            if (mode < 2) {
                u[0] = mode;
                u[2] = p.g0+mode+(k == 29 ? 7 : (k == 30 ? -3 : (k == 31 ? 1 : 0)));
            } else if (mode == 2) {
                u[2] = k < 16 ? 9375000 : (k == 31 ? 9900000 : 10000000);
            } else {
                u[0] = k < 15;
                u[2] = k == 15 ? 10100001 : 10000000;
            }
            word(&a,111+k,u[2]+u[0]);
            for (i = 0; i < 3; ++i) {
                const int64_t acc = u[i]-(i == 2 ? p.g0 : 0);
                word(&a,15+3*k+i,u[i]);
                p.r0[i] += 25*acc-10*p.v0[i];
                p.v0[i] -= 5*acc;
            }
        }
        prefix(&a,&p);
        b = a;
        expect(s,fmt,&p,row,decisions[mode],GFOLD_NO_LANE);
    }
}

/* Every two-octet length appears once in each lane. The buffer remains
 * readable for every advertised length, including the long cases. */
static void lengths(Counts *s, Format fmt)
{
    static uint8_t full[65536];
    Frame f;
    GFoldProblem p;
    size_t k;
    uint32_t n;
    vertical(&f,&p);
    for (k = 0; k < fmt.size; ++k) full[k] = f.bytes[k];
    for (n = 0; n < UINT32_C(65536); ++n) {
        const GFoldRecord missing = {NULL,(size_t)n};
        const GFoldRecord trusted = {f.bytes,fmt.size};
        const GFoldRecord probe = {full,(size_t)n};
        const GFoldRecord row[4][3] = {
            {probe,trusted,missing}, {missing,probe,trusted},
            {trusted,missing,probe}, {probe,probe,missing}
        };
        int j;
        for (j = 0; j < 4; ++j) {
            if (n == fmt.size) expect(s,fmt,&p,row[j],GFOLD_OK,j == 1 ? 1u : 0u);
            else expect(s,fmt,&p,row[j],GFOLD_NO_MAJORITY,GFOLD_NO_LANE);
        }
    }
}

/* Replace the low 16 bits of the final direction word in two matching
 * frames. The vertical trajectory gives an independent threshold. */
static void endings(Counts *s, Format fmt)
{
    Frame original,a,b;
    GFoldProblem p;
    const GFoldRecord row[3] = {{a.bytes,fmt.size},{b.bytes,fmt.size},{original.bytes,fmt.size}};
    uint32_t n;
    vertical(&original,&p);
    a = b = original;
    for (n = 0; n < UINT32_C(65536); ++n) {
        const uint32_t d = UINT32_C(983040)+n;
        const uint32_t limit = fmt.size == 1168u ? 999901u : 999801u;
        uint32_t want = d > 1000000u ? GFOLD_DUAL_RANGE :
                        (d >= limit ? GFOLD_OK : GFOLD_GAP);
        a.bytes[fmt.size-2] = (uint8_t)(n/256);
        a.bytes[fmt.size-1] = (uint8_t)(n%256);
        b = a;
        expect(s,fmt,&p,row,want,want == GFOLD_OK ? 0u : GFOLD_NO_LANE);
    }
}

/* A change that touches the last problem octet makes the prefix
 * disagree. A change only to the sign octet of the first command
 * gives an out-of-range control, even with a matching pair. */
static void junction(Counts *s, Format fmt)
{
    Frame f,a,b;
    GFoldProblem p;
    const GFoldRecord row[3] = {{f.bytes,fmt.size},{a.bytes,fmt.size},{b.bytes,fmt.size}};
    uint32_t n;
    vertical(&f,&p);
    a = b = f;
    for (n = 0; n < UINT32_C(65536); ++n) {
        uint32_t status;
        a.bytes[119] = (uint8_t)(n/256);
        a.bytes[120] = (uint8_t)(n%256);
        b = a;
        if (n/256 != 232u) status = GFOLD_NO_MAJORITY;
        else status = n%256 ? GFOLD_CONTROL_RANGE : GFOLD_OK;
        expect(s,fmt,&p,row,status,status == GFOLD_OK ? 0u : GFOLD_NO_LANE);
    }
}

/* Identical bit changes in two octets cancel under a parity reduction.
 * Exercise every adjacent pair within each part and also its two ends.
 * Equality of whole strings must detect both changes. */
static void paired_changes(Counts *s, Format fmt)
{
    GFoldProblem p;
    Frame good,twin,bad;
    const GFoldRecord a = {good.bytes,fmt.size}, b = {twin.bytes,fmt.size};
    const GFoldRecord c = {bad.bytes,fmt.size}, missing = {NULL,0};
    const GFoldRecord rows[3][3] = {{c,a,b},{a,c,missing},{c,c,a}};
    size_t i;
    vertical(&good,&p);
    twin = bad = good;
    for (i = 0; i < fmt.size; ++i) {
        const size_t j = i == 119u ? 0u : (i+1 == fmt.size ? 120u : i+1);
        int bit;
        for (bit = 0; bit < 8; ++bit) {
            const uint8_t mask = (uint8_t)(1u << bit);
            bad.bytes[i] ^= mask;
            bad.bytes[j] ^= mask;
            expect(s,fmt,&p,rows[0],GFOLD_OK,1u);
            expect(s,fmt,&p,rows[1],GFOLD_NO_MAJORITY,GFOLD_NO_LANE);
            if (i < 120u) expect(s,fmt,&p,rows[2],GFOLD_NO_MAJORITY,GFOLD_NO_LANE);
            bad.bytes[i] ^= mask;
            bad.bytes[j] ^= mask;
        }
    }
}

/* Classes 0,1,2 are valid and distinct. Classes 3,4,5 are eligible
 * but fail different numerical checks. The remaining classes cannot
 * participate in agreement. Determine the expected result by counting
 * multiplicities before choosing the earliest copy of the majority. */
static void triples(Counts *s, Format fmt)
{
    enum { TYPES = 16, ELIGIBLE = 6 };
    const uint32_t decisions[ELIGIBLE] = {GFOLD_OK,GFOLD_OK,GFOLD_OK,
        GFOLD_CONE,GFOLD_DUAL_SIGN,GFOLD_GAP};
    GFoldProblem p;
    Frame f[TYPES];
    GFoldRecord item[TYPES];
    int i,j,k;
    for (i = 0; i < TYPES; ++i) {
        vertical(&f[i],&p);
        item[i].data = f[i].bytes;
        item[i].size = fmt.size;
    }
    word(&f[1],145,999999);
    word(&f[2],145,999998);
    word(&f[3],111,11999999);
    word(&f[4],145,0);
    word(&f[5],145,999900);
    word(&f[5],148,999900);
    word(&f[5],151,999900);
    word(&f[6],9,8000001);
    word(&f[7],14,999);
    item[8].size = fmt.size-1;
    item[9].size = fmt.size+1;
    item[10].size = 0;
    item[11].size = fmt.size == 1216u ? 1168u : 1216u;
    item[12].data = NULL;
    item[13].data = NULL;
    item[13].size = SIZE_MAX;
    for (i = 0; i < 1217; ++i) {
        f[14].bytes[i] = 0;
        f[15].bytes[i] = 255;
    }
    for (i = 0; i < TYPES; ++i) {
        for (j = 0; j < TYPES; ++j) {
            for (k = 0; k < TYPES; ++k) {
                const GFoldRecord row[3] = {item[i],item[j],item[k]};
                uint32_t status = GFOLD_NO_MAJORITY, lane = GFOLD_NO_LANE;
                int label;
                for (label = 0; label < ELIGIBLE; ++label) {
                    const int count = (i == label)+(j == label)+(k == label);
                    if (count >= 2) {
                        status = decisions[label];
                        if (status == GFOLD_OK) lane = i == label ? 0u : 1u;
                    }
                }
                expect(s,fmt,&p,row,status,lane);
            }
        }
    }
}

int main(void)
{
    const Format formats[2] = {
        {1168,gfold_vote_records_continuous},
        {1216,gfold_vote_affine_records_continuous}
    };
    int i;
    for (i = 0; i < 2; ++i) {
        Counts s = {0,0,0,0};
        const Format fmt = formats[i];
        statuses(&s,fmt);
        holds(&s,fmt);
        lengths(&s,fmt);
        endings(&s,fmt);
        junction(&s,fmt);
        triples(&s,fmt);
        paired_changes(&s,fmt);
        REQUIRE(s.mask == UINT32_C(33554431));
        printf("%u octets, %" PRIu32 " decisions, %" PRIu32 " accepted, %"
               PRIu32 " no majority, status mask %08" PRIx32 "\n",
               (unsigned)fmt.size,s.checks,s.accepted,s.disagreements,s.mask);
    }
    puts("PASS");
    return EXIT_SUCCESS;
}
