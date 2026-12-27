/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * degree_sensitivity_cert.c -- integer verifier of sensitivity records of Boolean functions of a
 * fixed degree.  ISO C99, integers only: no floating point, no allocation, no input.
 *
 * A Boolean function on the cube {0,1}^n is one multilinear integer polynomial; B_d is the largest
 * sensitivity of a function of degree at most d.  A master (d, s) is a polynomial of degree at most
 * d with values 0, 1 on the cube, value 0 at the origin and value 1 at s unit points, so B_d >= s.
 * The Lean file proves the composition law: an outer master whose monomials weigh at most D when
 * the variable k counts for the degree of the k-th inner master, composed with inner masters on
 * disjoint blocks, is a master (D, sum of the inner s).  Checked here, in integers:
 *   (1) the four outer functions are Boolean on the whole cube, 0 at the origin, 1 at the units;
 *       every sum and product is one step acc + c * m of the first word kernel of the Lean proof
 *       and every difference of the Mobius transforms is one step hi - lo of the second (their
 *       unmodified `lean -c` slice below), with wrap-around;
 *   (2) the weighted degree of every monomial for every record;
 *   (3) the monomial table is the integer Mobius transform of the truth table (real degree);
 *   (4) the alternating sums over all subcubes of dimension degree + 1 vanish (the definition);
 *   (5) the records B_2 >= 3, ..., B_16 >= 84: sizes add up, inner masters are earlier records;
 *   (6) the records with 13, 18 and 22 variables are expanded in full and checked directly:
 *       Boolean, real degree at most d, sensitivity s at the origin;
 *   (7) all records at the origin, at their unit points and at pseudo-random points;
 *   (8) s^8 < d^13 for every record that is not on the tower (d, s) = (3^k, 6^k); since
 *       3^13 < 6^8 this says s < d^(13/8) < d^(log_3 6): none of them exceeds the exponent log_3 6;
 *   (9) B_1 = 1 and B_2 = 3 by exhaustion over all functions of 2 and 4 variables;
 *  (10) K P(x) - (K - 1) P(x) run through the kernel returns P(x) although K P(x) wraps around.
 * Twenty-nine damaged certificates must be rejected, and one control must be accepted.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* ---- begin: unmodified scalar slice of the Lean kernels ---- */
/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Zero-axiom Lean 4.36.0 proofs: https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) { return a - b; }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#define COPULL_Q_l_DegSens_stepPolyWord static inline
#define COPULL_Q_l_DegSens_stepMobiusWord static inline
COPULL_Q_l_DegSens_stepPolyWord uint64_t l_DegSens_stepPolyWord(uint64_t v_acc_222_, uint64_t v_c_223_, uint64_t v_m_224_){
_start:
{
uint64_t v___x_225_; uint64_t v___x_226_; 
v___x_225_ = lean_uint64_mul(v_c_223_, v_m_224_);
v___x_226_ = lean_uint64_add(v_acc_222_, v___x_225_);
return v___x_226_;
}
}
COPULL_Q_l_DegSens_stepMobiusWord uint64_t l_DegSens_stepMobiusWord(uint64_t v_hi_235_, uint64_t v_lo_236_){
_start:
{
uint64_t v___x_237_; 
v___x_237_ = lean_uint64_sub(v_hi_235_, v_lo_236_);
return v___x_237_;
}
}
#undef COPULL_Q_l_DegSens_stepPolyWord
#undef COPULL_Q_l_DegSens_stepMobiusWord
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
/* ---- end of the slice ---- */

#define KERNEL l_DegSens_stepPolyWord
#define MOBIUS l_DegSens_stepMobiusWord

/* ---- the outer functions: integer polynomials, one line per monomial (coefficient, variables) ---- */
typedef struct { int8_t c; uint16_t s; } mono_t;
typedef struct { unsigned m; unsigned len; const mono_t *mono; } outer_t;
#define G_LEN 6u
static const mono_t G_MONO[G_LEN] = {
    {1, 0x001}, {1, 0x002}, {-1, 0x003}, {1, 0x004}, {-1, 0x005}, {-1, 0x006}
};
#define H_LEN 31u
static const mono_t H_MONO[H_LEN] = {
    {1, 0x001}, {1, 0x002}, {-1, 0x003}, {1, 0x004}, {-1, 0x005}, {-1, 0x006}, {1, 0x008}, {-1, 0x009},
    {-1, 0x00A}, {-1, 0x00C}, {1, 0x00D}, {1, 0x00E}, {1, 0x010}, {-1, 0x011}, {-1, 0x012}, {1, 0x013},
    {-1, 0x014}, {1, 0x016}, {-1, 0x018}, {1, 0x019}, {1, 0x020}, {-1, 0x021}, {-1, 0x022}, {1, 0x023},
    {-1, 0x024}, {1, 0x025}, {-1, 0x028}, {1, 0x02A}, {-1, 0x030}, {1, 0x034}, {1, 0x038}
};
#define F7_LEN 103u
static const mono_t F7_MONO[F7_LEN] = {
    {1, 0x001}, {1, 0x002}, {-1, 0x003}, {1, 0x004}, {-1, 0x005}, {-1, 0x006}, {1, 0x008}, {-1, 0x009},
    {-1, 0x00A}, {-1, 0x00C}, {1, 0x00D}, {1, 0x00E}, {1, 0x010}, {-1, 0x011}, {-1, 0x012}, {1, 0x013},
    {-1, 0x014}, {1, 0x016}, {-1, 0x018}, {1, 0x019}, {1, 0x020}, {-1, 0x021}, {-1, 0x022}, {1, 0x023},
    {-1, 0x024}, {1, 0x025}, {-1, 0x028}, {1, 0x02A}, {-1, 0x030}, {1, 0x034}, {1, 0x038}, {1, 0x040},
    {-1, 0x041}, {-1, 0x042}, {-1, 0x044}, {1, 0x045}, {1, 0x046}, {-1, 0x048}, {1, 0x049}, {1, 0x04A},
    {-1, 0x050}, {1, 0x051}, {1, 0x054}, {-1, 0x056}, {1, 0x058}, {-1, 0x059}, {-1, 0x060}, {1, 0x061},
    {1, 0x064}, {-1, 0x065}, {1, 0x068}, {-1, 0x06A}, {1, 0x070}, {-1, 0x071}, {1, 0x072}, {-1, 0x074},
    {-1, 0x078}, {1, 0x080}, {-1, 0x081}, {-1, 0x082}, {-1, 0x084}, {1, 0x085}, {1, 0x086}, {-1, 0x088},
    {1, 0x089}, {1, 0x08A}, {-1, 0x090}, {1, 0x091}, {1, 0x094}, {-1, 0x096}, {1, 0x098}, {-1, 0x099},
    {-1, 0x0A0}, {1, 0x0A2}, {1, 0x0A4}, {-1, 0x0A5}, {1, 0x0A8}, {-1, 0x0AA}, {1, 0x0B0}, {-1, 0x0B4},
    {-1, 0x0B8}, {-1, 0x0C0}, {1, 0x0C1}, {1, 0x0C2}, {1, 0x0C4}, {-1, 0x0C5}, {-1, 0x0C6}, {1, 0x0C8},
    {-1, 0x0C9}, {-1, 0x0CA}, {1, 0x0D0}, {-1, 0x0D1}, {1, 0x0D2}, {-1, 0x0D4}, {-1, 0x0D8}, {1, 0x0E0},
    {-1, 0x0E4}, {-1, 0x0E8}, {-2, 0x0F0}, {1, 0x0F1}, {-1, 0x0F2}, {2, 0x0F4}, {2, 0x0F8}
};
#define H9_LEN 126u
static const mono_t H9_MONO[H9_LEN] = {
    {1, 0x001}, {1, 0x002}, {-1, 0x003}, {1, 0x004}, {-1, 0x005}, {-1, 0x006}, {1, 0x007}, {1, 0x008},
    {-1, 0x009}, {-1, 0x00A}, {1, 0x00B}, {-1, 0x00C}, {1, 0x010}, {-1, 0x011}, {-1, 0x012}, {-1, 0x014},
    {1, 0x016}, {-1, 0x018}, {1, 0x019}, {1, 0x01C}, {1, 0x020}, {-1, 0x021}, {-1, 0x022}, {-1, 0x024},
    {1, 0x026}, {-1, 0x028}, {1, 0x029}, {1, 0x02C}, {-1, 0x030}, {1, 0x031}, {1, 0x032}, {1, 0x034},
    {-1, 0x036}, {1, 0x038}, {-1, 0x039}, {-1, 0x03C}, {1, 0x040}, {-1, 0x041}, {-1, 0x042}, {-1, 0x044},
    {1, 0x045}, {-1, 0x048}, {1, 0x04A}, {1, 0x04C}, {-1, 0x050}, {1, 0x051}, {1, 0x052}, {-1, 0x060},
    {1, 0x061}, {1, 0x062}, {1, 0x064}, {-1, 0x065}, {1, 0x068}, {-1, 0x06A}, {-1, 0x06C}, {1, 0x080},
    {-1, 0x081}, {-1, 0x082}, {-1, 0x084}, {1, 0x086}, {-1, 0x088}, {1, 0x089}, {1, 0x08C}, {-1, 0x090},
    {1, 0x091}, {1, 0x092}, {1, 0x094}, {-1, 0x096}, {1, 0x098}, {-1, 0x099}, {-1, 0x09C}, {-1, 0x0A0},
    {1, 0x0A1}, {1, 0x0A2}, {1, 0x0A5}, {-1, 0x0A6}, {-1, 0x0A9}, {1, 0x0AA}, {-1, 0x0C0}, {1, 0x0C1},
    {1, 0x0C2}, {1, 0x0D0}, {-1, 0x0D1}, {-1, 0x0D2}, {1, 0x0E0}, {-1, 0x0E1}, {-1, 0x0E2}, {1, 0x100},
    {-1, 0x101}, {-1, 0x102}, {-1, 0x104}, {1, 0x105}, {-1, 0x108}, {1, 0x10A}, {1, 0x10C}, {-1, 0x110},
    {1, 0x111}, {1, 0x112}, {-1, 0x120}, {1, 0x121}, {1, 0x122}, {1, 0x130}, {-1, 0x131}, {-1, 0x132},
    {-1, 0x140}, {1, 0x141}, {1, 0x142}, {1, 0x144}, {-1, 0x145}, {1, 0x148}, {-1, 0x14A}, {-1, 0x14C},
    {1, 0x150}, {-1, 0x151}, {-1, 0x152}, {-1, 0x180}, {1, 0x181}, {1, 0x182}, {1, 0x184}, {-1, 0x185},
    {1, 0x188}, {-1, 0x18A}, {-1, 0x18C}, {1, 0x1A0}, {-1, 0x1A1}, {-1, 0x1A2}
};
enum { OUT_ID = -1, OUT_G = 0, OUT_H = 1, OUT_F7 = 2, OUT_H9 = 3, N_OUT = 4 };
static const outer_t OUTER[N_OUT] = {
    {3u, G_LEN, G_MONO}, {6u, H_LEN, H_MONO}, {8u, F7_LEN, F7_MONO}, {9u, H9_LEN, H9_MONO}
};

/* ---- the records: degree d, s sensitive variables, outer function, inner masters in order ---- */
#define MAXK 9
typedef struct { unsigned d, s; int outer; unsigned k; uint8_t in_d[MAXK], in_s[MAXK]; } record_t;
#define N_REC 16
static const record_t REC[N_REC] = {
    {1u, 1u, OUT_ID, 0u, {0}, {0}},
    {2u, 3u, OUT_G, 3u, {1, 1, 1}, {1, 1, 1}},
    {3u, 6u, OUT_H, 6u, {1, 1, 1, 1, 1, 1}, {1, 1, 1, 1, 1, 1}},
    {4u, 9u, OUT_H9, 9u, {1, 1, 1, 1, 1, 1, 1, 1, 1}, {1, 1, 1, 1, 1, 1, 1, 1, 1}},
    {5u, 13u, OUT_H9, 9u, {2, 2, 1, 1, 1, 1, 1, 1, 1}, {3, 3, 1, 1, 1, 1, 1, 1, 1}},
    {6u, 18u, OUT_G, 3u, {3, 3, 3}, {6, 6, 6}},
    {7u, 22u, OUT_F7, 8u, {3, 3, 2, 2, 1, 1, 1, 1}, {6, 6, 3, 3, 1, 1, 1, 1}},
    {8u, 27u, OUT_G, 3u, {4, 4, 4}, {9, 9, 9}},
    {9u, 36u, OUT_H, 6u, {3, 3, 3, 3, 3, 3}, {6, 6, 6, 6, 6, 6}},
    {10u, 39u, OUT_G, 3u, {5, 5, 5}, {13, 13, 13}},
    {11u, 45u, OUT_H, 6u, {4, 4, 4, 3, 3, 3}, {9, 9, 9, 6, 6, 6}},
    {12u, 54u, OUT_G, 3u, {6, 6, 6}, {18, 18, 18}},
    {13u, 60u, OUT_H9, 9u, {4, 4, 3, 3, 3, 3, 3, 3, 3}, {9, 9, 6, 6, 6, 6, 6, 6, 6}},
    {14u, 68u, OUT_H9, 9u, {5, 5, 3, 3, 3, 3, 3, 3, 3}, {13, 13, 6, 6, 6, 6, 6, 6, 6}},
    {15u, 78u, OUT_H9, 9u, {6, 6, 3, 3, 3, 3, 3, 3, 3}, {18, 18, 6, 6, 6, 6, 6, 6, 6}},
    {16u, 84u, OUT_H9, 9u, {6, 6, 4, 4, 3, 3, 3, 3, 3}, {18, 18, 9, 9, 6, 6, 6, 6, 6}}
};

/* ---- evaluation: every sum and product is one step of the word kernel of the Lean proof ---- */
static uint64_t word_of(int c) { return (uint64_t)(int64_t)c; }          /* two's complement */

static uint64_t outer_value(const outer_t *f, uint32_t x) {
    uint64_t acc = 0u;
    unsigned i;
    for (i = 0u; i < f->len; ++i) {
        uint64_t hit = (x & f->mono[i].s) == f->mono[i].s ? 1u : 0u;
        acc = KERNEL(acc, word_of(f->mono[i].c), hit);
    }
    return acc;
}

/* (1) values 0, 1 on the cube, 0 at the origin, 1 at the unit points */
static int check_outer(const outer_t *f) {
    uint32_t x, n = (uint32_t)1u << f->m;
    unsigned i;
    for (x = 0u; x < n; ++x) if (outer_value(f, x) > 1u) return 0;
    if (outer_value(f, 0u) != 0u) return 0;
    for (i = 0u; i < f->m; ++i) if (outer_value(f, (uint32_t)1u << i) != 1u) return 0;
    return 1;
}

/* (2) weighted degree: every monomial weighs at most d when the variable i counts for w[i] */
static unsigned set_weight(uint32_t s, const uint8_t *w) {
    unsigned t = 0u, i;
    for (i = 0u; (s >> i) != 0u; ++i) if ((s >> i) & 1u) t += w[i];
    return t;
}
static int check_wdeg(const outer_t *f, const uint8_t *w, unsigned d) {
    unsigned i;
    for (i = 0u; i < f->len; ++i) if (set_weight(f->mono[i].s, w) > d) return 0;
    return 1;
}

static unsigned bits_of(uint32_t x) {
    unsigned t = 0u;
    for (; x != 0u; x &= x - 1u) ++t;
    return t;
}

/* integer Mobius transform in place, in words with wrap-around: a[S] becomes the coefficient of
   the monomial S; every subtraction is one step of the Mobius kernel of the Lean proof */
static void mobius(uint64_t *a, unsigned n) {
    uint32_t x, size = (uint32_t)1u << n;
    unsigned i;
    for (i = 0u; i < n; ++i)
        for (x = 0u; x < size; ++x)
            if ((x >> i) & 1u) a[x] = MOBIUS(a[x], a[x ^ ((uint32_t)1u << i)]);
}

/* (3) the table of monomials is the Mobius transform of the truth table: its degree is the real one */
static int check_mobius(const outer_t *f, uint32_t flip) {
    uint64_t a[512];
    uint32_t x, n = (uint32_t)1u << f->m;
    unsigned i;
    for (x = 0u; x < n; ++x) a[x] = outer_value(f, x);
    if (flip < n) a[flip] = MOBIUS(1u, a[flip]);               /* a damaged truth table, for the tests */
    mobius(a, f->m);
    for (i = 0u; i < f->len; ++i) a[f->mono[i].s] = MOBIUS(a[f->mono[i].s], word_of(f->mono[i].c));
    for (x = 0u; x < n; ++x) if (a[x] != 0u) return 0;
    return 1;
}

/* (4) the definition of the degree: the alternating sum over every subcube of dimension dim is 0 */
static int check_subcubes(const outer_t *f, unsigned dim) {
    uint32_t s, b, t, n = (uint32_t)1u << f->m;
    for (s = 0u; s < n; ++s) {
        if (bits_of(s) != dim) continue;
        for (b = 0u; b < n; ++b) {
            uint64_t sum = 0u;
            if ((b & s) != 0u) continue;
            t = s;
            for (;;) {
                sum = KERNEL(sum, word_of((bits_of(t) & 1u) ? -1 : 1), outer_value(f, b | t));
                if (t == 0u) break;
                t = (t - 1u) & s;
            }
            if (sum != 0u) return 0;
        }
    }
    return 1;
}

static unsigned real_degree(const outer_t *f) {
    unsigned i, d = 0u;
    for (i = 0u; i < f->len; ++i) if (bits_of(f->mono[i].s) > d) d = bits_of(f->mono[i].s);
    return d;
}

/* ---- records ---- */
static int find_record(const record_t *rec, unsigned upto, unsigned d, unsigned s) {
    unsigned i;
    for (i = 0u; i < upto; ++i) if (rec[i].d == d && rec[i].s == s) return (int)i;
    return -1;
}

/* (5) sizes add up, the weighted degree fits, the inner masters are earlier records */
static int check_record(const record_t *rec, unsigned idx) {
    const record_t *r = &rec[idx];
    const outer_t *f;
    unsigned j, sum = 0u;
    if (r->outer == OUT_ID) return r->d == 1u && r->s == 1u && r->k == 0u;
    f = &OUTER[r->outer];
    if (f->m != r->k || !check_wdeg(f, r->in_d, r->d)) return 0;
    for (j = 0u; j < r->k; ++j) {
        if (find_record(rec, idx, r->in_d[j], r->in_s[j]) < 0) return 0;
        sum += r->in_s[j];
    }
    return sum == r->s;
}

/* points of the cube with up to 128 coordinates */
typedef struct { uint64_t lo, hi; } pt_t;
static pt_t pt_slice(pt_t p, unsigned off, unsigned len) {
    pt_t r;
    if (off >= 64u) { r.lo = p.hi >> (off - 64u); r.hi = 0u; }
    else if (off == 0u) { r = p; }
    else { r.lo = (p.lo >> off) | (p.hi << ((64u - off) & 63u)); r.hi = p.hi >> off; }
    if (len < 64u) { r.lo &= (((uint64_t)1u << len) - 1u); r.hi = 0u; }
    else if (len < 128u) { r.hi &= (((uint64_t)1u << (len - 64u)) - 1u); }
    return r;
}

/* the value of the composite function of a record; a value above 1 marks a failure */
static uint64_t record_value(const record_t *rec, unsigned idx, pt_t x) {
    const record_t *r = &rec[idx];
    uint32_t y = 0u;
    unsigned j, off = 0u;
    if (r->outer == OUT_ID) return x.lo & 1u;
    for (j = 0u; j < r->k; ++j) {
        int in = find_record(rec, idx, r->in_d[j], r->in_s[j]);
        uint64_t v = in < 0 ? 2u : record_value(rec, (unsigned)in, pt_slice(x, off, r->in_s[j]));
        if (v > 1u) return 2u;
        y |= (uint32_t)v << j;
        off += r->in_s[j];
    }
    return outer_value(&OUTER[r->outer], y);
}

/* (6) full expansion of a record with at most 22 variables: Boolean, real degree <= d, sensitivity s */
#define EXP_MAX 22u
static int check_expansion(const record_t *rec, unsigned idx, unsigned d) {
    static uint64_t a[(size_t)1u << EXP_MAX];
    const record_t *r = &rec[idx];
    uint32_t x, n = (uint32_t)1u << r->s;
    unsigned i;
    if (r->s > EXP_MAX) return 0;
    for (x = 0u; x < n; ++x) {
        pt_t p;
        uint64_t v;
        p.lo = x; p.hi = 0u;
        v = record_value(rec, idx, p);
        if (v > 1u) return 0;
        a[x] = v;
    }
    if (a[0] != 0u) return 0;
    for (i = 0u; i < r->s; ++i) if (a[(uint32_t)1u << i] != 1u) return 0;
    mobius(a, r->s);
    for (x = 0u; x < n; ++x) if (a[x] != 0u && bits_of(x) > d) return 0;
    return 1;
}

/* (7) every record at the origin, at its s unit points and at pseudo-random points of the cube */
static int check_points(const record_t *rec, unsigned idx, unsigned samples) {
    const record_t *r = &rec[idx];
    pt_t full, p;
    uint64_t state = 0x9E3779B97F4A7C15ULL + idx;
    unsigned i;
    full.lo = ~(uint64_t)0u; full.hi = ~(uint64_t)0u;
    p.lo = 0u; p.hi = 0u;
    if (record_value(rec, idx, p) != 0u) return 0;
    for (i = 0u; i < r->s; ++i) {
        p.lo = i < 64u ? (uint64_t)1u << i : 0u;
        p.hi = i < 64u ? 0u : (uint64_t)1u << (i - 64u);
        if (record_value(rec, idx, p) != 1u) return 0;
    }
    for (i = 0u; i < samples; ++i) {
        state = state * 6364136223846793005ULL + 1442695040888963407ULL; p.lo = state;
        state = state * 6364136223846793005ULL + 1442695040888963407ULL; p.hi = state;
        p.lo ^= p.hi >> 29;
        if (record_value(rec, idx, pt_slice(p, 0u, r->s)) > 1u) return 0;
    }
    (void)full;
    return 1;
}

/* (8) exponents: 3^13 < 6^8 gives 13/8 < log_3 6, so s^8 < d^13 implies s < d^(log_3 6) */
static uint64_t ipow(uint64_t b, unsigned e) {
    uint64_t r = 1u;
    for (; e != 0u; --e) r *= b;
    return r;
}
static int below_exponent(unsigned d, unsigned s) {
    return ipow(3u, 13u) < ipow(6u, 8u) && ipow(s, 8u) < ipow(d, 13u);
}
static int on_tower(unsigned d, unsigned s) {                 /* d = 3^k and s = 6^k */
    uint64_t a = 1u, b = 1u;
    while (a < d) { a *= 3u; b *= 6u; }
    return a == d && b == s;
}

/* (9) small degrees by exhaustion: no function of n variables with f(0) = 0, f(e_i) = 1 has degree <= d */
static int none_of_degree(unsigned n, unsigned d) {
    uint32_t tt, size = (uint32_t)1u << n, x, units = 0u;
    unsigned i;
    for (i = 0u; i < n; ++i) units |= (uint32_t)1u << ((uint32_t)1u << i);
    for (tt = 0u; (tt >> size) == 0u; ++tt) {
        uint64_t a[16];
        int low = 1;
        if ((tt & 1u) != 0u || (tt & units) != units) continue;
        for (x = 0u; x < size; ++x) a[x] = (tt >> x) & 1u;
        mobius(a, n);
        for (x = 0u; x < size; ++x) if (a[x] != 0u && bits_of(x) > d) low = 0;
        if (low) return 0;
    }
    return 1;
}

/* (10) wrap-around: K P(x) - (K - 1) P(x) through the kernel is P(x), although K P(x) overflows */
static int check_wrap(const outer_t *f) {
    const uint64_t big = 0xFFFFFFFF00000001ULL;
    uint32_t x, n = (uint32_t)1u << f->m;
    for (x = 0u; x < n; ++x) {
        uint64_t v = outer_value(f, x);
        uint64_t t = KERNEL(KERNEL(0u, big, v), (uint64_t)0u - (big - 1u), v);
        if (t != v) return 0;
    }
    return KERNEL(~(uint64_t)0u, 1u, 1u) == 0u;
}

/* ---- damaged certificates ---- */
typedef struct { int count, wrong; } tally_t;
static void expect(tally_t *t, const char *name, int got, int want) {
    ++t->count;
    if (got != want) ++t->wrong;
    printf("  %-62s %s\n", name, got == want ? (want ? "accepted" : "rejected") : "UNEXPECTED");
}

static outer_t damaged(const outer_t *f, mono_t *buf, unsigned at, int c, unsigned drop) {
    outer_t g;
    unsigned i, n = 0u;
    for (i = 0u; i < f->len; ++i) {
        if (i == drop) continue;
        buf[n] = f->mono[i];
        if (i == at) buf[n].c = (int8_t)c;
        ++n;
    }
    g.m = f->m; g.len = n; g.mono = buf;
    return g;
}

static void run_outer(tally_t *t) {
    static const char *const names[N_OUT] = {
        "g: not-all-equal of 3 variables", "h: Kushilevitz, 6 variables", "f7: 8 variables",
        "h9: 9 variables"
    };
    unsigned i;
    for (i = 0u; i < N_OUT; ++i) {
        const outer_t *f = &OUTER[i];
        int ok = check_outer(f) && check_mobius(f, ~(uint32_t)0u) && check_subcubes(f, real_degree(f) + 1u)
            && check_wrap(f);
        expect(t, names[i], ok, 1);
    }
}

static void run_records(tally_t *t) {
    char name[80];
    unsigned i;
    for (i = 0u; i < N_REC; ++i) {
        const record_t *r = &REC[i];
        int full = r->s <= EXP_MAX && r->s > 9u;
        int ok = check_record(REC, i) && check_points(REC, i, 2000u)
            && (below_exponent(r->d, r->s) || on_tower(r->d, r->s));
        if (full) ok = ok && check_expansion(REC, i, r->d);
        (void)snprintf(name, sizeof(name), "B_%u >= %u%s%s", r->d, r->s,
                       on_tower(r->d, r->s) ? "  (= d^(log_3 6))" : "", full ? "  (expanded in full)" : "");
        expect(t, name, ok, 1);
    }
    expect(t, "B_1 = 1: no function of degree 1 on 2 variables", none_of_degree(2u, 1u), 1);
    expect(t, "B_2 = 3: no function of degree 2 on 4 variables", none_of_degree(4u, 2u), 1);
}

static void run_damaged_outer(tally_t *t) {
    mono_t buf[128];
    outer_t g;
    expect(t, "kernel: 5 + 3 * 4 = 17", KERNEL(5u, 3u, 4u) == 17u, 1);
    expect(t, "kernel: 0 + (2^64 - 1) * 1 is not 1", KERNEL(0u, ~(uint64_t)0u, 1u) == 1u, 0);
    g = damaged(&OUTER[OUT_G], buf, 2u, 1, 999u);
    expect(t, "g: sign of a product changed", check_outer(&g), 0);
    g = damaged(&OUTER[OUT_H], buf, 999u, 0, OUTER[OUT_H].len - 1u);
    expect(t, "h: one monomial of degree 3 removed", check_outer(&g), 0);
    g = damaged(&OUTER[OUT_H9], buf, OUTER[OUT_H9].len - 1u, 1, 999u);
    expect(t, "h9: sign of a monomial of degree 4 changed", check_outer(&g), 0);
    g = damaged(&OUTER[OUT_F7], buf, 999u, 0, 0u);
    expect(t, "f7: a linear term removed (a variable is not sensitive)", check_outer(&g), 0);
    g = damaged(&OUTER[OUT_H9], buf, 0u, 2, 999u);
    expect(t, "h9: a linear coefficient doubled", check_outer(&g), 0);
    expect(t, "g: one bit of the truth table flipped", check_mobius(&OUTER[OUT_G], 7u), 0);
    expect(t, "h9: one bit of the truth table flipped", check_mobius(&OUTER[OUT_H9], 300u), 0);
    expect(t, "h: subcubes of dimension 3 (the degree is exactly 3)", check_subcubes(&OUTER[OUT_H], 3u), 0);
    expect(t, "h9: subcubes of dimension 4 (the degree is exactly 4)", check_subcubes(&OUTER[OUT_H9], 4u), 0);
    expect(t, "exhaustion control: degree 2 on 3 variables exists", none_of_degree(3u, 2u), 0);
}

static void run_damaged_degree(tally_t *t) {
    static const uint8_t w333[3] = {3, 3, 3}, wblock[6] = {4, 3, 4, 4, 3, 3}, wh[6] = {4, 4, 4, 3, 3, 3};
    static const uint8_t w9[9] = {6, 6, 4, 4, 3, 3, 3, 3, 3}, w9m[9] = {3, 3, 6, 6, 4, 4, 3, 3, 3};
    static const uint8_t w9h[9] = {7, 7, 3, 3, 3, 3, 3, 3, 3};
    static const uint8_t w7[8] = {3, 3, 2, 2, 1, 1, 1, 2}, w5[9] = {2, 2, 1, 1, 1, 1, 1, 1, 2};
    expect(t, "g with inner degrees 3, 3, 3 at degree 5", check_wdeg(&OUTER[OUT_G], w333, 5u), 0);
    expect(t, "h with inner degrees 4, 4, 4, 3, 3, 3 at degree 10", check_wdeg(&OUTER[OUT_H], wh, 10u), 0);
    expect(t, "h with the heavy variables on a monomial, degree 11", check_wdeg(&OUTER[OUT_H], wblock, 11u), 0);
    expect(t, "h9 with inner degrees 6, 6, 4, 4, 3.. at degree 15", check_wdeg(&OUTER[OUT_H9], w9, 15u), 0);
    expect(t, "h9 with the heavy variables moved, degree 16", check_wdeg(&OUTER[OUT_H9], w9m, 16u), 0);
    expect(t, "h9 with inner degrees 7, 7, 3.. at degree 16", check_wdeg(&OUTER[OUT_H9], w9h, 16u), 0);
    expect(t, "f7 with a last inner degree 2 at degree 7", check_wdeg(&OUTER[OUT_F7], w7, 7u), 0);
    expect(t, "h9 with inner degrees 2, 2, 1.., 2 at degree 5", check_wdeg(&OUTER[OUT_H9], w5, 5u), 0);
}

static void run_damaged_records(tally_t *t) {
    record_t rec[N_REC];
    unsigned i;
    for (i = 0u; i < N_REC; ++i) rec[i] = REC[i];
    rec[5].s = 19u;
    expect(t, "record: B_6 >= 19 from the same data", check_record(rec, 5u), 0);
    rec[5] = REC[5]; rec[6].in_d[7] = 1u; rec[6].in_s[7] = 2u; rec[6].s = 23u;
    expect(t, "record: B_7 >= 23 with an inner (degree 1, 2 variables)", check_record(rec, 6u), 0);
    rec[6] = REC[6]; rec[15].in_s[0] = 19u; rec[15].s = 85u;
    expect(t, "record: B_16 >= 85 with an inner (degree 6, 19 variables)", check_record(rec, 15u), 0);
    rec[15] = REC[15]; rec[12].d = 12u;
    expect(t, "record: 60 variables at degree 12", check_record(rec, 12u), 0);
    rec[12] = REC[12]; rec[4].outer = OUT_F7;
    expect(t, "record: B_5 >= 13 with the outer function f7", check_record(rec, 4u), 0);
    rec[4] = REC[4];
    expect(t, "expansion: 13 variables at degree 4", check_expansion(REC, 4u, 4u), 0);
    expect(t, "expansion: 18 variables at degree 5", check_expansion(REC, 5u, 5u), 0);
    expect(t, "exponent: 6 < 3^(13/8)", below_exponent(3u, 6u), 0);
    expect(t, "exponent: 19 < 6^(13/8)", below_exponent(6u, 19u), 0);
    expect(t, "tower: (9, 37)", on_tower(9u, 37u), 0);
}

int main(void) {
    tally_t t;
    t.count = 0; t.wrong = 0;
    printf("outer functions: Boolean, sensitive at the origin, Mobius table, subcube sums, wrap-around\n");
    run_outer(&t);
    printf("records (degree d, sensitivity s at the origin), exponent test s^8 < d^13\n");
    run_records(&t);
    printf("damaged certificates\n");
    run_damaged_outer(&t);
    run_damaged_degree(&t);
    run_damaged_records(&t);
    printf("%d checks, %d unexpected\n", t.count, t.wrong);
    return t.wrong == 0 ? 0 : 1;
}
