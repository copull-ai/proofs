/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * lieb_oxford_cert.c -- integer verifier of two screening bounds for the indirect Coulomb energy.
 * ISO C99, integers only: no floating point, no allocation, no input.
 *
 * Bounded densities (rho <= rho0, e.g. the uniform density on a set):
 *     indirect energy >= -gamma (4 pi/3)^(1/3) rho0^(1/3) N,   gamma = g(0) + (3/4) int x^2 g(x) dx,
 * for an even g on the line with integral one, a nonnegative cosine transform and nonnegative
 * tails.  The certificate is a piecewise linear g with the integer knots G_0..G_111 on the grid
 * i/32 (positive and negative parts FLAT_P, FLAT_Q).  Checked here:
 *   (1) every tail sum of the comb is nonnegative, with the word kernel of the Lean proof
 *       (its unmodified `lean -c` slice below), which gives the tails of g on the whole half-line;
 *   (2) 4^32 * 2 T = |h|^2 + c + R with sum |R_k| <= c for T(theta) = G_0 + 2 sum G_i cos(i theta),
 *       so T >= 0 at every theta;
 *   (3) gamma < 44923/50000 = 9/10 - 77/50000;
 *   (4) pi/2 < 1570796327/10^9 by Machin's formula, hence (4 pi/3)^(1/3) < 1.611992 and
 *       gamma (4 pi/3)^(1/3) < 1.448311.
 * All densities: the cloud alpha(q) = q for q <= 1/8, 1 - 7/(64 q) beyond gives the constant
 *     81/80 = int_0^(1/2) (s - s^4/2) ds + int_0^2 (39/64 - (7/64) u^3 + (49/8192) u^6) du,
 * and (81/80) (4 pi/3)^(1/3) < 1.632142.  Its inequalities are proved in the Lean file; here the
 * value is recomputed and the inequalities are sampled on a grid.
 * Seventeen damaged certificates must be rejected, and one control must be accepted.
 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* ---- begin: unmodified scalar slice of the Lean kernel ---- */
/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Zero-axiom Lean 4.36.0 proofs: https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint8_t lean_uint64_dec_le(uint64_t a, uint64_t b) { return (uint8_t)(a <= b); }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) { return a - b; }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#define COPULL_Q_l_LiebOxford_tailStepWord static inline
COPULL_Q_l_LiebOxford_tailStepWord uint64_t l_LiebOxford_tailStepWord(uint64_t v_r_156_, uint64_t v_p_157_, uint64_t v_q_158_){
_start:
{
uint64_t v___x_159_; uint8_t v___x_160_; 
v___x_159_ = 9223372036854775808ULL;
v___x_160_ = lean_uint64_dec_lt(v_r_156_, v___x_159_);
if (v___x_160_ == 0)
{
uint64_t v___x_161_; 
v___x_161_ = 18446744073709551615ULL;
return v___x_161_;
}
else
{
uint8_t v___x_162_; 
v___x_162_ = lean_uint64_dec_lt(v_p_157_, v___x_159_);
if (v___x_162_ == 0)
{
uint64_t v___x_163_; 
v___x_163_ = 18446744073709551615ULL;
return v___x_163_;
}
else
{
uint64_t v___x_164_; uint8_t v___x_165_; 
v___x_164_ = lean_uint64_add(v_r_156_, v_p_157_);
v___x_165_ = lean_uint64_dec_le(v_q_158_, v___x_164_);
if (v___x_165_ == 0)
{
uint64_t v___x_166_; 
v___x_166_ = 18446744073709551615ULL;
return v___x_166_;
}
else
{
uint64_t v___x_167_; 
v___x_167_ = lean_uint64_sub(v___x_164_, v_q_158_);
return v___x_167_;
}
}
}
}
}
#undef COPULL_Q_l_LiebOxford_tailStepWord
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
/* ---- end: unmodified scalar slice ---- */

#define NK 112
#define GRID 32u
#define FLAT_SH 32u
#define WORD_TOP 9223372036854775808ULL

static const uint64_t FLAT_P[NK] = {
    134217728ULL, 134077633ULL, 133665683ULL, 132982636ULL, 132033077ULL, 130823331ULL,
    129361281ULL, 127656294ULL, 125718965ULL, 123561088ULL, 121195413ULL, 118635539ULL,
    115895689ULL, 112990653ULL, 109935554ULL, 106745775ULL, 103436727ULL, 100023866ULL,
    96522628ULL, 92948281ULL, 89315722ULL, 85639573ULL, 81933971ULL, 78212571ULL,
    74488516ULL, 70774319ULL, 67081979ULL, 63422814ULL, 59807538ULL, 56246264ULL,
    52748465ULL, 49323026ULL, 45978170ULL, 42721581ULL, 39560342ULL, 36500989ULL,
    33549479ULL, 30711197ULL, 27991014ULL, 25393207ULL, 22921511ULL, 20579042ULL,
    18368313ULL, 16291181ULL, 14348831ULL, 12541726ULL, 10869620ULL, 9331503ULL,
    7925678ULL, 6649650ULL, 5500206ULL, 4473388ULL, 3564559ULL, 2768465ULL,
    2079210ULL, 1490422ULL, 995352ULL, 586874ULL, 257603ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 63271ULL, 123433ULL, 175199ULL, 217756ULL, 250735ULL,
    274094ULL, 288135ULL, 293451ULL, 290840ULL, 281290ULL, 265869ULL,
    245785ULL, 222253ULL, 196497ULL, 169652ULL, 142750ULL, 116768ULL,
    92451ULL, 70443ULL, 51189ULL, 34952ULL, 21865ULL, 11813ULL,
    4630ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 1093ULL, 1903ULL, 2357ULL, 2422ULL,
    2188ULL, 1726ULL, 1152ULL, 527ULL
};
static const uint64_t FLAT_Q[NK] = {
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    193600ULL, 330847ULL, 419190ULL, 465877ULL, 477841ULL, 461608ULL, 423279ULL, 368419ULL, 302119ULL, 228883ULL,
    152646ULL, 76767ULL, 4046ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 2548ULL, 3533ULL,
    3383ULL, 2524ULL, 1298ULL, 24ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL, 0ULL,
    0ULL, 0ULL
};
static const int64_t FLAT_H[NK] = {
    35730005627LL, 37588087729LL, 16799644995LL, -9066372909LL, -35049784844LL,
    -54349536332LL, -66676398834LL, -65004227580LL, -50909905378LL, -23331581413LL,
    14816779749LL, 63357682442LL, 116122061801LL, 170908422671LL, 221720379766LL,
    269901789659LL, 310259529897LL, 332089017818LL, 328637811345LL, 305011068584LL,
    256990960406LL, 189046068507LL, 104520275466LL, 5548457675LL, -99648881961LL,
    -212198532862LL, -324062212846LL, -431161538278LL, -531947199609LL, -621057196306LL,
    -695871553923LL, -748678296083LL, -778968948349LL, -783399714377LL, -760668521989LL,
    -707427246026LL, -620036110166LL, -499779161371LL, -343878849966LL, -152936095391LL,
    74691635629LL, 337537408138LL, 635734331603LL, 968474756628LL, 1334963565224LL,
    1733425572443LL, 2163367922704LL, 2617731284261LL, 3095075204221LL, 3590370946904LL,
    4100444668028LL, 4620706709561LL, 5143954043692LL, 5668907084083LL, 6189154718791LL,
    6694957919405LL, 7182628422951LL, 7649873066654LL, 8093303656561LL, 8515370057424LL,
    8917551637985LL, 9293979399061LL, 9644067654606LL, 9967990913617LL, 10264230107454LL,
    10534995833686LL, 10778676797135LL, 11000896947335LL, 11202244083487LL, 11384726784167LL,
    11548027940144LL, 11693315487398LL, 11820831524359LL, 11932074790581LL, 12025179166558LL,
    12101032510030LL, 12155871948536LL, 12189929426212LL, 12199622537714LL, 12180600255315LL,
    12131582834600LL, 12049144709118LL, 11934872745871LL, 11783703453527LL, 11595872640641LL,
    11370302708209LL, 11108788658739LL, 10813583709592LL, 10481253412066LL, 10118383683174LL,
    9723680631058LL, 9300553007269LL, 8852587269925LL, 8379471898296LL, 7890505196545LL,
    7384386594606LL, 6865924155030LL, 6344277241234LL, 5825373548851LL, 5304851073910LL,
    4785422763714LL, 4268026823911LL, 3760671413700LL, 3266147640429LL, 2791233628138LL,
    2339566439407LL, 1919962585227LL, 1532830377473LL, 1184375135650LL, 877206163231LL,
    617053769578LL, 544160794617LL
};
static const uint64_t FLAT_C = 4611700826650440193ULL;

/* ---- unsigned and signed 128-bit integers; `bad` records an overflow ---- */
typedef struct { uint64_t hi; uint64_t lo; } u128;
typedef struct { int neg; u128 mag; } s128;
static int bad = 0;

static u128 u_of(uint64_t x) { u128 r; r.hi = 0u; r.lo = x; return r; }
static int u_cmp(u128 a, u128 b) {
    if (a.hi != b.hi) return a.hi < b.hi ? -1 : 1;
    if (a.lo != b.lo) return a.lo < b.lo ? -1 : 1;
    return 0;
}
static u128 u_add(u128 a, u128 b) {
    u128 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi;
    if (r.hi < a.hi) bad = 1;
    if (r.lo < a.lo) { r.hi += 1u; if (r.hi == 0u) bad = 1; }
    return r;
}
static u128 u_sub(u128 a, u128 b) {          /* a >= b */
    u128 r;
    if (u_cmp(a, b) < 0) bad = 1;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1u : 0u);
    return r;
}
static u128 u_mul64(uint64_t a, uint64_t b) {
    uint64_t a0 = a & 0xffffffffu, a1 = a >> 32, b0 = b & 0xffffffffu, b1 = b >> 32;
    uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffu) + (p10 & 0xffffffffu);
    u128 r;
    r.lo = (p00 & 0xffffffffu) | (mid << 32);
    r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return r;
}
static u128 u_mul(u128 a, uint64_t b) {
    u128 lo = u_mul64(a.lo, b), hi = u_mul64(a.hi, b), r;
    if (hi.hi != 0u) bad = 1;
    r.lo = lo.lo;
    r.hi = lo.hi + hi.lo;
    if (r.hi < lo.hi) bad = 1;
    return r;
}
static u128 u_div(u128 a, uint32_t d, int up) {   /* floor or ceiling of a / d, d > 0 */
    uint32_t limb[4], q[4];
    uint64_t rem = 0u;
    u128 r;
    int i;
    limb[0] = (uint32_t)(a.hi >> 32); limb[1] = (uint32_t)a.hi;
    limb[2] = (uint32_t)(a.lo >> 32); limb[3] = (uint32_t)a.lo;
    for (i = 0; i < 4; ++i) {
        uint64_t cur = (rem << 32) | limb[i];
        q[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    r.hi = ((uint64_t)q[0] << 32) | q[1];
    r.lo = ((uint64_t)q[2] << 32) | q[3];
    if (up && rem != 0u) r = u_add(r, u_of(1u));
    return r;
}
static s128 s_of(int neg, u128 mag) { s128 r; r.neg = neg; r.mag = mag; return r; }
static s128 s_add(s128 a, s128 b) {
    if (a.neg == b.neg) return s_of(a.neg, u_add(a.mag, b.mag));
    if (u_cmp(a.mag, b.mag) >= 0) return s_of(a.neg, u_sub(a.mag, b.mag));
    return s_of(b.neg, u_sub(b.mag, a.mag));
}
static s128 s_neg(s128 a) { return s_of(!a.neg, a.mag); }
static s128 s_mul64(int64_t a, int64_t b) {
    uint64_t ua = a < 0 ? 0u - (uint64_t)a : (uint64_t)a, ub = b < 0 ? 0u - (uint64_t)b : (uint64_t)b;
    return s_of((a < 0) != (b < 0), u_mul64(ua, ub));
}

/* ---- (1) the tails of a comb, with the kernel ---- */
static int check_tails(const uint64_t *p, const uint64_t *q, size_t n) {
    uint64_t r = 0u;
    size_t i;
    for (i = n; i > 0u; --i) {
        r = l_LiebOxford_tailStepWord(r, p[i - 1u], q[i - 1u]);
        if (r >= WORD_TOP) return 0;
    }
    return 1;
}

/* ---- (2) the Fejer-Riesz identity 4^sh * 2 T = |h|^2 + c + R, sum |R_k| <= c ---- */
static int check_fourier(const uint64_t *p, const uint64_t *q, const int64_t *h, size_t n,
                         unsigned sh, uint64_t c) {
    u128 total = u_of(0u);
    size_t m, k;
    if (sh > 40u) return 0;
    for (m = 0u; m < n; ++m) {
        s128 a = s_of(0, u_of(0u)), d;
        u128 t;
        unsigned j;
        for (k = 0u; k + m < n; ++k) a = s_add(a, s_mul64(h[k], h[k + m]));
        t = u_of(p[m] >= q[m] ? p[m] - q[m] : q[m] - p[m]);
        if (p[m] >= WORD_TOP || q[m] >= WORD_TOP) return 0;
        t = u_mul(t, 2u);                         /* 2 G_0 for m = 0, 2 G_m: the coefficient of z^m */
        for (j = 0u; j < sh; ++j) t = u_mul(t, 4u);
        d = s_add(s_of(p[m] < q[m], t), s_neg(a));
        if (m == 0u) {
            d = s_add(d, s_of(1, u_of(c)));                 /* the constant coefficient of R */
            total = u_add(total, d.mag);
        } else {
            total = u_add(total, u_mul(d.mag, 2u));         /* the coefficients of z^m and z^-m */
        }
    }
    return !bad && u_cmp(total, u_of(c)) <= 0;
}

/* ---- (3) the value (8 K^3 G_0 + Z + 12 sum i^2 G_i) / (8 K^2 Z) < num / den ---- */
static int check_value(const uint64_t *p, const uint64_t *q, size_t n, uint64_t grid,
                       uint64_t num, uint64_t den) {
    u128 ps = u_of(0u), qs = u_of(0u), pt = u_of(0u), qt = u_of(0u), pm = u_of(0u), qm = u_of(0u);
    u128 np, nq, dp, dq, lhs, rhs;
    uint64_t k3 = 8u * grid * grid * grid, k2 = 8u * grid * grid;
    size_t i;
    for (i = 0u; i < n; ++i) {
        if (p[i] >= WORD_TOP || q[i] >= WORD_TOP) return 0;
        ps = u_add(ps, u_of(p[i])); qs = u_add(qs, u_of(q[i]));
        if (i > 0u) { pt = u_add(pt, u_of(p[i])); qt = u_add(qt, u_of(q[i])); }
        pm = u_add(pm, u_mul(u_of(p[i]), (uint64_t)(i * i)));
        qm = u_add(qm, u_mul(u_of(q[i]), (uint64_t)(i * i)));
    }
    np = u_add(u_add(u_mul(u_of(p[0]), k3), u_add(ps, pt)), u_mul(pm, 12u));
    nq = u_add(u_add(u_mul(u_of(q[0]), k3), u_add(qs, qt)), u_mul(qm, 12u));
    dp = u_mul(u_add(ps, pt), k2);
    dq = u_mul(u_add(qs, qt), k2);
    if (u_cmp(dq, dp) >= 0) return 0;                       /* the mass Z is positive */
    lhs = u_add(u_mul(np, den), u_mul(dq, num));
    rhs = u_add(u_mul(dp, num), u_mul(nq, den));
    return !bad && u_cmp(lhs, rhs) < 0;
}

/* ---- (4) pi/2 < qn / dn, from pi = 16 arctan(1/5) - 4 arctan(1/239) at scale 10^24 ---- */
static u128 atan_bound(uint32_t x, int upper, unsigned terms) {
    /* a bound of 10^24 * arctan(1/x): the series alternates and decreases, so a partial sum that
       ends with a positive term is an upper bound and one that ends with a negative term a lower */
    u128 lo = u_of(1000000000000ULL), hi, pos = u_of(0u), neg = u_of(0u);
    unsigned k;
    lo = u_mul(lo, 1000000000000ULL);
    hi = u_div(lo, x, 1);
    lo = u_div(lo, x, 0);
    for (k = 0u; k < terms; ++k) {
        if (k % 2u == 0u) pos = u_add(pos, u_div(upper ? hi : lo, 2u * k + 1u, upper));
        else neg = u_add(neg, u_div(upper ? lo : hi, 2u * k + 1u, !upper));
        hi = u_div(hi, x * x, 1);
        lo = u_div(lo, x * x, 0);
    }
    return u_sub(pos, neg);
}
static int check_pi(uint64_t qn, uint64_t dn) {
    u128 up = u_mul(atan_bound(5u, 1, 19u), 16u);           /* 19 terms: ends with k = 18, positive */
    u128 lo = u_mul(atan_bound(239u, 0, 6u), 4u);           /* 6 terms: ends with k = 5, negative */
    u128 pi_up = u_sub(up, lo);                             /* 10^24 pi < pi_up */
    u128 rhs = u_mul(u_mul(u_of(1000000000000ULL), 1000000000000ULL), qn);
    return !bad && u_cmp(u_mul(pi_up, dn), u_mul(rhs, 2u)) < 0;
}

/* ---- the cube root: 8 B^3 qn <= 3 D b^3 gives (4 pi/3)^(1/3) < b / B when pi/2 < qn / D ---- */
static int check_root(uint64_t dn, uint64_t qn, uint64_t bb, uint64_t b) {
    u128 l = u_mul(u_mul(u_mul(u_mul(u_of(8u), bb), bb), bb), qn);
    u128 r = u_mul(u_mul(u_mul(u_mul(u_of(3u), dn), b), b), b);
    return !bad && u_cmp(l, r) <= 0;
}
/* m x < n when B x < b and m b < n B */
static int check_scale(uint64_t m, uint64_t b, uint64_t n, uint64_t bb) {
    return !bad && u_cmp(u_mul64(m, b), u_mul64(n, bb)) < 0;
}

/* ---- the cloud of the bound for all densities, in units of 1/den ---- */
static uint64_t cloud_p(uint64_t u, uint64_t one, uint64_t junction) {
    /* 64 p(q) one^2 at u = 8 q one: q - q^2 up to the junction, the plateau 7/64 beyond */
    return u <= junction ? u * (8u * one - u) : 7u * one * one;
}
static int check_cloud(uint64_t one, uint64_t junction, uint64_t top) {
    uint64_t a, b;
    for (a = 0u; a <= top; ++a) {
        uint64_t pa = cloud_p(a, one, junction);
        if (pa > 8u * a * one) return 0;                                     /* alpha >= 0 */
        for (b = a; b <= top; b += 7u) {
            uint64_t pb = cloud_p(b, one, junction);
            if (pa > pb) return 0;                                           /* p does not decrease */
            if (a * pb > b * pa) return 0;                                   /* alpha does not decrease */
            if (pa * b + pb * a > pa * a + pb * b) return 0;                 /* rearrangement */
        }
    }
    return 1;
}
/* the value: 320 int_0^(1/2) (s - s^4/2) ds = 39 and 8192 int_0^2 (39/64 - 7 u^3/64 + 49 u^6/8192) du = 7296 */
static int check_cloud_value(uint64_t num, uint64_t den) {
    uint64_t inner32 = 160u * 8u - 32u;                     /* 32 * (160 s^2 - 32 s^5) at s = 1/2 */
    uint64_t outer = 4992u * 2u - 224u * 16u + 7u * 128u;   /* 4992 u - 224 u^4 + 7 u^7 at u = 2 */
    /* inner32 / (32 * 320) + outer / 8192 = num / den */
    return (inner32 * 8192u + outer * 10240u) * den == num * (10240u * 8192u);
}
/* the junction 1/8 is the best: 64 x^6 + 63 x <= 100 x^3 + 20 for 0 <= x, 2 x^3 <= 1 (x = j / 64) */
static int check_cloud_best(void) {
    uint64_t j;
    for (j = 0u; 2u * j * j * j <= 262144u; ++j) {
        u128 l = u_add(u_mul(u_of(64u), j * j * j * j * j * j), u_mul(u_of(63u * j), 1073741824ULL));
        u128 r = u_add(u_mul(u_of(100u * j * j * j), 262144u), u_mul(u_of(20u), 68719476736ULL));
        if (u_cmp(l, r) > 0) return 0;
        if ((j == 32u) != (u_cmp(l, r) == 0)) return 0;                      /* equality at x = 1/2 only */
    }
    return 1;
}

/* ---- damaged certificates ---- */
static int count = 0, wrong = 0;
static void expect(const char *name, int got, int want) {
    ++count;
    if (got != want) ++wrong;
    printf("  %-58s %s\n", name, got == want ? (want ? "accepted" : "rejected") : "UNEXPECTED");
}

int main(void) {
    static uint64_t p[NK], q[NK];
    static int64_t h[NK];
    size_t i;
    printf("certificate of the bounded densities: %u knots on the grid i/%u\n", (unsigned)NK, (unsigned)GRID);
    expect("(1) tails of the comb, word kernel", check_tails(FLAT_P, FLAT_Q, NK), 1);
    expect("(2) cosine transform nonnegative (Fejer-Riesz)", check_fourier(FLAT_P, FLAT_Q, FLAT_H, NK, FLAT_SH, FLAT_C), 1);
    expect("(3) gamma < 44923/50000", check_value(FLAT_P, FLAT_Q, NK, GRID, 44923u, 50000u), 1);
    expect("(4) pi/2 < 1570796327/10^9 (Machin)", check_pi(1570796327u, 1000000000u), 1);
    expect("    (4 pi/3)^(1/3) < 16119920/10^7", check_root(1000000000u, 1570796327u, 10000000u, 16119920u), 1);
    expect("    gamma (4 pi/3)^(1/3) < 1.448311",
           check_scale(44923000000ULL, 16119920u, 72415550000ULL, 10000000u), 1);
    printf("certificate of all densities: the cloud with the junction 1/8\n");
    expect("    cloud inequalities on a grid", check_cloud(224u, 224u, 1024u), 1);
    expect("    value 81/80", check_cloud_value(81u, 80u), 1);
    expect("    best junction", check_cloud_best(), 1);
    expect("    (81/80) (4 pi/3)^(1/3) < 1.632142",
           check_scale(81000000u, 16119920u, 130571360u, 10000000u), 1);
    printf("damaged certificates\n");
    expect("kernel: tail 0, knot -1", l_LiebOxford_tailStepWord(0u, 0u, 1u) < WORD_TOP, 0);
    expect("kernel: tail 5, knot 7 - 13", l_LiebOxford_tailStepWord(5u, 7u, 13u) < WORD_TOP, 0);
    expect("kernel: a tail of 64 bits", l_LiebOxford_tailStepWord(WORD_TOP, 0u, 0u) < WORD_TOP, 0);
    expect("kernel: tail 5, knot 7 - 12 is 0", l_LiebOxford_tailStepWord(5u, 7u, 12u) == 0u, 1);
    for (i = 0u; i < NK; ++i) { p[i] = FLAT_P[i]; q[i] = FLAT_Q[i]; h[i] = FLAT_H[i]; }
    q[100] += 100000u;
    expect("tails: a far knot lowered", check_tails(p, q, NK), 0);
    q[100] = FLAT_Q[100]; p[3] = WORD_TOP;
    expect("tails: a knot of 64 bits", check_tails(p, q, NK), 0);
    p[3] = FLAT_P[3]; h[0] += 1048576;
    expect("cosine transform: factor changed", check_fourier(p, q, h, NK, FLAT_SH, FLAT_C), 0);
    h[0] = FLAT_H[0];
    expect("cosine transform: slack divided by 4", check_fourier(p, q, h, NK, FLAT_SH, FLAT_C / 4u), 0);
    expect("cosine transform: shift 31", check_fourier(p, q, h, NK, 31u, FLAT_C), 0);
    q[40] = p[40]; p[40] = 0u;
    expect("cosine transform: sign of knot 40", check_fourier(p, q, h, NK, FLAT_SH, FLAT_C), 0);
    p[40] = FLAT_P[40]; q[40] = FLAT_Q[40];
    expect("value: bound 44922/50000", check_value(p, q, NK, GRID, 44922u, 50000u), 0);
    p[0] += 1048576u;
    expect("value: first knot raised", check_value(p, q, NK, GRID, 44923u, 50000u), 0);
    p[0] = FLAT_P[0];
    expect("pi: 1570796326/10^9", check_pi(1570796326u, 1000000000u), 0);
    expect("radius: 16119919/10^7", check_root(1000000000u, 1570796327u, 10000000u, 16119919u), 0);
    expect("record: 1.448310", check_scale(44923000000ULL, 16119920u, 72415500000ULL, 10000000u), 0);
    expect("all densities: 1.632141", check_scale(81000000u, 16119920u, 130571280u, 10000000u), 0);
    expect("cloud: junction 1/7 with the same plateau", check_cloud(224u, 256u, 1024u), 0);
    expect("cloud: value 80/80", check_cloud_value(80u, 80u), 0);
    if (bad) { printf("overflow\n"); return 2; }
    printf("%d checks, %d unexpected\n", count, wrong);
    return wrong == 0 ? 0 : 1;
}
