/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* No license or right, express, implied, or by estoppel, is granted under any patent or pending patent application. */
/*
 * tao_s6_mub_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slice
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types (no float/double), ZERO math.h (-lm not used), ZERO external libs.
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Certifies three coupled facts for OpenQuantumProblems/13 (MUBs in dimension 6, Hypothesis H3):
 *   Part 0 (Table Domains):
 *     - Every entry of the exponent table `TAO_E` lies in {0,1,2} and every symbol of `CODES90`
 *       lies in {0..8}, so that no later table lookup can leave its array.
 *   Part 1 (Exact Algebraic Variety in O = Z[omega, v] / (omega^2+omega+1, v^2-2v+16)):
 *     - S_6 * S_6^* = 6 * I_6 and S_6^* * S_6 = 6 * I_6.
 *     - All 90 Brierley-Weigert scaled vectors Z_k in O^6 are pairwise distinct,
 *       satisfy |Z_{k,r}|^2 = 16 (r=0..5) and |(S_6^* Z_k)_c|^2 = 96 (c=0..5).
 *     - Across all 90 x 90 = 8,100 pairs, <Z_i, Z_j> != 0 (0 orthogonal pairs).
 *   Part 2 (Rigorous Continuous 5-Torus Integer-Interval Exclusion, M = 6..384):
 *     - Fixed-point Q24 integer interval arithmetic (S = 2^24 = 16,777,216) with
 *       certified rational Taylor enclosures of cos, sin, pi, sqrt(6), sqrt(2), sqrt(29/6).
 *     - Sweeps [0, 2*pi)^5 across M = 6, 12, 24, 48, 96, 192, 384.
 *     - Certifies that ALL unbiased vectors of {I_6, S_6/sqrt(6)} in C^6 fall into
 *       at most 90 isolated balls (exactly 90 at M=384, verified in 1-to-1 bijection
 *       with the 90 exact Brierley-Weigert roots, each below the sqrt(2) single-ball
 *       orthogonality barrier) with 0 surviving orthogonality edges (max_clique = 1 < 6).
 *   Part 3 (Exact 64-bit Lean 4.36.0 M5 SWAR Kronecker Inner-Product Parity):
 *     - Executes the unmodified Lean 4.36.0 (`lean -c`) kernels `l_TaoS6Mub_kroneckerInner64` and
 *       `l_TaoS6Mub_kroneckerNonOrth64` (`kroneckerInner64`, `kroneckerNonOrth64` in
 *       `TaoS6MubCore.lean`) across all 8,100 pairs and verifies bit-exact agreement of all four
 *       unpacked 16-bit limbs with the Z[omega, v] inner product.
 */

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>

/* ===================== PART 1: EXACT RING Z[omega, v] ===================== */

typedef struct {
    int32_t a, b, c, d; /* a + b*omega + c*v + d*omega*v */
} ZOV;

static ZOV zov_make(int32_t a, int32_t b, int32_t c, int32_t d) {
    ZOV r; r.a = a; r.b = b; r.c = c; r.d = d; return r;
}

static int zov_eq(ZOV x, ZOV y) {
    return x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d;
}

static ZOV zov_add(ZOV x, ZOV y) {
    return zov_make(x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d);
}

static ZOV zov_scale(int32_t k, ZOV x) {
    return zov_make(k * x.a, k * x.b, k * x.c, k * x.d);
}

static ZOV zov_mul_w(ZOV x) {
    /* omega^2 = -1 - omega */
    return zov_make(-x.b, x.a - x.b, -x.d, x.c - x.d);
}

static ZOV zov_mul_v(ZOV x) {
    /* v^2 = 2*v - 16 */
    return zov_make(-16 * x.c, -16 * x.d, x.a + 2 * x.c, x.b + 2 * x.d);
}

static ZOV zov_mul(ZOV x, ZOV y) {
    ZOV t0 = zov_scale(y.a, x);
    ZOV t1 = zov_scale(y.b, zov_mul_w(x));
    ZOV t2 = zov_scale(y.c, zov_mul_v(x));
    ZOV t3 = zov_scale(y.d, zov_mul_w(zov_mul_v(x)));
    return zov_add(zov_add(t0, t1), zov_add(t2, t3));
}

static ZOV zov_conj(ZOV x) {
    /* conj(omega) = -1 - omega, conj(v) = 2 - v, conj(omega*v) = -2 - 2*omega + v + omega*v */
    return zov_make(
        x.a - x.b + 2 * x.c - 2 * x.d,
        -x.b - 2 * x.d,
        -x.c + x.d,
        x.d
    );
}

static const int TAO_E[6][6] = {
    {0, 0, 0, 0, 0, 0},
    {0, 0, 1, 1, 2, 2},
    {0, 1, 0, 2, 2, 1},
    {0, 1, 2, 0, 1, 2},
    {0, 2, 2, 1, 0, 1},
    {0, 2, 1, 2, 1, 0}
};

static const uint8_t CODES90[90][5] = {
    {0,1,4,3,3}, {0,2,5,3,3}, {0,4,1,3,3}, {0,5,2,3,3}, {0,6,6,1,7},
    {0,6,6,2,8}, {0,6,6,4,4}, {0,6,6,5,5}, {0,6,6,7,1}, {0,6,6,8,2},
    {0,7,7,3,3}, {0,7,7,4,4}, {0,8,8,3,3}, {0,8,8,5,5}, {1,0,3,3,4},
    {1,1,4,3,4}, {1,3,0,4,3}, {1,4,1,4,3}, {1,6,7,6,0}, {1,6,7,7,1},
    {1,7,6,0,6}, {1,7,6,1,7}, {2,0,3,3,5}, {2,2,5,3,5}, {2,3,0,5,3},
    {2,5,2,5,3}, {2,6,8,6,0}, {2,6,8,8,2}, {2,8,6,0,6}, {2,8,6,2,8},
    {3,1,3,4,0}, {3,2,3,5,0}, {3,3,1,0,4}, {3,3,2,0,5}, {3,3,4,0,1},
    {3,3,5,0,2}, {3,3,7,0,7}, {3,3,8,0,8}, {3,4,3,1,0}, {3,4,4,1,1},
    {3,5,3,2,0}, {3,5,5,2,2}, {3,7,3,7,0}, {3,8,3,8,0}, {4,0,3,3,1},
    {4,1,3,4,1}, {4,3,0,1,3}, {4,3,1,1,4}, {4,4,6,0,6}, {4,4,7,0,7},
    {4,6,4,6,0}, {4,7,4,7,0}, {5,0,3,3,2}, {5,2,3,5,2}, {5,3,0,2,3},
    {5,3,2,2,5}, {5,5,6,0,6}, {5,5,8,0,8}, {5,6,5,6,0}, {5,8,5,8,0},
    {6,0,1,7,6}, {6,0,2,8,6}, {6,0,4,4,6}, {6,0,5,5,6}, {6,0,7,1,6},
    {6,0,8,2,6}, {6,1,0,6,7}, {6,1,1,7,7}, {6,2,0,6,8}, {6,2,2,8,8},
    {6,4,0,6,4}, {6,5,0,6,5}, {6,7,0,6,1}, {6,8,0,6,2}, {7,0,3,3,7},
    {7,0,4,4,7}, {7,1,6,0,6}, {7,1,7,1,6}, {7,3,0,7,3}, {7,4,0,7,4},
    {7,6,1,6,0}, {7,7,1,6,1}, {8,0,3,3,8}, {8,0,5,5,8}, {8,2,6,0,6},
    {8,2,8,2,6}, {8,3,0,8,3}, {8,5,0,8,5}, {8,6,2,6,0}, {8,8,2,6,2}
};

/* Part 0: every table entry must lie in its index domain before any lookup is made. */
static int verify_table_domains(void) {
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            if (TAO_E[i][j] < 0 || TAO_E[i][j] > 2) return 0;
        }
    }
    for (int i = 0; i < 90; i++) {
        for (int k = 0; k < 5; k++) {
            if (CODES90[i][k] > 8u) return 0;
        }
    }
    return 1;
}

/* Total on uint8_t: an out-of-range symbol maps to 0, which can never satisfy |z|^2 = 16. */
static ZOV sym9_val(uint8_t code) {
    static const int32_t T[9][4] = {
        { 4,  0,  0,  0}, { 0,  0,  1,  0}, { 2,  0, -1,  0},
        { 0,  4,  0,  0}, { 0,  0,  0,  1}, { 0,  2,  0, -1},
        {-4, -4,  0,  0}, { 0,  0, -1, -1}, {-2, -2,  1,  1}
    };
    if (code > 8u) return zov_make(0, 0, 0, 0);
    return zov_make(T[code][0], T[code][1], T[code][2], T[code][3]);
}

static int verify_exact_algebra(void) {
    ZOV wp[3];
    wp[0] = zov_make(1, 0, 0, 0);
    wp[1] = zov_make(0, 1, 0, 0);
    wp[2] = zov_make(-1, -1, 0, 0);

    /* 1. Verify S_6 * S_6^* = 6 * I_6 and S_6^* * S_6 = 6 * I_6 */
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            ZOV sum_l = zov_make(0, 0, 0, 0);
            ZOV sum_r = zov_make(0, 0, 0, 0);
            for (int k = 0; k < 6; k++) {
                sum_l = zov_add(sum_l, zov_mul(wp[TAO_E[i][k]], zov_conj(wp[TAO_E[j][k]])));
                sum_r = zov_add(sum_r, zov_mul(zov_conj(wp[TAO_E[k][i]]), wp[TAO_E[k][j]]));
            }
            ZOV target = (i == j) ? zov_make(6, 0, 0, 0) : zov_make(0, 0, 0, 0);
            if (!zov_eq(sum_l, target) || !zov_eq(sum_r, target)) return 0;
        }
    }

    /* 2. Verify all 90 roots are distinct and unbiased to I_6 and S_6/sqrt(6) */
    ZOV roots[90][6];
    for (int idx = 0; idx < 90; idx++) {
        roots[idx][0] = sym9_val(0);
        for (int r = 1; r < 6; r++) roots[idx][r] = sym9_val(CODES90[idx][r - 1]);
        for (int prev = 0; prev < idx; prev++) {
            int same = 1;
            for (int r = 0; r < 6; r++) if (!zov_eq(roots[idx][r], roots[prev][r])) same = 0;
            if (same) return 0;
        }
        for (int r = 0; r < 6; r++) {
            if (!zov_eq(zov_mul(roots[idx][r], zov_conj(roots[idx][r])), zov_make(16, 0, 0, 0)))
                return 0;
        }
        for (int c = 0; c < 6; c++) {
            ZOV sc = zov_make(0, 0, 0, 0);
            for (int r = 0; r < 6; r++) {
                sc = zov_add(sc, zov_mul(zov_conj(wp[TAO_E[r][c]]), roots[idx][r]));
            }
            if (!zov_eq(zov_mul(sc, zov_conj(sc)), zov_make(96, 0, 0, 0)))
                return 0;
        }
    }

    /* 3. Verify 0 orthogonal pairs across all 90 x 90 = 8,100 pairs */
    ZOV zero = zov_make(0, 0, 0, 0);
    for (int i = 0; i < 90; i++) {
        for (int j = 0; j < 90; j++) {
            ZOV ip = zero;
            for (int r = 0; r < 6; r++) {
                ip = zov_add(ip, zov_mul(zov_conj(roots[i][r]), roots[j][r]));
            }
            if (zov_eq(ip, zero)) return 0;
        }
    }
    return 1;
}

/* ============= PART 2: PURE INTEGER Q24 INTERVAL TORUS CERTIFIER ============= */

/*
 * Fixed-point scale: S = 2^24 = 16,777,216.
 * Any product of two Q24 numbers of magnitude <= 32*S fits cleanly in int64_t:
 *   (32 * 2^24)^2 = 2^58 < 2^63 - 1.
 */
#define Q_SHIFT 24
#define Q_ONE   (1LL << Q_SHIFT)

/* Rigorous enclosure of constants in Q24 (S = 2^24 = 16,777,216):
 *   pi        = 3.14159265358979323846... * 2^24 = 52707178.533289... -> [52707178, 52707179]
 *   sqrt(6)   = 2.44948974278317809820... * 2^24 = 41095618.504458... -> [41095618, 41095619]
 *   sqrt(2)   = 1.41421356237309504880... * 2^24 = 23726566.406063... -> >= 23726566
 *   sqrt(29/6)= 2.19848432637882004744... * 2^24 = 36884446.416272... -> <= 36884447
 *     Exact integer check: 6 * 36884446^2 < 29 * 2^48 < 6 * 36884447^2.
 */
#define PI_LO       52707178LL
#define PI_HI       52707179LL
#define SQRT6_LO    41095618LL
#define SQRT6_HI    41095619LL
#define SQRT2_LO    23726566LL
#define SQRT29_6_HI 36884447LL

typedef struct {
    int64_t lo, hi;
} Iv;

static Iv iv_make(int64_t lo, int64_t hi) { Iv r; r.lo = lo; r.hi = hi; return r; }
static Iv iv_add(Iv a, Iv b) { return iv_make(a.lo + b.lo, a.hi + b.hi); }
static Iv iv_sub(Iv a, Iv b) { return iv_make(a.lo - b.hi, a.hi - b.lo); }
static Iv iv_neg(Iv a) { return iv_make(-a.hi, -a.lo); }

static int64_t sdiv_floor(int64_t num, int64_t den) {
    /* den > 0 */
    int64_t q = num / den;
    int64_t r = num % den;
    if (r < 0) q -= 1;
    return q;
}

static int64_t sdiv_ceil(int64_t num, int64_t den) {
    /* den > 0 */
    int64_t q = num / den;
    int64_t r = num % den;
    if (r > 0) q += 1;
    return q;
}

static Iv iv_mul(Iv a, Iv b) {
    int64_t p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    int64_t mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p3 < mn) mn = p3;
    if (p4 < mn) mn = p4;
    if (p2 > mx) mx = p2;
    if (p3 > mx) mx = p3;
    if (p4 > mx) mx = p4;
    return iv_make(sdiv_floor(mn, Q_ONE), sdiv_ceil(mx, Q_ONE));
}

static Iv iv_abs(Iv a) {
    if (a.lo >= 0) return a;
    if (a.hi <= 0) return iv_make(-a.hi, -a.lo);
    int64_t mx = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_make(0, mx);
}

static uint64_t u64_isqrt_floor(uint64_t x) {
    uint64_t res = 0;
    uint64_t bit = 1ULL << 62;
    while (bit > x) bit >>= 2;
    while (bit != 0) {
        if (x >= res + bit) {
            x -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return res;
}

/* For non-negative Q24 interval a (a.lo >= 0), enclose sqrt(a) in Q24:
 * sqrt(a_real) = sqrt((a_q24 * 2^24)) / 2^24 -> we compute isqrt(a_q24 << 24)!
 * Since a_q24 <= 64 * 2^24 = 2^30, (a_q24 << 24) <= 2^54 < 2^64! */
static Iv iv_sqrt_nonneg(Iv a) {
    uint64_t ulo = (a.lo > 0) ? ((uint64_t)a.lo << Q_SHIFT) : 0ULL;
    uint64_t uhi = (a.hi > 0) ? ((uint64_t)a.hi << Q_SHIFT) : 0ULL;
    uint64_t rlo = u64_isqrt_floor(ulo);
    uint64_t rhi = u64_isqrt_floor(uhi);
    if (rhi * rhi < uhi) rhi += 1ULL;
    return iv_make((int64_t)rlo, (int64_t)rhi);
}

/*
 * Rigorous alternating-series Taylor enclosure of cos(x) and sin(x) for x in [0, pi/2]:
 *   For x in [0, pi/2] (0 <= x_real <= 1.58):
 *     cos(x) = 1 - x^2/2! + x^4/4! - x^6/6! + x^8/8! - R_c,  0 <= R_c <= x^10 / 10! <= 2^10 / 3628800 < 0.00029 -> <= 4800 in Q24.
 *     sin(x) = x - x^3/3! + x^5/5! - x^7/7! + x^9/9! - R_s,  0 <= R_s <= x^11 / 11! <= 2^11 / 39916800 < 0.000052 -> <= 900 in Q24.
 *   Evaluated with rigorous interval arithmetic Iv so rounding at every division is enclosed!
 */
static void iv_cos_sin_quad1(Iv x, Iv *cos_out, Iv *sin_out) {
    Iv x2 = iv_mul(x, x);
    Iv x3 = iv_mul(x2, x);
    Iv x4 = iv_mul(x2, x2);
    Iv x5 = iv_mul(x4, x);
    Iv x6 = iv_mul(x4, x2);
    Iv x7 = iv_mul(x6, x);
    Iv x8 = iv_mul(x4, x4);
    Iv x9 = iv_mul(x8, x);

    Iv t2 = iv_make(sdiv_floor(x2.lo, 2), sdiv_ceil(x2.hi, 2));
    Iv t4 = iv_make(sdiv_floor(x4.lo, 24), sdiv_ceil(x4.hi, 24));
    Iv t6 = iv_make(sdiv_floor(x6.lo, 720), sdiv_ceil(x6.hi, 720));
    Iv t8 = iv_make(sdiv_floor(x8.lo, 40320), sdiv_ceil(x8.hi, 40320));

    Iv c = iv_make(Q_ONE, Q_ONE);
    c = iv_sub(c, t2);
    c = iv_add(c, t4);
    c = iv_sub(c, t6);
    c = iv_add(c, t8);
    c.lo -= 4800; /* encloses -x^10/10! <= 0 */
    if (c.lo < 0) c.lo = 0;
    if (c.hi > Q_ONE) c.hi = Q_ONE;

    Iv s3 = iv_make(sdiv_floor(x3.lo, 6), sdiv_ceil(x3.hi, 6));
    Iv s5 = iv_make(sdiv_floor(x5.lo, 120), sdiv_ceil(x5.hi, 120));
    Iv s7 = iv_make(sdiv_floor(x7.lo, 5040), sdiv_ceil(x7.hi, 5040));
    Iv s9 = iv_make(sdiv_floor(x9.lo, 362880), sdiv_ceil(x9.hi, 362880));

    Iv s = x;
    s = iv_sub(s, s3);
    s = iv_add(s, s5);
    s = iv_sub(s, s7);
    s = iv_add(s, s9);
    s.lo -= 900; /* encloses -x^11/11! <= 0 */
    if (s.lo < 0) s.lo = 0;
    if (s.hi > Q_ONE) s.hi = Q_ONE;

    *cos_out = c;
    *sin_out = s;
}

/* Enclose exp(2*pi*i * n / d) for 0 <= n < d */
static void iv_cis_frac(int n, int d, Iv *re_out, Iv *im_out) {
    /* Reduce n/d into quadrants of [0, 1):
     *   4*n / d gives quadrant q in {0, 1, 2, 3}. */
    int n4 = 4 * n;
    int quad = n4 / d;
    int rem = n4 % d; /* angle in quadrant is (rem / d) * (pi / 2) */
    Iv x = iv_make(sdiv_floor(PI_LO * (int64_t)rem, 2LL * (int64_t)d),
                   sdiv_ceil(PI_HI * (int64_t)rem, 2LL * (int64_t)d));
    Iv c, s;
    iv_cos_sin_quad1(x, &c, &s);
    if (quad == 0) {
        *re_out = c; *im_out = s;
    } else if (quad == 1) {
        /* pi/2 + x: cos = -sin(x), sin = cos(x) */
        *re_out = iv_neg(s); *im_out = c;
    } else if (quad == 2) {
        /* pi + x: cos = -cos(x), sin = -sin(x) */
        *re_out = iv_neg(c); *im_out = iv_neg(s);
    } else {
        /* 3*pi/2 + x: cos = sin(x), sin = -cos(x) */
        *re_out = s; *im_out = iv_neg(c);
    }
}

typedef struct { uint16_t b[5]; } Bin5;

typedef struct {
    Bin5 center;
    int64_t rad_hi; /* certified upper bound on cluster radius in Q24 */
} LabelBall;

static int64_t bin5_cycle_nval(int m, const uint16_t a[5], const uint16_t b[5]) {
    int64_t sum_d = 0, sum_d2 = 0;
    for (int k = 0; k < 5; k++) {
        int d = ((int)a[k] - (int)b[k] + m / 2) % m - m / 2;
        if (d < -m / 2) d += m;
        sum_d += d;
        sum_d2 += (int64_t)d * (int64_t)d;
    }
    return 6LL * sum_d2 - sum_d * sum_d;
}

static int torus_retain_cand(int m, int m6, int64_t t_hi,
                             const Iv *tab_re, const Iv *tab_im, Bin5 cand) {
    for (int c = 0; c < 6; c++) {
        Iv zr[5], zi[5];
        Iv sr = iv_make(Q_ONE, Q_ONE), si = iv_make(0, 0);
        for (int r = 1; r < 6; r++) {
            int ang = (3 * (2 * (int)cand.b[r - 1] + 1) - 2 * m * TAO_E[r][c]) % m6;
            if (ang < 0) ang += m6;
            zr[r - 1] = tab_re[ang];
            zi[r - 1] = tab_im[ang];
            sr = iv_add(sr, zr[r - 1]);
            si = iv_add(si, zi[r - 1]);
        }
        Iv norm2 = iv_add(iv_mul(sr, sr), iv_mul(si, si));
        Iv abs_s = iv_sqrt_nonneg(norm2);
        /* Check 1: ||s| - sqrt(6)| > 5*t => strict lower bound > 5*t_hi */
        Iv diff1 = iv_abs(iv_sub(abs_s, iv_make(SQRT6_LO, SQRT6_HI)));
        if (diff1.lo > 5LL * t_hi) return 0;

        /* Check 2: ||s|^2 - 6| > 2*t * sum_r |Im(conj(s)*z_r)| + t^2 * (25 + 5*|s|) */
        Iv lhs = iv_abs(iv_sub(norm2, iv_make(6LL * Q_ONE, 6LL * Q_ONE)));
        int64_t sum_im_hi = 0;
        for (int r = 0; r < 5; r++) {
            Iv im_part = iv_sub(iv_mul(sr, zi[r]), iv_mul(si, zr[r]));
            sum_im_hi += iv_abs(im_part).hi;
        }
        int64_t term1_hi = sdiv_ceil(2LL * t_hi * sum_im_hi, Q_ONE);
        int64_t t2_hi = sdiv_ceil(t_hi * t_hi, Q_ONE);
        int64_t term2_hi = sdiv_ceil(t2_hi * (25LL * Q_ONE + 5LL * abs_s.hi), Q_ONE);
        if (lhs.lo > term1_hi + term2_hi) return 0;
    }
    return 1;
}

static int run_torus_sweep(Bin5 **kept_out, size_t *n_kept_out) {
    static const int levels[7] = {6, 12, 24, 48, 96, 192, 384};
    size_t cap = 30000;
    Bin5 *kept = (Bin5 *)malloc(cap * sizeof(Bin5));
    Bin5 *next_kept = (Bin5 *)malloc(cap * sizeof(Bin5));
    if (!kept || !next_kept) { free(kept); free(next_kept); return 0; }
    size_t n_kept = 0;

    for (int lv = 0; lv < 7; lv++) {
        int m = levels[lv], m6 = 6 * m;
        Iv *tab_re = (Iv *)malloc((size_t)m6 * sizeof(Iv));
        Iv *tab_im = (Iv *)malloc((size_t)m6 * sizeof(Iv));
        if (!tab_re || !tab_im) {
            free(tab_re); free(tab_im); free(kept); free(next_kept);
            return 0;
        }
        for (int n = 0; n < m6; n++) iv_cis_frac(n, m6, &tab_re[n], &tab_im[n]);

        int64_t t_hi = sdiv_ceil(PI_HI, (int64_t)m);
        size_t out_cnt = 0;
        size_t outer = (lv == 0) ? 7776U : (n_kept * 32U);
        for (size_t idx = 0; idx < outer; idx++) {
            Bin5 cand;
            if (lv == 0) {
                size_t tmp = idx;
                for (int k = 4; k >= 0; k--) { cand.b[k] = (uint16_t)(tmp % 6U); tmp /= 6U; }
            } else {
                Bin5 p = kept[idx >> 5];
                unsigned bits = (unsigned)(idx & 31U);
                for (int k = 0; k < 5; k++) {
                    cand.b[k] = (uint16_t)(2U * p.b[k] + ((bits >> (4 - k)) & 1U));
                }
            }
            if (torus_retain_cand(m, m6, t_hi, tab_re, tab_im, cand)) {
                if (out_cnt >= cap) {
                    fprintf(stderr, "Cap exceeded!\n");
                    free(tab_re); free(tab_im); free(kept); free(next_kept);
                    return 0;
                }
                next_kept[out_cnt++] = cand;
            }
        }
        free(tab_re); free(tab_im);
        for (size_t i = 0; i < out_cnt; i++) kept[i] = next_kept[i];
        n_kept = out_cnt;
        printf("  Level M=%3d: tested=%7zu, kept=%5zu\n", m, outer, n_kept);
    }
    free(next_kept);
    *kept_out = kept;
    *n_kept_out = n_kept;
    return 1;
}

static int cluster_torus_bins(int m, const Bin5 *kept, size_t n_kept,
                              LabelBall labels[256], int *n_labels_out) {
    uint8_t *used = (uint8_t *)calloc(n_kept ? n_kept : 1u, 1u);
    int n_labels = 0;
    if (!used) return 0;

    for (size_t i = 0; i < n_kept; i++) {
        if (used[i]) continue;
        if (n_labels >= 256) {
            fprintf(stderr, "Too many labels!\n");
            free(used); return 0;
        }
        Bin5 c = kept[i];
        int64_t max_n = 0;
        for (size_t j = i; j < n_kept; j++) {
            if (used[j]) continue;
            int64_t n_val = bin5_cycle_nval(m, kept[j].b, c.b);
            if (n_val * 40000LL <= 54LL * (int64_t)m * (int64_t)m) {
                used[j] = 1;
                if (n_val > max_n) max_n = n_val;
            }
        }
        int64_t q_ratio_hi = sdiv_ceil(max_n * Q_ONE, 6LL * (int64_t)m * (int64_t)m);
        int64_t rad_hi = iv_sqrt_nonneg(iv_make(0, q_ratio_hi)).hi +
                         sdiv_ceil(SQRT29_6_HI, 2LL * (int64_t)m);
        if (!(sdiv_ceil(4LL * PI_HI * rad_hi, Q_ONE) < SQRT2_LO)) {
            fprintf(stderr, "FAIL: cluster radius too wide for single-ray guarantee!\n");
            free(used); return 0;
        }
        labels[n_labels].center = c;
        labels[n_labels].rad_hi = rad_hi;
        n_labels++;
    }
    free(used);
    *n_labels_out = n_labels;
    return 1;
}

static int verify_root_bijection(int m, const Bin5 *kept, size_t n_kept,
                                 const LabelBall *labels, int n_labels) {
    static const uint16_t SYM_BIN384[9] = {0, 80, 303, 128, 208, 47, 256, 336, 175};
    int ball_hits[90];

    if (n_labels != 90) {
        fprintf(stderr, "FAIL: expected 90 isolated balls, got %d!\n", n_labels);
        return 0;
    }
    for (int a = 0; a < 90; a++) ball_hits[a] = 0;
    for (int idx = 0; idx < 90; idx++) {
        uint16_t rb[5];
        int matched_ball = -1;
        for (int k = 0; k < 5; k++) rb[k] = SYM_BIN384[CODES90[idx][k]];
        for (int a = 0; a < 90; a++) {
            int64_t n_val = bin5_cycle_nval(m, rb, labels[a].center.b);
            if (n_val * 40000LL <= 54LL * (int64_t)m * (int64_t)m) {
                int in_kept = 0;
                for (size_t j = 0; j < n_kept; j++) {
                    int eq = 1;
                    for (int k = 0; k < 5; k++) {
                        if (kept[j].b[k] != rb[k]) { eq = 0; break; }
                    }
                    if (eq) { in_kept = 1; break; }
                }
                if (!in_kept || matched_ball != -1) {
                    fprintf(stderr, "FAIL: root %d ambiguous or missing from kept bins!\n", idx);
                    return 0;
                }
                matched_ball = a;
            }
        }
        if (matched_ball < 0) {
            fprintf(stderr, "FAIL: exact root %d not enclosed by any cluster ball!\n", idx);
            return 0;
        }
        ball_hits[matched_ball]++;
    }
    for (int a = 0; a < 90; a++) {
        if (ball_hits[a] != 1) {
            fprintf(stderr, "FAIL: ball %d hit %d times (expected 1)!\n", a, ball_hits[a]);
            return 0;
        }
    }
    return 1;
}

static int count_orthogonality_edges(int m, const LabelBall *labels, int n_labels, int *edges_out) {
    Iv *mtab_re = (Iv *)malloc((size_t)m * sizeof(Iv));
    Iv *mtab_im = (Iv *)malloc((size_t)m * sizeof(Iv));
    int64_t two_pi_sqrt6_hi = sdiv_ceil(2LL * PI_HI * SQRT6_HI, Q_ONE);
    int surviving_edges = 0;

    if (!mtab_re || !mtab_im) { free(mtab_re); free(mtab_im); return 0; }
    for (int n = 0; n < m; n++) iv_cis_frac(n, m, &mtab_re[n], &mtab_im[n]);

    for (int a = 0; a < n_labels; a++) {
        for (int b = 0; b < a; b++) {
            Iv sr = iv_make(Q_ONE, Q_ONE), si = iv_make(0, 0);
            for (int k = 0; k < 5; k++) {
                int diff = ((int)labels[a].center.b[k] - (int)labels[b].center.b[k]) % m;
                if (diff < 0) diff += m;
                sr = iv_add(sr, mtab_re[diff]);
                si = iv_add(si, mtab_im[diff]);
            }
            Iv norm2 = iv_add(iv_mul(sr, sr), iv_mul(si, si));
            Iv abs_s = iv_sqrt_nonneg(norm2);
            int64_t r_hi = labels[a].rad_hi + labels[b].rad_hi;
            int64_t lip1_hi = sdiv_ceil(two_pi_sqrt6_hi * r_hi, Q_ONE);
            if (abs_s.lo <= lip1_hi) surviving_edges++;
        }
    }
    free(mtab_re); free(mtab_im);
    *edges_out = surviving_edges;
    return 1;
}

/* ============= PART 3: UNMODIFIED LEAN 4.36.0 (`lean -c`) M5 SWAR KERNEL SLICE ============= */

/* The slice below is byte-verbatim tool output. Its shim defines `static inline` primitives
   that a given slice need not use; clang reports those under -Wunused-function. */
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#endif
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
#ifndef TRISM_SCALAR_SHIM_V2_H
#define TRISM_SCALAR_SHIM_V2_H
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#define TRISM_HD
#if defined(__GNUC__) || defined(__clang__)
#define TRISM_NOINLINE __attribute__((noinline))
#else
#define TRISM_NOINLINE
#endif
#if defined(__GNUC__) || defined(__clang__)
#define TRISM_OPTIONAL __attribute__((unused))
#else
#define TRISM_OPTIONAL
#endif
#define TRISM_SCALAR_DEV_INLINE static TRISM_HD inline
#define TRISM_SCALAR_DEV_LARGE static TRISM_OPTIONAL TRISM_HD
#ifdef TRISM_SCALAR_OBJECT_MODE
#define TRISM_SCALAR_EXPORT_INLINE TRISM_HD
#define TRISM_SCALAR_EXPORT_LARGE TRISM_HD
#else
#define TRISM_SCALAR_EXPORT_INLINE TRISM_SCALAR_DEV_INLINE
#define TRISM_SCALAR_EXPORT_LARGE TRISM_SCALAR_DEV_LARGE
#endif
#define TRISM_PRIM static TRISM_HD inline
#define LEAN_LIKELY(x) (x)
#define LEAN_UNLIKELY(x) (x)
typedef void lean_object;
typedef lean_object *lean_obj_res;
typedef lean_object *lean_obj_arg;
typedef lean_object *b_lean_obj_arg;
#define lean_obj_once(loc, tok, init) ((init)())
#define lean_uint8_once(loc, tok, init) ((init)())
#define lean_uint16_once(loc, tok, init) ((init)())
#define lean_uint32_once(loc, tok, init) ((init)())
#define lean_uint64_once(loc, tok, init) ((init)())
#define lean_usize_once(loc, tok, init) ((init)())
TRISM_PRIM uint64_t trism_scalar_cstr_to_u64(const char *s) {
    uint64_t n = 0u; unsigned base = 10u;
    if (!s) return 0u;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) { base = 16u; s += 2; }
    else if (s[0] == '0' && (s[1] == 'b' || s[1] == 'B')) { base = 2u; s += 2; }
    for (; *s; ++s) {
        unsigned d;
        if (*s == '_') continue;
        if (*s >= '0' && *s <= '9') d = (unsigned)(*s - '0');
        else if (*s >= 'a' && *s <= 'f') d = (unsigned)(*s - 'a') + 10u;
        else if (*s >= 'A' && *s <= 'F') d = (unsigned)(*s - 'A') + 10u;
        else return 0u;
        n = n * base + d;
    }
    return n;
}
TRISM_PRIM lean_obj_res lean_box(size_t a) { return (lean_obj_res)(uintptr_t)a; }
TRISM_PRIM lean_obj_res lean_unsigned_to_nat(unsigned a) { return lean_box((size_t)a); }
TRISM_PRIM lean_obj_res lean_cstr_to_nat(const char *s) { return lean_box((size_t)trism_scalar_cstr_to_u64(s)); }
TRISM_PRIM lean_obj_res lean_nat_to_int(lean_obj_arg a) { return a; }
TRISM_PRIM lean_obj_res lean_int_neg(b_lean_obj_arg a) { return lean_box((size_t)(0ULL - (uint64_t)(uintptr_t)a)); }
TRISM_PRIM lean_obj_res lean_nat_shiftr(b_lean_obj_arg a, b_lean_obj_arg k) {
    uint64_t n = (uint64_t)(uintptr_t)k;
    return lean_box((size_t)(n < 64u ? ((uint64_t)(uintptr_t)a >> n) : 0u));
}
#define TRISM_COMMON(N,T,W) \
TRISM_PRIM T lean_##N##_of_nat(b_lean_obj_arg a) { return (T)(uint64_t)(uintptr_t)a; } \
TRISM_PRIM T lean_##N##_add(T a, T b) { return (T)(1U*a + b); } \
TRISM_PRIM T lean_##N##_sub(T a, T b) { return (T)(1U*a - b); } \
TRISM_PRIM T lean_##N##_mul(T a, T b) { return (T)(1U*a * b); } \
TRISM_PRIM T lean_##N##_neg(T a) { return (T)(0U - a); } \
TRISM_PRIM T lean_##N##_land(T a, T b) { return (T)(a & b); } \
TRISM_PRIM T lean_##N##_lor(T a, T b) { return (T)(a | b); } \
TRISM_PRIM T lean_##N##_xor(T a, T b) { return (T)(a ^ b); } \
TRISM_PRIM T lean_##N##_complement(T a) { return (T)~(1U*a); } \
TRISM_PRIM T lean_##N##_shift_left(T a, T b) { return (T)((1U*a) << (b & (W-1U))); } \
TRISM_PRIM uint8_t lean_##N##_dec_eq(T a, T b) { return (uint8_t)(a == b); }
#define TRISM_UNSIGNED(N,T,W) \
TRISM_COMMON(N,T,W) \
TRISM_PRIM lean_obj_res lean_##N##_to_nat(T a) { return lean_box((size_t)a); } \
TRISM_PRIM T lean_##N##_of_nat_mk(lean_obj_arg a) { return lean_##N##_of_nat(a); } \
TRISM_PRIM T lean_##N##_div(T a, T b) { return b ? (T)(a / b) : 0; } \
TRISM_PRIM T lean_##N##_mod(T a, T b) { return b ? (T)(a % b) : a; } \
TRISM_PRIM T lean_##N##_shift_right(T a, T b) { return (T)(a >> (b & (W-1U))); } \
TRISM_PRIM uint8_t lean_##N##_dec_lt(T a, T b) { return (uint8_t)(a < b); } \
TRISM_PRIM uint8_t lean_##N##_dec_le(T a, T b) { return (uint8_t)(a <= b); } \
TRISM_PRIM uint8_t lean_##N##_to_uint8(T a) { return (uint8_t)a; } \
TRISM_PRIM uint16_t lean_##N##_to_uint16(T a) { return (uint16_t)a; } \
TRISM_PRIM uint32_t lean_##N##_to_uint32(T a) { return (uint32_t)a; } \
TRISM_PRIM uint64_t lean_##N##_to_uint64(T a) { return (uint64_t)a; } \
TRISM_PRIM size_t lean_##N##_to_usize(T a) { return (size_t)a; }
#define TRISM_SIGNED(N,T,W) \
TRISM_COMMON(N,T,W) \
TRISM_PRIM T lean_##N##_of_int(b_lean_obj_arg a) { return (T)(int64_t)(intptr_t)(uintptr_t)a; } \
TRISM_PRIM T trism_##N##_mask(T a) { return (T)(0U - (a >> (W-1U))); } \
TRISM_PRIM T lean_##N##_abs(T a) { return trism_##N##_mask(a) ? lean_##N##_neg(a) : a; } \
TRISM_PRIM T lean_##N##_div(T a, T b) { if (!b) return 0; T q = (T)(lean_##N##_abs(a) / lean_##N##_abs(b)); return trism_##N##_mask((T)(a ^ b)) ? lean_##N##_neg(q) : q; } \
TRISM_PRIM T lean_##N##_mod(T a, T b) { return lean_##N##_sub(a, lean_##N##_mul(b, lean_##N##_div(a,b))); } \
TRISM_PRIM T lean_##N##_shift_right(T a, T b) { T m = trism_##N##_mask(a); return (T)(((a ^ m) >> (b & (W-1U))) ^ m); } \
TRISM_PRIM uint8_t lean_##N##_dec_lt(T a, T b) { return trism_##N##_mask((T)(a ^ b)) ? (uint8_t)(a > b) : (uint8_t)(a < b); } \
TRISM_PRIM uint8_t lean_##N##_dec_le(T a, T b) { return (uint8_t)(!lean_##N##_dec_lt(b,a)); }
TRISM_UNSIGNED(uint8, uint8_t, 8)
TRISM_UNSIGNED(uint16, uint16_t, 16)
TRISM_UNSIGNED(uint32, uint32_t, 32)
TRISM_UNSIGNED(uint64, uint64_t, 64)
TRISM_UNSIGNED(usize, size_t, ((unsigned)(sizeof(size_t)*CHAR_BIT)))
TRISM_SIGNED(int8, uint8_t, 8)
TRISM_SIGNED(int16, uint16_t, 16)
TRISM_SIGNED(int32, uint32_t, 32)
TRISM_SIGNED(int64, uint64_t, 64)
TRISM_SIGNED(isize, size_t, ((unsigned)(sizeof(size_t)*CHAR_BIT)))
TRISM_PRIM uint32_t lean_bool_to_uint32(uint8_t a) { return (uint32_t)(a & 1U); }
TRISM_PRIM uint64_t lean_bool_to_uint64(uint8_t a) { return (uint64_t)(a & 1U); }
#undef TRISM_UNSIGNED
#undef TRISM_SIGNED
#undef TRISM_COMMON
#undef TRISM_PRIM
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef TRISM_SCALAR_INLINE_THRESHOLD
#define TRISM_LOCAL_THRESHOLD TRISM_SCALAR_INLINE_THRESHOLD
#else
#define TRISM_LOCAL_THRESHOLD 64
#endif
#if 17 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_scalarPhase64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_scalarPhase64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_scalarPhase64 uint64_t l_TaoS6Mub_scalarPhase64(uint64_t v_s_1422_);
#if 27 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_scalarPhaseDiff64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_scalarPhaseDiff64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_scalarPhaseDiff64 uint64_t l_TaoS6Mub_scalarPhaseDiff64(uint64_t v_p_1458_, uint64_t v_q_1459_);
#if 47 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_scalarRad64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_scalarRad64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_scalarRad64 uint64_t l_TaoS6Mub_scalarRad64(uint64_t v_s_1434_);
#if 15 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_pack4__64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_pack4__64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_pack4__64 uint64_t l_TaoS6Mub_pack4__64(uint64_t v_la_1401_, uint64_t v_lb_1402_, uint64_t v_lc_1403_, uint64_t v_ld_1404_);
#if 21 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_radLiftPack64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_radLiftPack64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_radLiftPack64 uint64_t l_TaoS6Mub_radLiftPack64(uint64_t v_dp_1476_, uint64_t v_ba_1477_, uint64_t v_mga_1478_, uint64_t v_bc_1479_, uint64_t v_mgc_1480_);
#if 121 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_kroneckerPair64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_kroneckerPair64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_kroneckerPair64 uint64_t l_TaoS6Mub_kroneckerPair64(uint64_t v_x_1502_, uint64_t v_y_1503_);
#if 23 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_kroneckerInner64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_kroneckerInner64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_kroneckerInner64 uint64_t l_TaoS6Mub_kroneckerInner64(uint64_t v_u1_1567_, uint64_t v_u2_1568_, uint64_t v_u3_1569_, uint64_t v_u4_1570_, uint64_t v_u5_1571_, uint64_t v_w1_1572_, uint64_t v_w2_1573_, uint64_t v_w3_1574_, uint64_t v_w4_1575_, uint64_t v_w5_1576_);
#if 17 > TRISM_LOCAL_THRESHOLD
#define TRISM_Q_l_TaoS6Mub_kroneckerNonOrth64 TRISM_SCALAR_EXPORT_LARGE
#else
#define TRISM_Q_l_TaoS6Mub_kroneckerNonOrth64 TRISM_SCALAR_EXPORT_INLINE
#endif
TRISM_Q_l_TaoS6Mub_kroneckerNonOrth64 uint64_t l_TaoS6Mub_kroneckerNonOrth64(uint64_t v_u1_1611_, uint64_t v_u2_1612_, uint64_t v_u3_1613_, uint64_t v_u4_1614_, uint64_t v_u5_1615_, uint64_t v_w1_1616_, uint64_t v_w2_1617_, uint64_t v_w3_1618_, uint64_t v_w4_1619_, uint64_t v_w5_1620_);
TRISM_Q_l_TaoS6Mub_scalarPhase64 uint64_t l_TaoS6Mub_scalarPhase64(uint64_t v_s_1422_){
_start:
{
uint64_t v___x_1423_; uint8_t v___x_1424_; 
v___x_1423_ = 3ULL;
v___x_1424_ = lean_uint64_dec_lt(v_s_1422_, v___x_1423_);
if (v___x_1424_ == 0)
{
uint64_t v___x_1425_; uint8_t v___x_1426_; 
v___x_1425_ = 6ULL;
v___x_1426_ = lean_uint64_dec_lt(v_s_1422_, v___x_1425_);
if (v___x_1426_ == 0)
{
uint64_t v___x_1427_; 
v___x_1427_ = 2ULL;
return v___x_1427_;
}
else
{
uint64_t v___x_1428_; 
v___x_1428_ = 1ULL;
return v___x_1428_;
}
}
else
{
uint64_t v___x_1429_; 
v___x_1429_ = 0ULL;
return v___x_1429_;
}
}
}
TRISM_Q_l_TaoS6Mub_scalarPhaseDiff64 uint64_t l_TaoS6Mub_scalarPhaseDiff64(uint64_t v_p_1458_, uint64_t v_q_1459_){
_start:
{
uint64_t v___x_1460_; uint8_t v___x_1461_; 
v___x_1460_ = 1ULL;
v___x_1461_ = lean_uint64_dec_lt(v_p_1458_, v___x_1460_);
if (v___x_1461_ == 0)
{
uint64_t v___x_1462_; uint8_t v___x_1463_; 
v___x_1462_ = 2ULL;
v___x_1463_ = lean_uint64_dec_lt(v_p_1458_, v___x_1462_);
if (v___x_1463_ == 0)
{
uint8_t v___x_1464_; 
v___x_1464_ = lean_uint64_dec_lt(v_q_1459_, v___x_1460_);
if (v___x_1464_ == 0)
{
uint8_t v___x_1465_; 
v___x_1465_ = lean_uint64_dec_lt(v_q_1459_, v___x_1462_);
if (v___x_1465_ == 0)
{
uint64_t v___x_1466_; 
v___x_1466_ = 0ULL;
return v___x_1466_;
}
else
{
return v___x_1462_;
}
}
else
{
return v___x_1460_;
}
}
else
{
uint8_t v___x_1467_; 
v___x_1467_ = lean_uint64_dec_lt(v_q_1459_, v___x_1460_);
if (v___x_1467_ == 0)
{
uint8_t v___x_1468_; 
v___x_1468_ = lean_uint64_dec_lt(v_q_1459_, v___x_1462_);
if (v___x_1468_ == 0)
{
return v___x_1460_;
}
else
{
uint64_t v___x_1469_; 
v___x_1469_ = 0ULL;
return v___x_1469_;
}
}
else
{
return v___x_1462_;
}
}
}
else
{
return v_q_1459_;
}
}
}
TRISM_Q_l_TaoS6Mub_scalarRad64 uint64_t l_TaoS6Mub_scalarRad64(uint64_t v_s_1434_){
_start:
{
uint64_t v___x_1435_; uint8_t v___x_1436_; 
v___x_1435_ = 1ULL;
v___x_1436_ = lean_uint64_dec_lt(v_s_1434_, v___x_1435_);
if (v___x_1436_ == 0)
{
uint64_t v___x_1437_; uint8_t v___x_1438_; 
v___x_1437_ = 2ULL;
v___x_1438_ = lean_uint64_dec_lt(v_s_1434_, v___x_1437_);
if (v___x_1438_ == 0)
{
uint64_t v___x_1439_; uint8_t v___x_1440_; 
v___x_1439_ = 3ULL;
v___x_1440_ = lean_uint64_dec_lt(v_s_1434_, v___x_1439_);
if (v___x_1440_ == 0)
{
uint64_t v___x_1441_; uint8_t v___x_1442_; 
v___x_1441_ = 4ULL;
v___x_1442_ = lean_uint64_dec_lt(v_s_1434_, v___x_1441_);
if (v___x_1442_ == 0)
{
uint64_t v___x_1443_; uint8_t v___x_1444_; 
v___x_1443_ = 5ULL;
v___x_1444_ = lean_uint64_dec_lt(v_s_1434_, v___x_1443_);
if (v___x_1444_ == 0)
{
uint64_t v___x_1445_; uint8_t v___x_1446_; 
v___x_1445_ = 6ULL;
v___x_1446_ = lean_uint64_dec_lt(v_s_1434_, v___x_1445_);
if (v___x_1446_ == 0)
{
uint64_t v___x_1447_; uint8_t v___x_1448_; 
v___x_1447_ = 7ULL;
v___x_1448_ = lean_uint64_dec_lt(v_s_1434_, v___x_1447_);
if (v___x_1448_ == 0)
{
uint64_t v___x_1449_; uint8_t v___x_1450_; 
v___x_1449_ = 8ULL;
v___x_1450_ = lean_uint64_dec_lt(v_s_1434_, v___x_1449_);
if (v___x_1450_ == 0)
{
return v___x_1437_;
}
else
{
return v___x_1435_;
}
}
else
{
uint64_t v___x_1451_; 
v___x_1451_ = 0ULL;
return v___x_1451_;
}
}
else
{
return v___x_1437_;
}
}
else
{
return v___x_1435_;
}
}
else
{
uint64_t v___x_1452_; 
v___x_1452_ = 0ULL;
return v___x_1452_;
}
}
else
{
return v___x_1437_;
}
}
else
{
return v___x_1435_;
}
}
else
{
uint64_t v___x_1453_; 
v___x_1453_ = 0ULL;
return v___x_1453_;
}
}
}
TRISM_Q_l_TaoS6Mub_pack4__64 uint64_t l_TaoS6Mub_pack4__64(uint64_t v_la_1401_, uint64_t v_lb_1402_, uint64_t v_lc_1403_, uint64_t v_ld_1404_){
_start:
{
uint64_t v___x_1405_; uint64_t v___x_1406_; uint64_t v___x_1407_; uint64_t v___x_1408_; uint64_t v___x_1409_; uint64_t v___x_1410_; uint64_t v___x_1411_; 
v___x_1405_ = 16ULL;
v___x_1406_ = lean_uint64_shift_left(v_ld_1404_, v___x_1405_);
v___x_1407_ = lean_uint64_add(v_lc_1403_, v___x_1406_);
v___x_1408_ = lean_uint64_shift_left(v___x_1407_, v___x_1405_);
v___x_1409_ = lean_uint64_add(v_lb_1402_, v___x_1408_);
v___x_1410_ = lean_uint64_shift_left(v___x_1409_, v___x_1405_);
v___x_1411_ = lean_uint64_add(v_la_1401_, v___x_1410_);
return v___x_1411_;
}
}
TRISM_Q_l_TaoS6Mub_radLiftPack64 uint64_t l_TaoS6Mub_radLiftPack64(uint64_t v_dp_1476_, uint64_t v_ba_1477_, uint64_t v_mga_1478_, uint64_t v_bc_1479_, uint64_t v_mgc_1480_){
_start:
{
uint64_t v___x_1481_; uint8_t v___x_1482_; 
v___x_1481_ = 1ULL;
v___x_1482_ = lean_uint64_dec_lt(v_dp_1476_, v___x_1481_);
if (v___x_1482_ == 0)
{
uint64_t v___x_1483_; uint8_t v___x_1484_; 
v___x_1483_ = 2ULL;
v___x_1484_ = lean_uint64_dec_lt(v_dp_1476_, v___x_1483_);
if (v___x_1484_ == 0)
{
uint64_t v___x_1485_; 
v___x_1485_ = l_TaoS6Mub_pack4__64(v_mga_1478_, v_mga_1478_, v_mgc_1480_, v_mgc_1480_);
return v___x_1485_;
}
else
{
uint64_t v___x_1486_; uint64_t v___x_1487_; 
v___x_1486_ = 32ULL;
v___x_1487_ = l_TaoS6Mub_pack4__64(v___x_1486_, v_ba_1477_, v___x_1486_, v_bc_1479_);
return v___x_1487_;
}
}
else
{
uint64_t v___x_1488_; uint64_t v___x_1489_; 
v___x_1488_ = 32ULL;
v___x_1489_ = l_TaoS6Mub_pack4__64(v_ba_1477_, v___x_1488_, v_bc_1479_, v___x_1488_);
return v___x_1489_;
}
}
}
TRISM_Q_l_TaoS6Mub_kroneckerPair64 uint64_t l_TaoS6Mub_kroneckerPair64(uint64_t v_x_1502_, uint64_t v_y_1503_){
_start:
{
uint64_t v___x_1504_; uint64_t v___x_1505_; uint64_t v_dp_1506_; uint64_t v_ra_1507_; uint64_t v_rb_1508_; uint64_t v___x_1509_; uint8_t v___x_1510_; 
v___x_1504_ = l_TaoS6Mub_scalarPhase64(v_x_1502_);
v___x_1505_ = l_TaoS6Mub_scalarPhase64(v_y_1503_);
v_dp_1506_ = l_TaoS6Mub_scalarPhaseDiff64(v___x_1504_, v___x_1505_);
v_ra_1507_ = l_TaoS6Mub_scalarRad64(v_x_1502_);
v_rb_1508_ = l_TaoS6Mub_scalarRad64(v_y_1503_);
v___x_1509_ = 1ULL;
v___x_1510_ = lean_uint64_dec_lt(v_ra_1507_, v___x_1509_);
if (v___x_1510_ == 0)
{
uint64_t v___x_1511_; uint8_t v___x_1512_; 
v___x_1511_ = 2ULL;
v___x_1512_ = lean_uint64_dec_lt(v_ra_1507_, v___x_1511_);
if (v___x_1512_ == 0)
{
uint8_t v___x_1513_; 
v___x_1513_ = lean_uint64_dec_lt(v_rb_1508_, v___x_1509_);
if (v___x_1513_ == 0)
{
uint8_t v___x_1514_; 
v___x_1514_ = lean_uint64_dec_lt(v_rb_1508_, v___x_1511_);
if (v___x_1514_ == 0)
{
uint64_t v___x_1515_; uint64_t v___x_1516_; uint64_t v___x_1517_; uint64_t v___x_1518_; 
v___x_1515_ = 48ULL;
v___x_1516_ = 16ULL;
v___x_1517_ = 32ULL;
v___x_1518_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1515_, v___x_1516_, v___x_1517_, v___x_1517_);
return v___x_1518_;
}
else
{
uint64_t v___x_1519_; uint64_t v___x_1520_; uint64_t v___x_1521_; uint64_t v___x_1522_; uint64_t v___x_1523_; 
v___x_1519_ = 16ULL;
v___x_1520_ = 48ULL;
v___x_1521_ = 34ULL;
v___x_1522_ = 30ULL;
v___x_1523_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1519_, v___x_1520_, v___x_1521_, v___x_1522_);
return v___x_1523_;
}
}
else
{
uint64_t v___x_1524_; uint64_t v___x_1525_; uint64_t v___x_1526_; uint64_t v___x_1527_; 
v___x_1524_ = 32ULL;
v___x_1525_ = 36ULL;
v___x_1526_ = 28ULL;
v___x_1527_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1524_, v___x_1524_, v___x_1525_, v___x_1526_);
return v___x_1527_;
}
}
else
{
uint8_t v___x_1528_; 
v___x_1528_ = lean_uint64_dec_lt(v_rb_1508_, v___x_1509_);
if (v___x_1528_ == 0)
{
uint8_t v___x_1529_; 
v___x_1529_ = lean_uint64_dec_lt(v_rb_1508_, v___x_1511_);
if (v___x_1529_ == 0)
{
uint64_t v___x_1530_; uint64_t v___x_1531_; uint64_t v___x_1532_; uint64_t v___x_1533_; uint64_t v___x_1534_; 
v___x_1530_ = 20ULL;
v___x_1531_ = 44ULL;
v___x_1532_ = 30ULL;
v___x_1533_ = 34ULL;
v___x_1534_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1530_, v___x_1531_, v___x_1532_, v___x_1533_);
return v___x_1534_;
}
else
{
uint64_t v___x_1535_; uint64_t v___x_1536_; uint64_t v___x_1537_; uint64_t v___x_1538_; 
v___x_1535_ = 48ULL;
v___x_1536_ = 16ULL;
v___x_1537_ = 32ULL;
v___x_1538_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1535_, v___x_1536_, v___x_1537_, v___x_1537_);
return v___x_1538_;
}
}
else
{
uint64_t v___x_1539_; uint64_t v___x_1540_; uint64_t v___x_1541_; uint64_t v___x_1542_; uint64_t v___x_1543_; 
v___x_1539_ = 40ULL;
v___x_1540_ = 24ULL;
v___x_1541_ = 28ULL;
v___x_1542_ = 36ULL;
v___x_1543_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1539_, v___x_1540_, v___x_1541_, v___x_1542_);
return v___x_1543_;
}
}
}
else
{
uint8_t v___x_1544_; 
v___x_1544_ = lean_uint64_dec_lt(v_rb_1508_, v___x_1509_);
if (v___x_1544_ == 0)
{
uint64_t v___x_1545_; uint8_t v___x_1546_; 
v___x_1545_ = 2ULL;
v___x_1546_ = lean_uint64_dec_lt(v_rb_1508_, v___x_1545_);
if (v___x_1546_ == 0)
{
uint64_t v___x_1547_; uint64_t v___x_1548_; uint64_t v___x_1549_; uint64_t v___x_1550_; uint64_t v___x_1551_; 
v___x_1547_ = 40ULL;
v___x_1548_ = 24ULL;
v___x_1549_ = 28ULL;
v___x_1550_ = 36ULL;
v___x_1551_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1547_, v___x_1548_, v___x_1549_, v___x_1550_);
return v___x_1551_;
}
else
{
uint64_t v___x_1552_; uint64_t v___x_1553_; uint64_t v___x_1554_; uint64_t v___x_1555_; 
v___x_1552_ = 32ULL;
v___x_1553_ = 36ULL;
v___x_1554_ = 28ULL;
v___x_1555_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1552_, v___x_1552_, v___x_1553_, v___x_1554_);
return v___x_1555_;
}
}
else
{
uint64_t v___x_1556_; uint64_t v___x_1557_; uint64_t v___x_1558_; uint64_t v___x_1559_; 
v___x_1556_ = 48ULL;
v___x_1557_ = 16ULL;
v___x_1558_ = 32ULL;
v___x_1559_ = l_TaoS6Mub_radLiftPack64(v_dp_1506_, v___x_1556_, v___x_1557_, v___x_1558_, v___x_1558_);
return v___x_1559_;
}
}
}
}
TRISM_Q_l_TaoS6Mub_kroneckerInner64 uint64_t l_TaoS6Mub_kroneckerInner64(uint64_t v_u1_1567_, uint64_t v_u2_1568_, uint64_t v_u3_1569_, uint64_t v_u4_1570_, uint64_t v_u5_1571_, uint64_t v_w1_1572_, uint64_t v_w2_1573_, uint64_t v_w3_1574_, uint64_t v_w4_1575_, uint64_t v_w5_1576_){
_start:
{
uint64_t v___x_1577_; uint64_t v___x_1578_; uint64_t v___x_1579_; uint64_t v___x_1580_; uint64_t v___x_1581_; uint64_t v___x_1582_; uint64_t v___x_1583_; uint64_t v___x_1584_; uint64_t v___x_1585_; uint64_t v___x_1586_; uint64_t v___x_1587_; 
v___x_1577_ = 9007336695791664ULL;
v___x_1578_ = l_TaoS6Mub_kroneckerPair64(v_u1_1567_, v_w1_1572_);
v___x_1579_ = lean_uint64_add(v___x_1577_, v___x_1578_);
v___x_1580_ = l_TaoS6Mub_kroneckerPair64(v_u2_1568_, v_w2_1573_);
v___x_1581_ = lean_uint64_add(v___x_1579_, v___x_1580_);
v___x_1582_ = l_TaoS6Mub_kroneckerPair64(v_u3_1569_, v_w3_1574_);
v___x_1583_ = lean_uint64_add(v___x_1581_, v___x_1582_);
v___x_1584_ = l_TaoS6Mub_kroneckerPair64(v_u4_1570_, v_w4_1575_);
v___x_1585_ = lean_uint64_add(v___x_1583_, v___x_1584_);
v___x_1586_ = l_TaoS6Mub_kroneckerPair64(v_u5_1571_, v_w5_1576_);
v___x_1587_ = lean_uint64_add(v___x_1585_, v___x_1586_);
return v___x_1587_;
}
}
TRISM_Q_l_TaoS6Mub_kroneckerNonOrth64 uint64_t l_TaoS6Mub_kroneckerNonOrth64(uint64_t v_u1_1611_, uint64_t v_u2_1612_, uint64_t v_u3_1613_, uint64_t v_u4_1614_, uint64_t v_u5_1615_, uint64_t v_w1_1616_, uint64_t v_w2_1617_, uint64_t v_w3_1618_, uint64_t v_w4_1619_, uint64_t v_w5_1620_){
_start:
{
uint64_t v_s_1621_; uint64_t v___x_1622_; uint8_t v___x_1623_; 
v_s_1621_ = l_TaoS6Mub_kroneckerInner64(v_u1_1611_, v_u2_1612_, v_u3_1613_, v_u4_1614_, v_u5_1615_, v_w1_1616_, v_w2_1617_, v_w3_1618_, v_w4_1619_, v_w5_1620_);
v___x_1622_ = 54044020174749888ULL;
v___x_1623_ = lean_uint64_dec_lt(v_s_1621_, v___x_1622_);
if (v___x_1623_ == 0)
{
uint8_t v___x_1624_; 
v___x_1624_ = lean_uint64_dec_lt(v___x_1622_, v_s_1621_);
if (v___x_1624_ == 0)
{
uint64_t v___x_1625_; 
v___x_1625_ = 0ULL;
return v___x_1625_;
}
else
{
uint64_t v___x_1626_; 
v___x_1626_ = 1ULL;
return v___x_1626_;
}
}
else
{
uint64_t v___x_1627_; 
v___x_1627_ = 1ULL;
return v___x_1627_;
}
}
}
#undef TRISM_Q_l_TaoS6Mub_scalarPhase64
#undef TRISM_Q_l_TaoS6Mub_scalarPhaseDiff64
#undef TRISM_Q_l_TaoS6Mub_scalarRad64
#undef TRISM_Q_l_TaoS6Mub_pack4__64
#undef TRISM_Q_l_TaoS6Mub_radLiftPack64
#undef TRISM_Q_l_TaoS6Mub_kroneckerPair64
#undef TRISM_Q_l_TaoS6Mub_kroneckerInner64
#undef TRISM_Q_l_TaoS6Mub_kroneckerNonOrth64
#undef TRISM_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif

static int verify_lean_m5_swar_parity(void) {
    for (int i = 0; i < 90; i++) {
        for (int j = 0; j < 90; j++) {
            const uint8_t *u = CODES90[i];
            const uint8_t *w = CODES90[j];
            uint64_t swar = l_TaoS6Mub_kroneckerInner64(
                (uint64_t)u[0], (uint64_t)u[1], (uint64_t)u[2], (uint64_t)u[3], (uint64_t)u[4],
                (uint64_t)w[0], (uint64_t)w[1], (uint64_t)w[2], (uint64_t)w[3], (uint64_t)w[4]);
            uint64_t non_orth = l_TaoS6Mub_kroneckerNonOrth64(
                (uint64_t)u[0], (uint64_t)u[1], (uint64_t)u[2], (uint64_t)u[3], (uint64_t)u[4],
                (uint64_t)w[0], (uint64_t)w[1], (uint64_t)w[2], (uint64_t)w[3], (uint64_t)w[4]);
            ZOV ip = zov_mul(zov_conj(sym9_val(0)), sym9_val(0));
            ZOV unpacked;
            if (non_orth != 1ULL) return 0;
            for (int k = 0; k < 5; k++) {
                ip = zov_add(ip, zov_mul(zov_conj(sym9_val(u[k])), sym9_val(w[k])));
            }
            unpacked = zov_make(
                (int32_t)(swar & 0xFFFFULL) - 192,
                (int32_t)((swar >> 16u) & 0xFFFFULL) - 192,
                (int32_t)((swar >> 32u) & 0xFFFFULL) - 192,
                (int32_t)((swar >> 48u) & 0xFFFFULL) - 192
            );
            if (!zov_eq(ip, unpacked)) return 0;
        }
    }
    return 1;
}

int main(void) {
    Bin5 *kept = NULL;
    size_t n_kept = 0;
    LabelBall labels[256];
    int n_labels = 0, surviving_edges = 0;

    printf("=== Pure-Integer ISO C99 Certifier: Tao S_6 MUB-6 Core ===\n");
    if (!verify_table_domains()) {
        fprintf(stderr, "FAIL: a table entry lies outside its index domain!\n");
        return 1;
    }
    printf("[PASS] Part 0 (Table Domains): TAO_E entries in {0,1,2}, CODES90 symbols in {0..8}.\n");
    if (!verify_exact_algebra()) {
        fprintf(stderr, "FAIL: exact Z[omega, v] algebra verification failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (Z[omega, v] Exact Algebra): S_6*S_6^* = 6*I_6, 90 distinct Brierley-Weigert roots, 0/8100 orthogonal pairs.\n");

    if (!run_torus_sweep(&kept, &n_kept)) return 1;
    if (!cluster_torus_bins(384, kept, n_kept, labels, &n_labels) ||
        !verify_root_bijection(384, kept, n_kept, labels, n_labels) ||
        !count_orthogonality_edges(384, labels, n_labels, &surviving_edges)) {
        free(kept);
        return 1;
    }
    free(kept);

    printf("[PASS] Part 2 (Q24 Pure-Integer 5-Torus Certificate at M=384): labels=%d (90/90 exact-root bijection), surviving_orthogonality_edges=%d, max_clique=%d (< 6).\n",
           n_labels, surviving_edges, (n_labels > 0 && surviving_edges == 0) ? 1 : -1);

    if (!verify_lean_m5_swar_parity()) {
        fprintf(stderr, "FAIL: 64-bit Lean M5 SWAR Kronecker parity check failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Lean 4.36.0 M5 64-bit SWAR Kernel Parity): 8,100/8,100 inner products match Z[omega, v] bit-for-bit.\n");
    return (n_labels == 90 && surviving_edges == 0) ? 0 : 1;
}
