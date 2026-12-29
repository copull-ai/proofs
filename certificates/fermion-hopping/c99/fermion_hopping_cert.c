/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 */
#include <stdint.h>

/* One scalar function from Lean 4.36.0, with fixed-width operations. */
#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Hopping_hopWord(uint64_t v_a_14_, uint64_t v_b_15_, uint64_t v_parity_16_, uint64_t v_low_17_, uint64_t v_high_18_, uint64_t v_seed_19_, uint64_t v_undo_20_){
_start:
{
uint64_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint64_t v_work_29_; uint64_t v_swap_30_; uint64_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; uint64_t v_left_34_; uint64_t v___x_35_; uint64_t v___x_36_; uint64_t v___x_37_; uint64_t v_right_38_; uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint64_t v___x_43_; uint64_t v_sign_44_; uint64_t v___x_45_; uint64_t v___x_46_; uint64_t v___x_47_; uint64_t v___x_48_; uint64_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v_last_53_; uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v___x_56_; uint64_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v___x_60_; uint64_t v___x_61_; uint64_t v___x_62_; 
v___x_21_ = lean_uint64_add(v_a_14_, v_b_15_);
v___x_22_ = 18446744073709551614ULL;
v___x_23_ = lean_uint64_mul(v_a_14_, v_b_15_);
v___x_24_ = lean_uint64_mul(v___x_22_, v___x_23_);
v___x_25_ = lean_uint64_add(v___x_21_, v___x_24_);
v___x_26_ = lean_uint64_add(v_seed_19_, v___x_25_);
v___x_27_ = lean_uint64_mul(v_seed_19_, v___x_25_);
v___x_28_ = lean_uint64_mul(v___x_22_, v___x_27_);
v_work_29_ = lean_uint64_add(v___x_26_, v___x_28_);
v_swap_30_ = lean_uint64_mul(v_low_17_, v_work_29_);
v___x_31_ = lean_uint64_add(v_a_14_, v_swap_30_);
v___x_32_ = lean_uint64_mul(v_a_14_, v_swap_30_);
v___x_33_ = lean_uint64_mul(v___x_22_, v___x_32_);
v_left_34_ = lean_uint64_add(v___x_31_, v___x_33_);
v___x_35_ = lean_uint64_add(v_b_15_, v_swap_30_);
v___x_36_ = lean_uint64_mul(v_b_15_, v_swap_30_);
v___x_37_ = lean_uint64_mul(v___x_22_, v___x_36_);
v_right_38_ = lean_uint64_add(v___x_35_, v___x_37_);
v___x_39_ = lean_uint64_mul(v_high_18_, v_work_29_);
v___x_40_ = lean_uint64_mul(v_parity_16_, v_swap_30_);
v___x_41_ = lean_uint64_add(v___x_39_, v___x_40_);
v___x_42_ = lean_uint64_mul(v___x_39_, v___x_40_);
v___x_43_ = lean_uint64_mul(v___x_22_, v___x_42_);
v_sign_44_ = lean_uint64_add(v___x_41_, v___x_43_);
v___x_45_ = lean_uint64_add(v_left_34_, v_right_38_);
v___x_46_ = lean_uint64_mul(v_left_34_, v_right_38_);
v___x_47_ = lean_uint64_mul(v___x_22_, v___x_46_);
v___x_48_ = lean_uint64_add(v___x_45_, v___x_47_);
v___x_49_ = lean_uint64_mul(v_undo_20_, v___x_48_);
v___x_50_ = lean_uint64_add(v_work_29_, v___x_49_);
v___x_51_ = lean_uint64_mul(v_work_29_, v___x_49_);
v___x_52_ = lean_uint64_mul(v___x_22_, v___x_51_);
v_last_53_ = lean_uint64_add(v___x_50_, v___x_52_);
v___x_54_ = 17ULL;
v___x_55_ = lean_uint64_mul(v___x_54_, v_last_53_);
v___x_56_ = lean_uint64_add(v_sign_44_, v___x_55_);
v___x_57_ = lean_uint64_mul(v___x_54_, v___x_56_);
v___x_58_ = lean_uint64_add(v_swap_30_, v___x_57_);
v___x_59_ = lean_uint64_mul(v___x_54_, v___x_58_);
v___x_60_ = lean_uint64_add(v_right_38_, v___x_59_);
v___x_61_ = lean_uint64_mul(v___x_54_, v___x_60_);
v___x_62_ = lean_uint64_add(v_left_34_, v___x_61_);
return v___x_62_;
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

/* Gaussian integers. The Hadamard matrix has its denominator cleared. */
typedef struct { int re, im; } Scalar;
typedef struct { Scalar a[2][2]; } Gate;
typedef struct { Scalar a[4][4]; } Matrix;

static Scalar add(Scalar x, Scalar y) {
    return (Scalar){x.re + y.re, x.im + y.im};
}

static Scalar mul(Scalar x, Scalar y) {
    return (Scalar){x.re*y.re - x.im*y.im, x.re*y.im + x.im*y.re};
}

static Matrix tensor(Gate x, Gate y) {
    Matrix m;
    unsigned i, j;
    for (i = 0u; i < 4u; ++i)
        for (j = 0u; j < 4u; ++j)
            m.a[i][j] = mul(x.a[i >> 1][j >> 1], y.a[i & 1u][j & 1u]);
    return m;
}

static Matrix sum(Matrix x, Matrix y) {
    Matrix m;
    unsigned i, j;
    for (i = 0u; i < 4u; ++i)
        for (j = 0u; j < 4u; ++j)
            m.a[i][j] = add(x.a[i][j], y.a[i][j]);
    return m;
}

static Matrix product(Matrix x, Matrix y) {
    Matrix m = {0};
    unsigned i, j, k;
    for (i = 0u; i < 4u; ++i)
        for (j = 0u; j < 4u; ++j)
            for (k = 0u; k < 4u; ++k)
                m.a[i][j] = add(m.a[i][j], mul(x.a[i][k], y.a[k][j]));
    return m;
}

static Matrix adjoint(Matrix m) {
    Matrix a;
    unsigned i, j;
    for (i = 0u; i < 4u; ++i) {
        for (j = 0u; j < 4u; ++j) {
            a.a[i][j].re = m.a[j][i].re;
            a.a[i][j].im = -m.a[j][i].im;
        }
    }
    return a;
}

static int equal(Matrix x, Matrix y) {
    unsigned i, j;
    for (i = 0u; i < 4u; ++i)
        for (j = 0u; j < 4u; ++j)
            if (x.a[i][j].re != y.a[i][j].re || x.a[i][j].im != y.a[i][j].im) return 0;
    return 1;
}

static int z(unsigned bit) {
    return bit == 0u ? 1 : -1;
}

static int columns(Matrix w) {
    unsigned i, j;
    for (i = 0u; i < 4u; ++i) {
        for (j = 0u; j < 4u; ++j) {
            const unsigned p = i >> 1, q = i & 1u, a = j >> 1, b = j & 1u;
            const int v = (p ^ q ^ a ^ b) ? z(p & a) : 0;
            if (w.a[i][j].re != v || w.a[i][j].im != 0) return 0;
        }
    }
    return 1;
}

/* One pulse has two angle bits and a parity bit, in that order. */
typedef struct { unsigned site, exponent, work; } Step;

static unsigned turn(unsigned code) {
    unsigned n = code & 3u;
    return code < 4u ? n : (4u - n) & 3u;
}

static Scalar root(unsigned power) {
    const Scalar table[4] = {{1,0},{0,1},{-1,0},{0,-1}};
    return table[power & 3u];
}

static int pulse(unsigned site, unsigned code, unsigned w, unsigned undo, Step *out) {
    const unsigned a = site >> 1, b = site & 1u;
    const unsigned active = (a != b) ^ w;
    const unsigned exponent = active * turn(code);
    const unsigned exchange = exponent & 1u;
    const unsigned left = exchange ^ a, right = exchange ^ b;
    const unsigned last = undo ? w : active;
    const uint64_t expect = left + UINT64_C(17)*right + UINT64_C(289)*exchange
                          + UINT64_C(4913)*(exponent >> 1) + UINT64_C(83521)*last;
    const uint64_t v = l_Hopping_hopWord(a, b, code >> 2, code & 1u,
                                         (code >> 1) & 1u, w, undo);
    if (v != expect) return 10;
    out->site = 2u*(unsigned)(v % 17u) + (unsigned)(v / 17u % 17u);
    out->exponent = (unsigned)(v / 289u % 17u) + 2u*(unsigned)(v / 4913u % 17u);
    out->work = (unsigned)(v / 83521u);
    if ((out->work == w) != (undo || a == b)) return 11;
    if (out->site >= 4u || out->exponent >= 4u || out->work >= 2u) return 12;
    return 0;
}

/* Compare every column with the conjugated spectral action. */
static int sequence(Matrix w, unsigned key, unsigned length) {
    Matrix by_word = {0}, diagonal = {0};
    unsigned i, j;
    unsigned t = 0u;
    for (i = 0u; i < length; ++i) t += turn((key >> (3u*i)) & 7u);
    diagonal.a[0][0] = root(t);
    diagonal.a[1][1] = root(0u);
    diagonal.a[2][2] = root(0u);
    diagonal.a[3][3] = root(4u - (t & 3u));
    for (j = 0u; j < 4u; ++j) {
        Step v = {j, 0u, 0u};
        Scalar phase = {1, 0};
        unsigned pass;
        for (pass = 0u; pass < 2u; ++pass) {
            for (i = 0u; i < length; ++i) {
                unsigned code = ((key >> (3u*i)) & 7u) ^ (4u*pass);
                int rc = pulse(v.site, code, v.work, 1u, &v);
                if (rc != 0) return rc;
                if (v.work != 0u || v.site/2u + v.site%2u != j/2u + j%2u) return 13;
                phase = mul(phase, root(v.exponent));
            }
            if (pass == 0u) by_word.a[v.site][j] = phase;
        }
        if (v.site != j || phase.re != 1 || phase.im != 0) return 14;
    }
    if (!equal(product(adjoint(w), product(diagonal, w)), sum(by_word, by_word))) return 15;
    return 0;
}

static int trajectories(Matrix w) {
    unsigned i, n, length;
    for (i = 0u; i < 128u; ++i) {
        Step result;
        int rc = pulse(i & 3u, (i >> 2) & 7u, (i >> 5) & 1u, i >> 6, &result);
        if (rc != 0) return rc;
    }
    for (n = 1u, length = 0u; length <= 4u; ++length, n *= 8u) {
        for (i = 0u; i < n; ++i) {
            int rc = sequence(w, i, length);
            if (rc != 0) return rc;
        }
    }
    return 0;
}

/* Index 2a+b denotes |ab>. The high bit controls the low bit. */
static int basis(void) {
    const Gate id = {{{{1,0},{0,0}},{{0,0},{1,0}}}};
    const Gate x = {{{{0,0},{1,0}},{{1,0},{0,0}}}};
    const Gate y = {{{{0,0},{0,-1}},{{0,1},{0,0}}}};
    const Gate zz = {{{{1,0},{0,0}},{{0,0},{-1,0}}}};
    const Gate h = {{{{1,0},{1,0}},{{1,0},{-1,0}}}};
    const Matrix unit = tensor(id, id);
    const Matrix hop = sum(tensor(x, x), tensor(y, y));
    const Matrix diag = sum(tensor(zz, id), tensor(id, zz));
    Matrix cnot = {0}, w, wt;
    unsigned j;
    for (j = 0u; j < 4u; ++j) cnot.a[j ^ (j >> 1)][j].re = 1;
    w = product(tensor(id, x), product(cnot, product(tensor(h, id), cnot)));
    wt = adjoint(w);
    if (!columns(w)) return 1;
    if (!equal(product(wt, w), sum(unit, unit))) return 2;
    if (!equal(product(w, wt), sum(unit, unit))) return 3;
    if (!equal(product(wt, product(diag, w)), sum(hop, hop))) return 4;
    return trajectories(w);
}

typedef struct { unsigned low, high; } Pair;

static Pair full(unsigned a, unsigned b, unsigned c) {
    return (Pair){a ^ b ^ c, a ^ ((a ^ b) & (a ^ c))};
}

static int onsite(unsigned a, unsigned b) {
    return z(a)*z(b) - z(a) - z(b) + 1;
}

static int phases(unsigned row) {
    const unsigned a = row & 1u, b = (row >> 1) & 1u, c = (row >> 2) & 1u;
    const unsigned d = (row >> 3) & 1u, e = (row >> 4) & 1u, f = row >> 5;
    const Pair x = full(a, b, c), y = full(d, e, f);
    const unsigned low = x.low ^ y.low;
    const Pair upper = full(x.high, y.high, x.low & y.low);
    const Pair charge = full(a & b, c & d, e & f);
    const int sites = onsite(a,b) + onsite(c,d) + onsite(e,f);
    const int bonds = z(a) + z(b) + z(c) + z(d) + z(e) + z(f);
    if (z(a) + z(b) + z(c) != z(x.low) + 2*z(x.high)) return 5;
    if (low + 2u*upper.low + 4u*upper.high != a + b + c + d + e + f) return 6;
    if (bonds != z(low) + 2*z(upper.low) + 4*z(upper.high) - 1) return 7;
    if (onsite(a,b) != 4*(int)(a & b)) return 8;
    if (sites != 6 - 2*z(charge.low) - 4*z(charge.high)) return 9;
    return 0;
}

int main(void) {
    unsigned row;
    int rc = basis();
    if (rc != 0) return rc;
    for (row = 0u; row < 64u; ++row) {
        rc = phases(row);
        if (rc != 0) return rc;
    }
    return 0;
}
