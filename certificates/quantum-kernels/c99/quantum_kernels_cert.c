/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* The scalar translation of Eighth.entryWord uses only these primitives. */
#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Eighth_entryWord(uint64_t v_op_1_, uint64_t v_control_2_, uint64_t v_row_3_, uint64_t v_col_4_){
_start:
{
uint64_t v___x_5_; uint64_t v___y_7_; uint64_t v___y_8_; uint64_t v___y_9_; uint64_t v___y_85_; uint64_t v___y_86_; uint64_t v___y_90_; uint8_t v___x_93_; 
v___x_5_ = 1ULL;
v___x_93_ = lean_uint64_dec_lt(v_control_2_, v___x_5_);
if (v___x_93_ == 0)
{
v___y_90_ = v___x_5_;
goto v___jp_89_;
}
else
{
uint64_t v___x_94_; 
v___x_94_ = 0ULL;
v___y_90_ = v___x_94_;
goto v___jp_89_;
}
v___jp_6_:
{
uint64_t v___x_10_; uint64_t v___x_11_; uint64_t v___x_12_; uint64_t v___x_13_; uint64_t v_flip_14_; uint64_t v___x_15_; uint64_t v___x_16_; uint64_t v_same_17_; uint64_t v_bias_18_; uint8_t v___x_19_; 
v___x_10_ = lean_uint64_add(v___y_7_, v___y_9_);
v___x_11_ = 18446744073709551614ULL;
v___x_12_ = lean_uint64_mul(v___y_7_, v___y_9_);
v___x_13_ = lean_uint64_mul(v___x_11_, v___x_12_);
v_flip_14_ = lean_uint64_add(v___x_10_, v___x_13_);
v___x_15_ = 18446744073709551615ULL;
v___x_16_ = lean_uint64_mul(v___x_15_, v_flip_14_);
v_same_17_ = lean_uint64_add(v___x_5_, v___x_16_);
v_bias_18_ = 281479271743489ULL;
v___x_19_ = lean_uint64_dec_lt(v_op_1_, v___x_5_);
if (v___x_19_ == 0)
{
uint64_t v___x_20_; uint8_t v___x_21_; 
v___x_20_ = 2ULL;
v___x_21_ = lean_uint64_dec_lt(v_op_1_, v___x_20_);
if (v___x_21_ == 0)
{
uint64_t v___x_22_; uint8_t v___x_23_; 
v___x_22_ = 3ULL;
v___x_23_ = lean_uint64_dec_lt(v_op_1_, v___x_22_);
if (v___x_23_ == 0)
{
uint64_t v___x_24_; uint8_t v___x_25_; 
v___x_24_ = 4ULL;
v___x_25_ = lean_uint64_dec_lt(v_op_1_, v___x_24_);
if (v___x_25_ == 0)
{
uint64_t v___x_26_; uint8_t v___x_27_; 
v___x_26_ = 5ULL;
v___x_27_ = lean_uint64_dec_lt(v_op_1_, v___x_26_);
if (v___x_27_ == 0)
{
uint64_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 6ULL;
v___x_29_ = lean_uint64_dec_lt(v_op_1_, v___x_28_);
if (v___x_29_ == 0)
{
uint64_t v___x_30_; uint8_t v___x_31_; 
v___x_30_ = 7ULL;
v___x_31_ = lean_uint64_dec_lt(v_op_1_, v___x_30_);
if (v___x_31_ == 0)
{
uint64_t v___x_32_; uint8_t v___x_33_; 
v___x_32_ = 8ULL;
v___x_33_ = lean_uint64_dec_lt(v_op_1_, v___x_32_);
if (v___x_33_ == 0)
{
uint64_t v___x_34_; uint8_t v___x_35_; 
v___x_34_ = 9ULL;
v___x_35_ = lean_uint64_dec_lt(v_op_1_, v___x_34_);
if (v___x_35_ == 0)
{
uint64_t v___x_36_; uint8_t v___x_37_; 
v___x_36_ = 10ULL;
v___x_37_ = lean_uint64_dec_lt(v_op_1_, v___x_36_);
if (v___x_37_ == 0)
{
uint64_t v___x_38_; 
v___x_38_ = 844424930131968ULL;
return v___x_38_;
}
else
{
uint64_t v___x_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint64_t v___x_43_; 
v___x_39_ = lean_uint64_mul(v___y_8_, v___y_9_);
v___x_40_ = lean_uint64_mul(v___x_11_, v___x_39_);
v___x_41_ = lean_uint64_add(v___x_5_, v___x_40_);
v___x_42_ = lean_uint64_mul(v_same_17_, v___x_41_);
v___x_43_ = lean_uint64_add(v_bias_18_, v___x_42_);
return v___x_43_;
}
}
else
{
uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v___x_46_; uint64_t v___x_47_; uint64_t v___x_48_; 
v___x_44_ = lean_uint64_add(v_bias_18_, v_same_17_);
v___x_45_ = lean_uint64_mul(v___x_15_, v_same_17_);
v___x_46_ = lean_uint64_add(v_flip_14_, v___x_45_);
v___x_47_ = lean_uint64_mul(v___y_8_, v___x_46_);
v___x_48_ = lean_uint64_add(v___x_44_, v___x_47_);
return v___x_48_;
}
}
else
{
uint64_t v___x_49_; uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; 
v___x_49_ = 18446462598732840959ULL;
v___x_50_ = lean_uint64_mul(v___x_49_, v___y_9_);
v___x_51_ = lean_uint64_add(v___x_5_, v___x_50_);
v___x_52_ = lean_uint64_mul(v_same_17_, v___x_51_);
v___x_53_ = lean_uint64_add(v_bias_18_, v___x_52_);
return v___x_53_;
}
}
else
{
uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v___x_56_; uint64_t v___x_57_; uint64_t v___x_58_; 
v___x_54_ = 65535ULL;
v___x_55_ = lean_uint64_mul(v___x_54_, v___y_9_);
v___x_56_ = lean_uint64_add(v___x_5_, v___x_55_);
v___x_57_ = lean_uint64_mul(v_same_17_, v___x_56_);
v___x_58_ = lean_uint64_add(v_bias_18_, v___x_57_);
return v___x_58_;
}
}
else
{
uint64_t v___x_59_; uint64_t v_sign_60_; uint64_t v___x_61_; uint64_t v___x_62_; 
v___x_59_ = lean_uint64_mul(v___x_11_, v___y_9_);
v_sign_60_ = lean_uint64_add(v___x_5_, v___x_59_);
v___x_61_ = lean_uint64_mul(v_same_17_, v_sign_60_);
v___x_62_ = lean_uint64_add(v_bias_18_, v___x_61_);
return v___x_62_;
}
}
else
{
uint64_t v___x_63_; uint64_t v___x_64_; uint64_t v___x_65_; uint64_t v___x_66_; uint64_t v___x_67_; uint64_t v___x_68_; 
v___x_63_ = 18446744069414584320ULL;
v___x_64_ = lean_uint64_add(v___x_15_, v___y_9_);
v___x_65_ = lean_uint64_add(v___x_64_, v___y_9_);
v___x_66_ = lean_uint64_mul(v_flip_14_, v___x_65_);
v___x_67_ = lean_uint64_mul(v___x_63_, v___x_66_);
v___x_68_ = lean_uint64_add(v_bias_18_, v___x_67_);
return v___x_68_;
}
}
else
{
uint64_t v___x_69_; 
v___x_69_ = lean_uint64_add(v_bias_18_, v_flip_14_);
return v___x_69_;
}
}
else
{
uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; uint64_t v___x_73_; uint64_t v___x_74_; 
v___x_70_ = 18446744069414584319ULL;
v___x_71_ = lean_uint64_mul(v___x_70_, v___y_9_);
v___x_72_ = lean_uint64_add(v___x_5_, v___x_71_);
v___x_73_ = lean_uint64_mul(v_same_17_, v___x_72_);
v___x_74_ = lean_uint64_add(v_bias_18_, v___x_73_);
return v___x_74_;
}
}
else
{
uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v___x_78_; uint64_t v___x_79_; 
v___x_75_ = 4294967295ULL;
v___x_76_ = lean_uint64_mul(v___x_75_, v___y_9_);
v___x_77_ = lean_uint64_add(v___x_5_, v___x_76_);
v___x_78_ = lean_uint64_mul(v_same_17_, v___x_77_);
v___x_79_ = lean_uint64_add(v_bias_18_, v___x_78_);
return v___x_79_;
}
}
else
{
uint64_t v___x_80_; uint64_t v___x_81_; uint64_t v___x_82_; uint64_t v___x_83_; 
v___x_80_ = 18446462598732906496ULL;
v___x_81_ = lean_uint64_add(v___x_5_, v___x_13_);
v___x_82_ = lean_uint64_mul(v___x_80_, v___x_81_);
v___x_83_ = lean_uint64_add(v_bias_18_, v___x_82_);
return v___x_83_;
}
}
v___jp_84_:
{
uint8_t v___x_87_; 
v___x_87_ = lean_uint64_dec_lt(v_col_4_, v___x_5_);
if (v___x_87_ == 0)
{
v___y_7_ = v___y_86_;
v___y_8_ = v___y_85_;
v___y_9_ = v___x_5_;
goto v___jp_6_;
}
else
{
uint64_t v___x_88_; 
v___x_88_ = 0ULL;
v___y_7_ = v___y_86_;
v___y_8_ = v___y_85_;
v___y_9_ = v___x_88_;
goto v___jp_6_;
}
}
v___jp_89_:
{
uint8_t v___x_91_; 
v___x_91_ = lean_uint64_dec_lt(v_row_3_, v___x_5_);
if (v___x_91_ == 0)
{
v___y_85_ = v___y_90_;
v___y_86_ = v___x_5_;
goto v___jp_84_;
}
else
{
uint64_t v___x_92_; 
v___x_92_ = 0ULL;
v___y_85_ = v___y_90_;
v___y_86_ = v___x_92_;
goto v___jp_84_;
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

/* An instruction contains a target and, for the last two opcodes, a control.
 * Little-endian wire numbers are used in every exported program.
 */
enum Op { H, S, SD, X, Y, Z, T, TD, CX, CZ, REJECT };
typedef struct { enum Op op; unsigned t, c; } Gate;
enum { MAX_WIRES = 3, DIM = 8, MAX_H = 12 };
typedef struct {
    const char *name;
    unsigned wires;
    const Gate *code;
    size_t count;
} Program;

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
#define G(op,t) {op,t,0}
#define C(op,c,t) {op,t,c}
#define FIRST G(H,0), G(H,1)
#define CCX_BODY G(H,2), C(CX,1,2), G(TD,2), C(CX,0,2), G(T,2), C(CX,1,2), \
    G(TD,2), C(CX,0,2), G(T,1), G(T,2), G(H,2), C(CX,0,1), G(T,0), G(TD,1), C(CX,0,1)
#define SWAP_BODY C(CX,0,1), C(CX,1,0), C(CX,0,1)

static const Gate singles[] = {
    G(H,0), G(S,0), G(SD,0), G(X,0), G(Y,0), G(Z,0), G(T,0), G(TD,0),
    C(CX,0,1), C(CX,1,0), C(CZ,0,1), C(CZ,1,0)
};
static const Gate bell[] = {G(H,0), C(CX,0,1)};
static const Gate iswap[] = {G(S,0), G(S,1), C(CZ,1,0), SWAP_BODY};
static const Gate singlet[] = {G(X,1), G(X,0), G(H,1), C(CX,1,0)};
static const Gate interferometer[] = {
    G(H,1), G(T,1), G(Y,0), C(CX,1,0), G(SD,1), G(H,0),
    G(TD,0), C(CZ,0,1), G(S,1), G(X,0), G(Z,1), G(H,1)
};
static const Gate echo[] = {
    G(H,0), G(T,0), C(CX,0,1), G(SD,1), G(Y,0),
    G(Y,0), G(S,1), C(CX,0,1), G(TD,0), G(H,0)
};
static const Gate phase8[] = {
    G(T,0), G(T,0), G(S,0), G(T,0), G(S,0), G(T,0)
};
static const Gate ghz[] = {G(H,0), C(CX,0,2), C(CX,2,1)};
static const Gate ccx[] = {CCX_BODY};
static const Gate and_basis[] = {CCX_BODY, G(H,2)};
static const Gate before[] = {FIRST, CCX_BODY, G(H,2)};
static const Gate feedback[] = {C(CZ,0,1), G(X,2)};
static const Gate after[] = {FIRST};
static const Gate braid[] = {
    G(H,2), G(SD,1), G(TD,2), C(CX,2,0), G(H,1), C(CZ,0,1),
    G(T,0), G(X,2), G(Y,1), C(CX,1,2), G(H,0)
};

#define ONE(name,n,i) {name,n,singles+(i),1}
#define CIRCUIT(a,n) {#a,n,a,COUNT(a)}
static const Program programs[] = {
    ONE("gate_h",1,0), ONE("gate_s",1,1), ONE("gate_sdg",1,2),
    ONE("gate_x",1,3), ONE("gate_y",1,4), ONE("gate_z",1,5),
    ONE("gate_t",1,6), ONE("gate_tdg",1,7),
    ONE("cx01",2,8), ONE("cx10",2,9), ONE("cz01",2,10), ONE("cz10",2,11),
    {"empty_pair",2,NULL,0},
    CIRCUIT(bell,2), CIRCUIT(iswap,2), CIRCUIT(singlet,2),
    CIRCUIT(interferometer,2), CIRCUIT(echo,2), CIRCUIT(phase8,1),
    CIRCUIT(ghz,3), CIRCUIT(ccx,3), CIRCUIT(and_basis,3), CIRCUIT(braid,3)
};

/* The three ordered blocks of a dynamic experiment share this instruction set.
 * Between the first two blocks we measure wire 2. Only branch 1 takes feedback.
 */
static const Program stages[] = {CIRCUIT(before,3), CIRCUIT(feedback,3), CIRCUIT(after,3)};
#undef ONE
#undef CIRCUIT
#undef SWAP_BODY
#undef CCX_BODY
#undef FIRST
#undef C
#undef G

static int valid(const Program *p) {
    unsigned h = 0;
    size_t i;
    if (p->wires == 0 || p->wires > MAX_WIRES || (p->count && !p->code)) return 0;
    for (i = 0; i < p->count; ++i) {
        const Gate g = p->code[i];
        if ((unsigned)g.op >= REJECT || g.t >= p->wires) return 0;
        if (g.op >= CX && (g.c >= p->wires || g.t == g.c)) return 0;
        if (g.op < CX && g.c != 0) return 0;
        if (g.op == H && ++h > MAX_H) return 0;
    }
    return 1;
}

/* In Z[w]/(w^4+1) the basis is 1,w,w^2,w^3. A matrix has ONE denominator,
 * 2^h. Monomial gates permute signed coefficients. Each H multiplies their
 * absolute bound by at most 4. Thus a validated program has |a_i| <= 2^24.
 * Even a full Gram sum is bounded by 8 * 4 * (2^24)^2 = 2^53.
 */
typedef struct { int64_t v[4]; } Four;
typedef struct { Four a[DIM][DIM]; unsigned d, h; } Matrix;
static const Four zero = {{0,0,0,0}}, one = {{1,0,0,0}}, root = {{0,1,0,-1}};

static Four sum(Four a, Four b) {
    unsigned i;
    for (i = 0; i < 4; ++i) a.v[i] += b.v[i];
    return a;
}
static Four scale(Four a, int64_t n) {
    unsigned i;
    for (i = 0; i < 4; ++i) a.v[i] *= n;
    return a;
}
static Four conjugate(Four a) {
    return (Four){{a.v[0], -a.v[3], -a.v[2], -a.v[1]}};
}
static Four product(Four a, Four b) {
    Four out = zero;
    unsigned i, j;
    for (i = 0; i < 4; ++i) for (j = 0; j < 4; ++j) {
        const int64_t v = a.v[i] * b.v[j];
        if (i+j < 4) out.v[i+j] += v;
        else out.v[i+j-4] -= v;
    }
    return out;
}
static int equal(Four a, Four b) {
    return a.v[0] == b.v[0] && a.v[1] == b.v[1] &&
           a.v[2] == b.v[2] && a.v[3] == b.v[3];
}
static Four omega(unsigned p) {
    Four x = zero;
    p &= 7u;
    x.v[p & 3u] = p < 4 ? 1 : -1;
    return x;
}

/* This specification never reads the packed word. */
static Four reference(enum Op op, unsigned c, unsigned r, unsigned j) {
    if (op == H) return scale(root, (r && j) ? -1 : 1);
    if (op == X || op == CX) return r == (j ^ (op == X ? 1u : c)) ? one : zero;
    if (op == Y) return r == j ? zero : omega(j ? 6u : 2u);
    if (r != j) return zero;
    if (!j) return one;
    switch (op) {
        case S: return omega(2);
        case SD: return omega(6);
        case Z: return omega(4);
        case T: return omega(1);
        case TD: return omega(7);
        case CZ: return c ? omega(4) : one;
        default: return zero;
    }
}

static Four unpack(uint64_t word) {
    Four v;
    unsigned i;
    for (i = 0; i < 4; ++i) {
        v.v[i] = (int64_t)(word & UINT64_C(65535)) - 1;
        word >>= 16;
    }
    return v;
}

static int scalar_tests(void) {
    static const uint64_t bits[] = {0, 1, 2, 65536, UINT64_MAX};
    static const uint64_t invalid[] = {10, 11, 65536, UINT64_MAX};
    unsigned op;
    size_t i, j, k;
    for (i = 0; i < COUNT(bits); ++i) for (j = 0; j < COUNT(bits); ++j)
        for (k = 0; k < COUNT(bits); ++k) {
            const uint64_t c = bits[i], r = bits[j], l = bits[k];
            for (op = 0; op < REJECT; ++op) {
                const Four a = unpack(l_Eighth_entryWord(op,c,r,l));
                if (!equal(a,reference((enum Op)op,c!=0,r!=0,l!=0))) return 0;
            }
            for (op = 0; op < COUNT(invalid); ++op)
                if (l_Eighth_entryWord(invalid[op],c,r,l) != UINT64_C(0x0003000000000000)) return 0;
        }
    for (i = 0; i < 8; ++i) for (j = 0; j < 8; ++j) {
        const unsigned a = (unsigned)i, b = (unsigned)j;
        if (!equal(product(omega(a),omega(b)),omega(a+b)) ||
            !equal(conjugate(omega(a)),omega(8-a))) return 0;
    }
    return equal(product(root,root),scale(one,2));
}

static void identity(Matrix *u, unsigned wires) {
    unsigned r;
    *u = (Matrix){0};
    u->d = 1u << wires;
    for (r = 0; r < u->d; ++r) u->a[r][r] = one;
}

static void advance(Matrix *u, Gate g) {
    unsigned lo, j;
    const unsigned step = 1u << g.t;
    for (lo = 0; lo < u->d; ++lo) if (!(lo & step)) {
        const unsigned hi = lo + step;
        const unsigned c = g.op >= CX ? (lo >> g.c) & 1u : 0;
        const Four a = unpack(l_Eighth_entryWord(g.op,c,0,0));
        const Four b = unpack(l_Eighth_entryWord(g.op,c,0,1));
        const Four e = unpack(l_Eighth_entryWord(g.op,c,1,0));
        const Four f = unpack(l_Eighth_entryWord(g.op,c,1,1));
        for (j = 0; j < u->d; ++j) {
            const Four x = u->a[lo][j], y = u->a[hi][j];
            u->a[lo][j] = sum(product(a,x),product(b,y));
            u->a[hi][j] = sum(product(e,x),product(f,y));
        }
    }
    if (g.op == H) ++u->h;
}

static int unitary(const Matrix *u) {
    unsigned r, j, k;
    const Four den2 = scale(one,INT64_C(1) << (2u*u->h));
    for (r = 0; r < u->d; ++r) for (j = 0; j < u->d; ++j) {
        Four columns = zero, rows = zero;
        const Four need = r == j ? den2 : zero;
        for (k = 0; k < u->d; ++k) {
            columns = sum(columns,product(conjugate(u->a[k][r]),u->a[k][j]));
            rows = sum(rows,product(u->a[r][k],conjugate(u->a[j][k])));
        }
        if (!equal(columns,need) || !equal(rows,need)) return 0;
    }
    return 1;
}

static int evaluate(const Program *p, Matrix *u) {
    size_t i;
    if (!valid(p)) return 0;
    identity(u,p->wires);
    for (i = 0; i < p->count; ++i) {
        advance(u,p->code[i]);
        if (!unitary(u)) return 0;
    }
    return unitary(u);
}

/* Hermitian Pauli row (-1)^s i^popcount(x&z) X^x Z^z, including identity. */
typedef struct { unsigned x, z, s; } Pauli;
typedef struct { unsigned columns, entries, clifford, rows, prefixes; } Totals;

static unsigned ones(unsigned v) {
    unsigned n = 0;
    while (v) { n += v & 1u; v >>= 1; }
    return n;
}
static Four phase(Pauli a, unsigned input) {
    return omega(2u*ones(a.x & a.z) + 4u*(a.s + ones(a.z & input)));
}
static void swap_axis(Pauli *a, unsigned mask) {
    const unsigned both = (a->x & a->z & mask) != 0;
    const unsigned diff = (a->x ^ a->z) & mask;
    a->s ^= both;
    a->x ^= diff;
    a->z ^= diff;
}
static void transport(Pauli *a, Gate g) {
    const unsigned t = 1u << g.t, c = 1u << g.c;
    const unsigned x = (a->x & t) != 0, z = (a->z & t) != 0;
    switch (g.op) {
        case X: a->s ^= z; break;
        case Y: a->s ^= x ^ z; break;
        case Z: a->s ^= x; break;
        case H: swap_axis(a,t); break;
        case S: case SD:
            a->s ^= x & (z ^ (unsigned)(g.op == SD));
            if (x) a->z ^= t;
            break;
        case CX: case CZ: {
            unsigned xc, zt, xt, zc;
            if (g.op == CZ) swap_axis(a,t);
            xc = (a->x & c) != 0; zt = (a->z & t) != 0;
            xt = (a->x & t) != 0; zc = (a->z & c) != 0;
            a->s ^= xc & zt & (1u ^ xt ^ zc);
            if (xc) a->x ^= t;
            if (zt) a->z ^= c;
            if (g.op == CZ) swap_axis(a,t);
            break;
        }
        default: break; /* non-Clifford programs are excluded by tableau() */
    }
}

/* Compare U P with P' U for every input and output basis index. */
static int intertwines(const Matrix *u, Pauli a, Pauli b) {
    unsigned r, j;
    for (r = 0; r < u->d; ++r) for (j = 0; j < u->d; ++j) {
        const Four left = product(u->a[r][j ^ a.x],phase(a,j));
        const Four right = product(phase(b,r ^ b.x),u->a[r ^ b.x][j]);
        if (!equal(left,right)) return 0;
    }
    return 1;
}

static int tableau(const Program *p, const Matrix *u, Totals *totals) {
    size_t i;
    unsigned s, x, z;
    for (i = 0; i < p->count; ++i)
        if (p->code[i].op == T || p->code[i].op == TD) return 1;
    for (s = 0; s < 2; ++s) for (x = 0; x < u->d; ++x) for (z = 0; z < u->d; ++z) {
        const Pauli a = {x,z,s};
        Pauli b = a;
        for (i = 0; i < p->count; ++i) transport(&b,p->code[i]);
        if (!intertwines(u,a,b)) return 0;
        ++totals->rows;
    }
    ++totals->clifford;
    return 1;
}

/* Known permutations detect reversed controls and global-phase errors.
 * A T image of X must not be accepted as a signed Pauli.
 */
static int landmarks(const Program *p, const Matrix *u) {
    unsigned r, j;
    const int64_t den = INT64_C(1) << u->h;
    if (p->code == singles+T) {
        unsigned i;
        for (i = 0; i < 8; ++i) {
            const Pauli a = {1,0,0}, b = {i & 1u,(i >> 1) & 1u,i >> 2};
            if (intertwines(u,a,b)) return 0;
        }
    }
    if (p->code == singles+H && intertwines(u,(Pauli){1,1,0},(Pauli){1,1,0})) return 0;
    for (j = 0; j < u->d; ++j) {
        unsigned dest = j;
        Four coeff = one;
        if (p->code == ccx) dest ^= (j & 3u) == 3u ? 4u : 0u;
        else if (p->code == iswap) {
            if (j == 1 || j == 2) { dest = 3u-j; coeff = omega(2); }
        } else if (p->code == singles+CX) dest ^= (j & 1u) << 1;
        else if (p->code == singles+CX+1) dest ^= j >> 1;
        else if (p->code != echo && p->code != phase8 && p->count) continue;
        for (r = 0; r < u->d; ++r)
            if (!equal(u->a[r][j],r == dest ? scale(coeff,den) : zero)) return 0;
    }
    return 1;
}

/* A measurement is a projection. Keep the two unnormalised Kraus columns
 * separate. The surviving data should be unchanged and the work bit zero.
 * Mask 1 enables the phase fix and mask 2 enables auxiliary reset.
 */
static int branch(Matrix *u, unsigned m, unsigned mask) {
    unsigned i, j;
    size_t k;
    const Program *pre = stages, *fix = stages+1, *post = stages+2;
    if (!evaluate(pre,u) || !valid(fix) || !valid(post) ||
        pre->wires != 3 || fix->wires != 3 || post->wires != 3 || fix->count != 2) return 0;
    for (i = 0; i < u->d; ++i) for (j = 0; j < u->d; ++j)
        if (i/4u != m || j >= 4) u->a[i][j] = zero;
    if (m) for (k = 0; k < fix->count; ++k)
        if ((mask >> k) & 1u) {
            if (fix->code[k].op == H && u->h >= MAX_H) return 0;
            advance(u,fix->code[k]);
        }
    for (k = 0; k < post->count; ++k) {
        if (post->code[k].op == H && u->h >= MAX_H) return 0;
        advance(u,post->code[k]);
    }
    return 1;
}

static int clean(const Matrix *u) {
    unsigned r, j;
    Four diagonal;
    if (!u->h) return 0;
    diagonal = scale(root,INT64_C(1) << (u->h-1u));
    for (r = 0; r < u->d; ++r) for (j = 0; j < 4; ++j)
        if (!equal(u->a[r][j], r == j ? diagonal : zero)) return 0;
    return 1;
}
static int measurement_tests(void) {
    unsigned i, j, r, mask;
    Matrix a, b;
    if (!branch(&a,0,3) || !branch(&b,1,3) || !clean(&a) || !clean(&b) || a.h != b.h) return 0;
    for (i = 0; i < 4; ++i) for (j = 0; j < 4; ++j) {
        Four dot = zero;
        for (r = 0; r < a.d; ++r) {
            dot = sum(dot,product(conjugate(a.a[r][i]),a.a[r][j]));
            dot = sum(dot,product(conjugate(b.a[r][i]),b.a[r][j]));
        }
        if (!equal(dot,i == j ? scale(one,INT64_C(1) << (2u*a.h)) : zero)) return 0;
    }
    for (mask = 0; mask < 3; ++mask)
        if (!branch(&b,1,mask) || clean(&b)) return 0;
    return 1;
}

static int reject_tests(void) {
    static const Gate illegal[] = {{CX,0,0}, {X,3,0}, {REJECT,0,0}, {Z,0,1}, {CZ,0,3}};
    Gate many[MAX_H+1];
    size_t i;
    for (i = 0; i < COUNT(illegal); ++i)
        if (valid(&(Program){"bad",3,illegal+i,1})) return 0;
    for (i = 0; i < COUNT(many); ++i) many[i] = (Gate){H,0,0};
    return valid(&(Program){"limit",1,many,MAX_H}) &&
        !valid(&(Program){"overflow",1,many,COUNT(many)}) &&
        !valid(&(Program){"absent",1,NULL,1}) && !valid(&(Program){"wide",4,NULL,0}) &&
        !valid(&(Program){"narrow",0,NULL,0});
}

static int certify(Totals *totals) {
    size_t i;
    if (!scalar_tests() || !reject_tests() || !measurement_tests()) return 0;
    for (i = 0; i < COUNT(programs); ++i) {
        const Program *p = programs+i;
        Matrix u;
        if (!evaluate(p,&u) || !tableau(p,&u,totals) || !landmarks(p,&u)) {
            fprintf(stderr,"failed at %s\n",p->name);
            return 0;
        }
        totals->columns += u.d;
        totals->entries += u.d*u.d;
        totals->prefixes += (unsigned)p->count;
    }
    return 1;
}
static const char *const verify_text[] = {
    "# SPDX-License-Identifier: MIT\n",
    "# Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n",
    "# https://github.com/copull-ai/proofs\n",
    "\"\"\"Compare complex entries directly. No fitted phases or relative tolerances.\"\"\"\n",
    "from decimal import Decimal, localcontext\n",
    "from importlib.metadata import version\n",
    "from itertools import combinations\n",
    "from pathlib import Path\n",
    "import argparse\n",
    "import json\n",
    "import numpy as np\n",
    "import cudaq\n",
    "import qiskit\n",
    "from qiskit import qasm3\n",
    "from qiskit.quantum_info import Operator, Statevector\n",
    "\n",
    "cudaq.set_target(\"qpp-cpu\")\n",
    "import kernels\n",
    "\n",
    "TOL = 1e-15\n",
    "SHOTS = 128\n",
    "\n",
    "def require(test, message):\n",
    "    if not test:\n",
    "        raise ValueError(message)\n",
    "\n",
    "def error(label, actual, expected):\n",
    "    a, b = np.asarray(actual), np.asarray(expected)\n",
    "    require(a.shape == b.shape, f\"{label} shape {a.shape} vs {b.shape}\")\n",
    "    e = float(np.max(np.abs(a-b)))\n",
    "    require(np.isfinite(e) and e <= TOL, f\"{label} absolute error {e:.17g}\")\n",
    "    return e\n",
    "\n",
    "def matrix(rows):\n",
    "    name, height, width, h = next(rows).split()\n",
    "    n, m, k = map(int, (height, width, h))\n",
    "    require(n in (2, 4, 8) and m in (2, 4, 8) and 0 <= k <= 12, name)\n",
    "    nums = []\n",
    "    with localcontext() as ctx:\n",
    "        ctx.prec = 80\n",
    "        s, den = Decimal(2).sqrt()/2, 1 << k\n",
    "        for _ in range(n*m):\n",
    "            a, b, c, d = map(int, next(rows).split())\n",
    "            nums.append(complex((a+(b-d)*s)/den, (c+(b+d)*s)/den))\n",
    "    return name, np.array(nums).reshape(n, m)\n",
    "\n",
    "def reversal(n):\n",
    "    width = n.bit_length()-1\n",
    "    return [int(format(i, f\"0{width}b\")[::-1], 2) for i in range(n)]\n",
    "\n",
    "def from_trace(u, n, name):\n",
    "    # A trace contains only touched wires. The empty trace is scalar.\n",
    "    if name == \"empty_pair\" and u.shape == (1, 1):\n",
    "        return u[0, 0] * np.eye(n)\n",
    "    require(u.shape == (n, n), f\"{name} incomplete trace\")\n",
    "    rev = reversal(n)\n",
    "    return u[np.ix_(rev, rev)]\n",
    "\n",
    "def native(rows, n, name):\n",
    "    label, dim, size = next(rows).split()\n",
    "    require(label == name and int(dim) == n and int(size) in (1, n), name)\n",
    "    m = int(size)\n",
    "    def numbers(k):\n",
    "        return np.array([complex(*map(float, next(rows).split())) for _ in range(k*k)]).reshape(k, k)\n",
    "    # C++ state::operator[] reads q[0] as MSB. Preparation already uses\n",
    "    # q[0] as LSB, so only output rows need reindexing on this path.\n",
    "    return from_trace(numbers(m), n, name), numbers(n).T[reversal(n), :]\n",
    "\n",
    "def compare(name, expected, cpp):\n",
    "    n = len(expected)\n",
    "    qc = qasm3.load(name+\".qasm\")\n",
    "    require(1 << qc.num_qubits == n and not qc.num_clbits, name)\n",
    "    kernel = getattr(kernels, \"ck_\"+name)\n",
    "    traces = {\n",
    "        \"qiskit_operator\": Operator(qc).data,\n",
    "        \"qiskit_states\": np.column_stack([Statevector.from_int(j, n).evolve(qc).data for j in range(n)]),\n",
    "        \"cudaq_unitary\": from_trace(np.asarray(cudaq.get_unitary(kernel, 0)), n, name),\n",
    "        \"cudaq_states\": np.column_stack([np.array(cudaq.get_state(kernel, j), copy=True) for j in range(n)])\n",
    "    }\n",
    "    if cpp is not None:\n",
    "        traces[\"cpp_unitary\"], traces[\"cpp_states\"] = native(cpp, n, name)\n",
    "    scores = {k: error(name+\" \"+k, v, expected) for k, v in traces.items()}\n",
    "    scores[\"pairwise\"] = max(error(name+\" \"+a+\" \"+b, traces[a], traces[b])\n",
    "                             for a, b in combinations(traces, 2))\n",
    "    print(json.dumps(dict(program=name, columns=n, max_abs=scores), sort_keys=True))\n",
    "    return scores\n",
    "\n",
    "def counts(label, outcomes):\n",
    "    outcomes = list(outcomes)\n",
    "    require(len(outcomes) == SHOTS and set(outcomes) == {0, 8}, f\"{label} dirty or missing branch\")\n",
    "    return [outcomes.count(0), outcomes.count(8)]\n",
    "\n",
    "def dynamic(expected, cpp):\n",
    "    # Qiskit imports the conditional. Evolve its actual block on the parent\n",
    "    # qubits in block order. Keep the two projections unnormalised for K_m.\n",
    "    qc = qasm3.load(\"cleanup.qasm\")\n",
    "    require(qc.num_qubits == 3 and qc.num_clbits == 1 and qc.global_phase == 0, \"dynamic ports\")\n",
    "    ops = [inst.operation.name for inst in qc.data]\n",
    "    idx = ops.index(\"measure\")\n",
    "    require(ops.count(\"measure\") == ops.count(\"if_else\") == 1 and ops[idx+1] == \"if_else\",\n",
    "            \"expected one measurement followed by feedback\")\n",
    "    measure, cond = qc.data[idx], qc.data[idx+1]\n",
    "    require(tuple(measure.qubits) == (qc.qubits[2],), \"work wire\")\n",
    "    require(cond.operation.condition == (measure.clbits[0], True) and len(cond.operation.blocks) == 1,\n",
    "            \"feedback condition\")\n",
    "    block = cond.operation.blocks[0]\n",
    "    positions = [qc.find_bit(q).index for q in cond.qubits]\n",
    "    def evolve(state, instructions):\n",
    "        for item in instructions:\n",
    "            state = state.evolve(item.operation, qargs=[qc.find_bit(q).index for q in item.qubits])\n",
    "        return state\n",
    "    def finish(state, m):\n",
    "        if m:\n",
    "            state = state.evolve(block, qargs=positions)\n",
    "        return evolve(state, qc.data[idx+2:])\n",
    "    pre = [evolve(Statevector.from_int(j, 8), qc.data[:idx]) for j in range(4)]\n",
    "    errors = []\n",
    "    for m in (0, 1):\n",
    "        keep = (np.arange(8) >> 2) == m\n",
    "        out = np.column_stack([finish(Statevector(x.data*keep), m).data for x in pre])\n",
    "        errors.append(error(f\"branch {m}\", out, expected[m]))\n",
    "        error(f\"clean {m}\", out, np.eye(8, 4)/np.sqrt(2.0))\n",
    "    rng = np.random.default_rng(1729)\n",
    "    qiskit_samples = []\n",
    "    for _ in range(SHOTS):\n",
    "        pre[0].seed(rng)\n",
    "        bit, state = pre[0].measure([2])\n",
    "        result = finish(state, int(bit))\n",
    "        result.seed(rng)\n",
    "        value, _ = result.measure()\n",
    "        qiskit_samples.append((int(bit) << 3) | int(value, 2))\n",
    "    cudaq.set_random_seed(1729)\n",
    "    samples = dict(qiskit=counts(\"Qiskit\", qiskit_samples),\n",
    "                   cudaq=counts(\"CUDA-Q\", cudaq.run(kernels.ck_cleanup, shots_count=SHOTS)))\n",
    "    if cpp is not None:\n",
    "        samples[\"cpp\"] = counts(\"C++\", map(int, cpp))\n",
    "    print(json.dumps(dict(branch_max_abs=errors, clean_by_outcome=samples), sort_keys=True))\n",
    "    return max(errors)\n",
    "\n",
    "def main():\n",
    "    parser = argparse.ArgumentParser()\n",
    "    parser.add_argument(\"--cpp\", type=Path, help=\"output of the C++ driver\")\n",
    "    args = parser.parse_args()\n",
    "    cpp = iter(args.cpp.read_text().splitlines()) if args.cpp else None\n",
    "    versions = {k: version(k) for k in (\"cudaq-core\", \"qiskit\", \"qiskit-qasm3-import\", \"numpy\")}\n",
    "    require(versions[\"cudaq-core\"] == \"0.17.0\" and qiskit.__version__ == \"2.6.3\", \"version mismatch\")\n",
    "    print(json.dumps(dict(versions=versions, target=\"qpp-cpu\", tolerance=TOL), sort_keys=True))\n",
    "    rows = iter(Path(\"exact.txt\").read_text().splitlines())\n",
    "    count = int(next(rows))\n",
    "    require(count == 23, \"program count\")\n",
    "    names = set()\n",
    "    columns = entries = 0\n",
    "    peak = {}\n",
    "    for _ in range(count):\n",
    "        name, expected = matrix(rows)\n",
    "        require(name not in names and expected.shape[0] == expected.shape[1], \"static record\")\n",
    "        names.add(name)\n",
    "        for key, e in compare(name, expected, cpp).items():\n",
    "            peak[key] = max(peak.get(key, 0), e)\n",
    "        columns += len(expected)\n",
    "        entries += expected.size\n",
    "    require(names == {n[3:] for n in dir(kernels) if n.startswith(\"ck_\")} - {\"cleanup\"}, \"kernel names\")\n",
    "    branches = [matrix(rows) for _ in range(2)]\n",
    "    require([n for n, _ in branches] == [\"branch0\", \"branch1\"] and next(rows, None) is None,\n",
    "            \"branch records\")\n",
    "    peak[\"dynamic\"] = dynamic([v for _, v in branches], cpp)\n",
    "    print(json.dumps(dict(status=\"PASS\", programs=count, basis_columns=columns, entries=entries,\n",
    "                          peak=peak, cpp=cpp is not None), sort_keys=True))\n",
    "\n",
    "if __name__ == \"__main__\":\n",
    "    main()\n",
};

static const char *const replay_text[] = {
    "// SPDX-License-Identifier: MIT\n",
    "// Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n",
    "// https://github.com/copull-ai/proofs\n",
    "#include \"kernels.hpp\"\n",
    "#include <cudaq/algorithms/get_state.h>\n",
    "#include <cudaq/algorithms/unitary.h>\n",
    "#include <cudaq/algorithms/run.h>\n",
    "#include <iomanip>\n",
    "#include <iostream>\n",
    "#include <stdexcept>\n",
    "\n",
    "template <class Kernel>\n",
    "void check(const char *name, Kernel kernel, int n) {\n",
    "    auto u = cudaq::contrib::get_unitary_cmat(kernel, 0);\n",
    "    if (u.rows() != u.cols()) throw std::runtime_error(\"non-square trace\");\n",
    "    std::cout << name << ' ' << n << ' ' << u.rows() << '\\n';\n",
    "    for (std::size_t i = 0; i < u.rows(); ++i)\n",
    "        for (std::size_t j = 0; j < u.cols(); ++j)\n",
    "            std::cout << u(i,j).real() << ' ' << u(i,j).imag() << '\\n';\n",
    "    for (int j = 0; j < n; ++j) {\n",
    "        auto psi = cudaq::get_state(kernel, j);\n",
    "        for (int i = 0; i < n; ++i) {\n",
    "            auto a = psi[i];\n",
    "            std::cout << a.real() << ' ' << a.imag() << '\\n';\n",
    "        }\n",
    "    }\n",
    "}\n",
    "\n",
    "int main() {\n",
    "    std::cout << std::setprecision(17);\n",
    "    cudaq::set_random_seed(1729);\n",
};


enum Language { PYTHON, CPP, QASM };
static const char *const header_text[] = {
    "SPDX-License-Identifier: MIT\n",
    "Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n",
    "https://github.com/copull-ai/proofs\n"
};
static void credit(FILE *f, enum Language l) {
    size_t i;
    for (i = 0; i < COUNT(header_text); ++i)
        fprintf(f,"%s%s",l == PYTHON ? "# " : "// ",header_text[i]);
}

/* The caller provides a new, empty, private directory. No path is taken
 * from the command line. Refuse existing readable output files.
 */
static FILE *create(const char *name) {
    FILE *old = fopen(name,"rb");
    if (old) { fclose(old); return NULL; }
    return fopen(name,"wb");
}
static int finish(FILE *f) {
    const int ok = !ferror(f);
    return fclose(f) == 0 && ok;
}

static void gates(FILE *f, enum Language l, const Program *p, const char *pad) {
    static const char *const spelling[][REJECT] = {
        {"h","s","s.adj","x","y","z","t","t.adj","x.ctrl","z.ctrl"},
        {"h","s","s<cudaq::adj>","x","y","z","t","t<cudaq::adj>",
         "x<cudaq::ctrl>","z<cudaq::ctrl>"},
        {"h","s","sdg","x","y","z","t","tdg","cx","cz"}
    };
    size_t i;
    for (i = 0; i < p->count; ++i) {
        const Gate g = p->code[i];
        fprintf(f,"%s%s%s",pad,spelling[l][g.op],l == QASM ? " " : "(");
        if (g.op >= CX) fprintf(f,"q[%u], ",g.c);
        fprintf(f,"q[%u]%s\n",g.t,l == QASM ? ";" : l == CPP ? ");" : ")");
    }
}

static void kernel(FILE *f, enum Language l, const Program *p) {
    unsigned i;
    if (l == QASM) {
        fprintf(f,"OPENQASM 3.0;\ninclude \"stdgates.inc\";\nqubit[%u] q;\n",p->wires);
        gates(f,l,p,"");
        return;
    }
    if (l == PYTHON) {
        fprintf(f,"\n@cudaq.kernel\ndef ck_%s(col: int):\n    q = cudaq.qvector(%u)\n",
                p->name,p->wires);
        for (i = 0; i < p->wires; ++i)
            fprintf(f,"    if col & %u:\n        x(q[%u])\n",1u << i,i);
    } else {
        fprintf(f,"\nstruct ck_%s {\n  void operator()(int col) __qpu__ {\n"
                  "    cudaq::qvector q(%u);\n",p->name,p->wires);
        for (i = 0; i < p->wires; ++i)
            fprintf(f,"    if (col & %u) x(q[%u]);\n",1u << i,i);
    }
    gates(f,l,p,"    ");
    if (l == CPP) fputs("  }\n};\n",f);
}

static void dynamic_kernel(FILE *f, enum Language l) {
    if (l == QASM) {
        fputs("OPENQASM 3.0;\ninclude \"stdgates.inc\";\nqubit[3] q;\nbit m;\n",f);
        gates(f,l,stages,"");
        fputs("m = measure q[2];\nif (m) {\n",f);
        gates(f,l,stages+1,"    ");
        fputs("}\n",f);
        gates(f,l,stages+2,"");
    } else if (l == PYTHON) {
        fputs("\n@cudaq.kernel\ndef ck_cleanup() -> int:\n    q = cudaq.qvector(3)\n",f);
        gates(f,l,stages,"    ");
        fputs("    result = 0\n    m = mz(q[2])\n    if m:\n        result = 8\n",f);
        gates(f,l,stages+1,"        ");
        gates(f,l,stages+2,"    ");
        fputs("    if mz(q[0]):\n        result += 1\n    if mz(q[1]):\n"
              "        result += 2\n    if mz(q[2]):\n        result += 4\n"
              "    return result\n",f);
    } else {
        fputs("\nstruct ck_cleanup {\n  int operator()() __qpu__ {\n    cudaq::qvector q(3);\n",f);
        gates(f,l,stages,"    ");
        fputs("    int result = 0;\n    auto m = mz(q[2]);\n    if (m) {\n      result = 8;\n",f);
        gates(f,l,stages+1,"      ");
        fputs("    }\n",f);
        gates(f,l,stages+2,"    ");
        fputs("    if (mz(q[0])) result += 1;\n    if (mz(q[1])) result += 2;\n"
              "    if (mz(q[2])) result += 4;\n    return result;\n  }\n};\n",f);
    }
}

static int write_kernels(enum Language l) {
    size_t i;
    FILE *f = create(l == PYTHON ? "kernels.py" : "kernels.hpp");
    if (!f) return 0;
    credit(f,l);
    fputs(l == PYTHON ? "import cudaq\n" :
          "#ifndef COPULL_EIGHTH_KERNELS_HPP\n#define COPULL_EIGHTH_KERNELS_HPP\n#include <cudaq.h>\n",f);
    for (i = 0; i < COUNT(programs); ++i) kernel(f,l,programs+i);
    dynamic_kernel(f,l);
    if (l == CPP) fputs("#endif\n",f);
    return finish(f);
}
static int write_qasm(void) {
    size_t i;
    for (i = 0; i <= COUNT(programs); ++i) {
        char file[96];
        FILE *f;
        const int dynamic = i == COUNT(programs);
        const int n = snprintf(file,sizeof(file),"%s.qasm",dynamic ? "cleanup" : programs[i].name);
        if (n <= 0 || (size_t)n >= sizeof(file)) return 0;
        f = create(file);
        if (!f) return 0;
        credit(f,QASM);
        if (dynamic) dynamic_kernel(f,QASM);
        else kernel(f,QASM,programs+i);
        if (!finish(f)) return 0;
    }
    return 1;
}

static void write_matrix(FILE *f, const char *name, const Matrix *u, unsigned cols) {
    unsigned r, j;
    fprintf(f,"%s %u %u %u\n",name,u->d,cols,u->h);
    for (r = 0; r < u->d; ++r) for (j = 0; j < cols; ++j) {
        const int64_t *a = u->a[r][j].v;
        fprintf(f,"%" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n",a[0],a[1],a[2],a[3]);
    }
}
static int write_oracle(void) {
    size_t i;
    unsigned m;
    FILE *f = create("exact.txt");
    Matrix u;
    if (!f) return 0;
    fprintf(f,"%u\n",(unsigned)COUNT(programs));
    for (i = 0; i < COUNT(programs); ++i) {
        if (!evaluate(programs+i,&u)) { fclose(f); return 0; }
        write_matrix(f,programs[i].name,&u,u.d);
    }
    for (m = 0; m < 2; ++m) {
        if (!branch(&u,m,3)) { fclose(f); return 0; }
        write_matrix(f,m ? "branch1" : "branch0",&u,4);
    }
    return finish(f);
}

static int write_drivers(void) {
    FILE *f = create("replay.cpp");
    size_t i;
    if (!f) return 0;
    for (i = 0; i < COUNT(replay_text); ++i) fputs(replay_text[i],f);
    for (i = 0; i < COUNT(programs); ++i)
        fprintf(f,"    check(\"%s\", ck_%s{}, %u);\n",
                programs[i].name,programs[i].name,1u << programs[i].wires);
    fputs("    for (int v : cudaq::run(128, ck_cleanup{})) std::cout << v << '\\n';\n"
          "    return std::cout.flush() ? 0 : 1;\n}\n",f);
    if (!finish(f)) return 0;
    f = create("verify.py");
    if (!f) return 0;
    for (i = 0; i < COUNT(verify_text); ++i) fputs(verify_text[i],f);
    return finish(f);
}
static int export_all(void) {
    return write_oracle() && write_kernels(PYTHON) && write_kernels(CPP) &&
           write_qasm() && write_drivers();
}

static int report(const Totals *t) {
    return printf("{\"programs\":%u,\"prefixes\":%u,\"basis_columns\":%u,"
                  "\"matrix_entries\":%u,\"clifford_programs\":%u,\"signed_pauli_rows\":%u,"
                  "\"kraus_branches\":2,\"rejected_feedback_masks\":3}\n",
                  (unsigned)COUNT(programs),t->prefixes,t->columns,t->entries,t->clifford,t->rows) >= 0
           && fflush(stdout) == 0;
}

int main(int argc, char **argv) {
    Totals t = {0};
    const int emit = argc == 2 && !strcmp(argv[1],"--emit");
    const int show = argc == 2 && !strcmp(argv[1],"--report");
    if (argc != 1 && !emit && !show) {
        fputs("usage: quantum_kernels_cert [--report | --emit]\n",stderr);
        return 2;
    }
    if (!certify(&t)) {
        fputs("exact verification failed\n",stderr);
        return 1;
    }
    if (emit && !export_all()) {
        fputs("export failed, use an empty writable directory\n",stderr);
        return 1;
    }
    return show && !report(&t) ? 1 : 0;
}
