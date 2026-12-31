/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 *
 * Four spin orbitals, six address bits, two measured flags.
 * Build with cc -std=c99 -O2 molecular_block_cert.c -o check
 */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* Molecular.routeWord, including its out-of-range returns. */
#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) { return a - b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) { return a << (b & 63u); }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Molecular_routeWord(uint64_t v_a_1_, uint64_t v_b_2_, uint64_t v_l_3_, uint64_t v_m_4_, uint64_t v_c_5_, uint64_t v_u_6_, uint64_t v_v_7_){
_start:
{
uint64_t v___y_9_; uint64_t v___x_20_; uint8_t v___x_21_; 
v___x_20_ = 2ULL;
v___x_21_ = lean_uint64_dec_lt(v_a_1_, v___x_20_);
if (v___x_21_ == 0)
{
uint64_t v___x_22_; 
v___x_22_ = 1024ULL;
return v___x_22_;
}
else
{
uint8_t v___x_23_; 
v___x_23_ = lean_uint64_dec_lt(v_b_2_, v___x_20_);
if (v___x_23_ == 0)
{
uint64_t v___x_24_; 
v___x_24_ = 1024ULL;
return v___x_24_;
}
else
{
uint8_t v___x_25_; 
v___x_25_ = lean_uint64_dec_lt(v_l_3_, v___x_20_);
if (v___x_25_ == 0)
{
uint64_t v___x_26_; 
v___x_26_ = 1024ULL;
return v___x_26_;
}
else
{
uint8_t v___x_27_; 
v___x_27_ = lean_uint64_dec_lt(v_m_4_, v___x_20_);
if (v___x_27_ == 0)
{
uint64_t v___x_28_; 
v___x_28_ = 1024ULL;
return v___x_28_;
}
else
{
uint8_t v___x_29_; 
v___x_29_ = lean_uint64_dec_lt(v_c_5_, v___x_20_);
if (v___x_29_ == 0)
{
uint64_t v___x_30_; 
v___x_30_ = 1024ULL;
return v___x_30_;
}
else
{
uint64_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 512ULL;
v___x_32_ = lean_uint64_dec_lt(v_u_6_, v___x_31_);
if (v___x_32_ == 0)
{
uint64_t v___x_33_; 
v___x_33_ = 1024ULL;
return v___x_33_;
}
else
{
uint8_t v___x_34_; 
v___x_34_ = lean_uint64_dec_lt(v_v_7_, v___x_31_);
if (v___x_34_ == 0)
{
uint64_t v___x_35_; 
v___x_35_ = 1024ULL;
return v___x_35_;
}
else
{
uint64_t v___x_36_; uint8_t v___x_37_; 
v___x_36_ = 1ULL;
v___x_37_ = lean_uint64_dec_lt(v_l_3_, v___x_36_);
if (v___x_37_ == 0)
{
v___y_9_ = v_v_7_;
goto v___jp_8_;
}
else
{
v___y_9_ = v_u_6_;
goto v___jp_8_;
}
}
}
}
}
}
}
}
v___jp_8_:
{
uint64_t v___x_10_; uint64_t v___x_11_; uint64_t v___x_12_; uint64_t v___x_13_; uint64_t v___x_14_; uint64_t v___x_15_; uint64_t v___x_16_; uint64_t v___x_17_; uint64_t v___x_18_; uint64_t v___x_19_; 
v___x_10_ = lean_uint64_mul(v_a_1_, v_b_2_);
v___x_11_ = lean_uint64_add(v_m_4_, v_c_5_);
v___x_12_ = 1ULL;
v___x_13_ = lean_uint64_shift_left(v_m_4_, v___x_12_);
v___x_14_ = lean_uint64_mul(v___x_13_, v_c_5_);
v___x_15_ = lean_uint64_sub(v___x_11_, v___x_14_);
v___x_16_ = lean_uint64_mul(v___x_10_, v___x_15_);
v___x_17_ = 9ULL;
v___x_18_ = lean_uint64_shift_left(v___x_16_, v___x_17_);
v___x_19_ = lean_uint64_add(v___y_9_, v___x_18_);
return v___x_19_;
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))
enum { SYS = 16, ADDR = 64, LOGICAL = SYS * ADDR, WIRES = 13, CAPACITY = 144 };
enum { VALUE = 512, REJECT = 1024, SECTOR = 6, UNIT = 3, DEN = 128 };
enum { AND4, TOFFOLI, FREDKIN, LOOKUP, LOOKUP_M, BLOCK, BLOCK_M, PROGRAMS };
enum Op { X, Z, H, T, TD, S, SD, CX, CZ, CCZ, COMPUTE, UNDO, REL, ADJ, ERASE };
typedef struct { enum Op op; unsigned a, b, t; } Gate;
typedef struct {
    const char *name;
    unsigned wires, input, count, measurements, inverse;
    Gate code[CAPACITY];
} Circuit;

static unsigned bit(unsigned v, unsigned i) { return (v >> i) & 1u; }
static unsigned pop(unsigned x) {
    unsigned n = 0;
    for (; x; x &= x-1u) ++n;
    return n;
}
static int parity_sign(unsigned x) { return (pop(x) & 1u) ? -1 : 1; }

static void gate(Circuit *p, enum Op op, unsigned a, unsigned b, unsigned t) {
    if (p->count < CAPACITY) {
        p->code[p->count] = (Gate){op,a,b,t};
        p->measurements += (unsigned)(op == ERASE);
    }
    ++p->count;
}
static void single(Circuit *p, enum Op op, unsigned t) { gate(p,op,0,0,t); }
static void pair(Circuit *p, enum Op op, unsigned a, unsigned t) { gate(p,op,a,0,t); }
static void cx(Circuit *p, unsigned a, unsigned t) { pair(p,CX,a,t); }
static void cz(Circuit *p, unsigned a, unsigned t) { pair(p,CZ,a,t); }
static void ccz(Circuit *p, unsigned a, unsigned b, unsigned t) { gate(p,CCZ,a,b,t); }
static void swap_block(Circuit *p, enum Op op, unsigned l, unsigned u, unsigned v) {
    cx(p,u,v); gate(p,op,l,v,u); cx(p,u,v);
}
/* Four T gates on a clean target. The two middle CNOT pairs implement
 * t - (t xor b) + (t xor a xor b) - (t xor a) in eighth turns.
 * The final S removes the phase -i on the product. */
static void temporary_and(Circuit *p, unsigned a, unsigned b, unsigned t) {
    single(p,H,t); single(p,T,t); cx(p,b,t); single(p,TD,t); cx(p,a,t);
    single(p,T,t); cx(p,b,t); single(p,TD,t); cx(p,a,t);
    single(p,H,t); single(p,S,t);
}
static void triple_phase(Circuit *p, unsigned a, unsigned b, unsigned t) {
    cx(p,b,t); single(p,TD,t); cx(p,a,t); single(p,T,t);
    cx(p,b,t); single(p,TD,t); cx(p,a,t); single(p,T,b); single(p,T,t);
    cx(p,a,b); single(p,T,a); single(p,TD,b); cx(p,a,b);
}

static void toffoli(Circuit *p, unsigned a, unsigned b, unsigned t) {
    single(p,H,t); triple_phase(p,a,b,t); single(p,H,t);
}

/* Expand relative-phase products on arbitrary targets. The adjoint must
 * reverse every instruction, including the final S of the forward map. */
static void expand(Circuit *piece, Gate g) {
    if (g.op == CCZ) triple_phase(piece,g.a,g.b,g.t);
    else if (g.op == REL || g.op == COMPUTE) temporary_and(piece,g.a,g.b,g.t);
    else {
        Circuit work = {0};
        unsigned i;
        temporary_and(&work,g.a,g.b,g.t);
        for (i = work.count; i; --i) {
            Gate h = work.code[i-1u];
            if (h.op == T) h.op = TD;
            else if (h.op == TD) h.op = T;
            else if (h.op == S) h.op = SD;
            gate(piece,h.op,h.a,h.b,h.t);
        }
    }
}

/* The address is (a,b,l) from high to low. One work wire visits the four
 * upper-address indicators 11,01,00,10,11. Write (AND,OR) by XOR.
 * The inverse visits the same indicators in reverse order. */
static void unary(Circuit *p, unsigned reverse) {
    const unsigned a = 2, b = 1, u = 4, v = 5, w = 6;
    if (!reverse) {
        cx(p,w,u); cx(p,w,v); cx(p,b,w); cx(p,w,v);
        single(p,X,w); cx(p,a,w); single(p,X,w); cx(p,b,w);
        cx(p,w,v); cx(p,a,w);
    } else {
        cx(p,a,w); cx(p,w,v);
        cx(p,b,w); single(p,X,w); cx(p,a,w); single(p,X,w);
        cx(p,w,v); cx(p,b,w); cx(p,w,v); cx(p,w,u);
    }
}
static void lookup(Circuit *p, int measured) {
    gate(p,COMPUTE,2,1,6);
    unary(p,0);
    swap_block(p,REL,0,4,5);
    cx(p,4,3);
    p->inverse = p->count + 1u;
    swap_block(p,ADJ,0,4,5);
    unary(p,1);
    gate(p,measured ? ERASE : UNDO,2,1,6);
}

/* System wires are 0..3, little endian. W and C are products on the two
 * high address pairs. V is a reusable flag. No data wire is assumed zero. */
enum { K = 4, L = 5, B = 6, A = 7, J4 = 8, J5 = 9, C = 10, W = 11, V = 12 };
static void route_pair(Circuit *p, unsigned other, unsigned i) {
    swap_block(p,REL,L,W,other);
    cx(p,i,i+1u); ccz(p,C,W,i+1u); cx(p,i,i+1u);
    swap_block(p,ADJ,L,W,other);
}
static void exception(Circuit *p) {
    /* The 00 row at l=1 chooses +Z0 or +Z2. The minus from CZ(C,V)
     * cancels the base sign. The data are only borrowed for the phase. */
    single(p,X,W); cx(p,A,W); cx(p,B,W);
    gate(p,COMPUTE,L,W,V); cz(p,C,V);
    swap_block(p,REL,K,0,2);
    ccz(p,C,V,0);
    swap_block(p,ADJ,K,0,2);
    gate(p,UNDO,L,W,V);
    cx(p,B,W); cx(p,A,W); single(p,X,W);
}
static void select_rows(Circuit *p, int measured) {
    unsigned i;
    gate(p,COMPUTE,J5,J4,C);
    gate(p,COMPUTE,A,B,W);

    /* 00,01,10,11 start with -I,+Z0,+Z2,-I, respectively. */
    single(p,X,J5); single(p,Z,J5); single(p,X,J5); single(p,Z,J4);
    cz(p,J4,0); cz(p,J5,2); cz(p,C,0); cz(p,C,2);

    /* For the last 16 addresses take the two columns at index l.
     * Z0 Z1 uses (!a & b, a). Z2 Z3 uses (a & b, b).
     * Both right columns are borrowed address wires, restored in place. */
    cx(p,B,W); route_pair(p,A,0); cx(p,B,W);
    route_pair(p,B,2);
    exception(p);

    /* a=1 selects the four off-diagonal rows. Each pair of Y gates
     * contributes a minus sign when represented by X after Z. */
    gate(p,COMPUTE,C,A,V); single(p,Z,V); cz(p,V,B); cz(p,V,L);
    for (i = 0; i < 4; ++i) cx(p,V,i);
    gate(p,UNDO,C,A,V);
    gate(p,measured ? ERASE : UNDO,A,B,W);
    gate(p,measured ? ERASE : UNDO,J5,J4,C);
}
static void molecule(Circuit *p, int measured) {
    unsigned i;
    for (i = K; i <= J5; ++i) single(p,H,i);
    select_rows(p,measured);
    for (i = J5; i >= K; --i) single(p,H,i);
}

static int valid(const Circuit *p) {
    unsigned i, m = 0;
    if (!p->count || p->count > CAPACITY || !p->input || p->input > p->wires ||
        p->wires > WIRES || !p->name) return 0;
    for (i = 0; i < p->count; ++i) {
        Gate g = p->code[i];
        if ((unsigned)g.op > ERASE || g.t >= p->wires) return 0;
        if (g.op >= CX ? (g.a >= p->wires || g.a == g.t) : g.a != 0) return 0;
        if (g.op >= CCZ ? (g.b >= p->wires || g.b == g.a || g.b == g.t) : g.b != 0) return 0;
        if (g.op == ERASE) ++m;
    }
    return m == p->measurements && m <= 2;
}
static int build(Circuit p[PROGRAMS]) {
    static const char *const names[PROGRAMS] = {
        "temporary_and", "toffoli", "fredkin", "lookup", "lookup_feedback",
        "molecule", "molecule_feedback"
    };
    unsigned i;
    for (i = 0; i < PROGRAMS; ++i) {
        p[i].name = names[i];
        p[i].wires = i < LOOKUP ? 3u : i < BLOCK ? 7u : WIRES;
        p[i].input = i < LOOKUP ? 3u : i < BLOCK ? 4u : 10u;
    }
    temporary_and(p+AND4,0,1,2);
    toffoli(p+TOFFOLI,0,1,2);
    cx(p+FREDKIN,1,2); toffoli(p+FREDKIN,0,2,1); cx(p+FREDKIN,1,2);
    lookup(p+LOOKUP,0); lookup(p+LOOKUP_M,1);
    molecule(p+BLOCK,0); molecule(p+BLOCK_M,1);
    for (i = 0; i < PROGRAMS; ++i) if (!valid(p+i)) return 0;
    return p[LOOKUP_M].measurements == 1 && p[BLOCK_M].measurements == 2;
}

/* The denominator of a small matrix is 2^h. With h <= 8, each numerator
 * component is at most 4^8, so a Gram component is at most 8*4*4^16.
 * Bigger circuits are products of these checked gates, signed permutations
 * and Walsh transforms. They never accumulate such large denominators. */
typedef struct { int64_t v[4]; } Four;
typedef struct { Four e[8][8]; unsigned h; } Matrix;
static const Four zero = {{0,0,0,0}}, one = {{1,0,0,0}}, radical = {{0,1,0,-1}};

static Four plus(Four a, Four b) {
    unsigned i;
    for (i = 0; i < 4; ++i) a.v[i] += b.v[i];
    return a;
}
static Four scale(Four a, int64_t k) {
    unsigned i;
    for (i = 0; i < 4; ++i) a.v[i] *= k;
    return a;
}
static Four star(Four a) {
    return (Four){{a.v[0],-a.v[3],-a.v[2],-a.v[1]}};
}
static Four mul(Four a, Four b) {
    Four out = zero;
    unsigned i, j;
    for (i = 0; i < 4; ++i) for (j = 0; j < 4; ++j) {
        const int64_t t = a.v[i] * b.v[j];
        if (i+j < 4) out.v[i+j] += t;
        else out.v[i+j-4] -= t;
    }
    return out;
}
static Four omega(unsigned k) {
    Four a = zero;
    a.v[k & 3u] = (k & 4u) ? -1 : 1;
    return a;
}
static int same(Four a, Four b) {
    unsigned i;
    for (i = 0; i < 4; ++i) if (a.v[i] != b.v[i]) return 0;
    return 1;
}

static int gram(const Matrix *u) {
    unsigned i, j, k;
    const Four den = scale(one,INT64_C(1) << (2u*u->h));
    for (i = 0; i < 8; ++i) for (j = 0; j < 8; ++j) {
        Four dot = zero;
        for (k = 0; k < 8; ++k)
            dot = plus(dot,mul(star(u->e[k][i]),u->e[k][j]));
        if (!same(dot,i == j ? den : zero)) return 0;
    }
    return 1;
}
static int advance(Matrix *u, Gate g) {
    const unsigned step = 1u << g.t;
    unsigned lo, j;
    if (g.op == H && ++u->h > 8) return 0;
    for (lo = 0; lo < 8; ++lo) if (!(lo & step)) {
        const unsigned hi = lo + step;
        for (j = 0; j < 8; ++j) {
            Four x = u->e[lo][j], y = u->e[hi][j];
            switch (g.op) {
                case H:
                    u->e[lo][j] = mul(radical,plus(x,y));
                    u->e[hi][j] = mul(radical,plus(x,scale(y,-1)));
                    break;
                case CX:
                    if (bit(lo,g.a)) { u->e[lo][j] = y; u->e[hi][j] = x; }
                    break;
                case S: case SD: case T: case TD:
                    u->e[hi][j] = mul(omega(g.op == S ? 2u : g.op == SD ? 6u : g.op == T ? 1u : 7u),y);
                    break;
                default: return 0;
            }
        }
    }
    return gram(u);
}
static int small(const Circuit *p, unsigned id, Matrix *u) {
    unsigned i, j;
    if (p->wires != 3) return 0;
    for (i = 0; i < 8; ++i) u->e[i][i] = one;
    for (i = 0; i < p->count; ++i) if (!advance(u,p->code[i])) return 0;
    for (j = 0; j < 8; ++j) {
        const unsigned ab = (j & 3u) == 3;
        const unsigned swap = bit(j,0) & (bit(j,1) ^ bit(j,2));
        const unsigned out = j ^ (id == FREDKIN ? 6u*swap : 4u*ab);
        const unsigned phase = id == AND4 && bit(j,2) ? (ab ? 6u : 2u) : 0u;
        const Four val = scale(omega(phase),INT64_C(1) << u->h);
        for (i = 0; i < 8; ++i) if (!same(u->e[i][j],i == out ? val : zero)) return 0;
    }
    return 1;
}

/* Each emitted three-wire substitution is checked on all eight columns,
 * including both values of a borrowed target. */
static int expansion(enum Op op, const Matrix *product) {
    Circuit piece = {0};
    Matrix u = {0};
    unsigned i, j;
    expand(&piece,(Gate){op,0,1,2});
    if (piece.count > CAPACITY) return 0;
    for (i = 0; i < 8; ++i) u.e[i][i] = one;
    for (i = 0; i < piece.count; ++i) if (!advance(&u,piece.code[i])) return 0;
    if (u.h != (op == CCZ ? 0u : product->h)) return 0;
    for (j = 0; j < 8; ++j) for (i = 0; i < 8; ++i) {
        const Four z = i == j ? scale(one,j == 7 ? -1 : 1) : zero;
        const Four target = op == CCZ ? z : op == REL || op == COMPUTE ?
                            product->e[i][j] : star(product->e[j][i]);
        if (!same(u.e[i][j],target)) return 0;
    }
    return 1;
}

/* Enumerate the entire valid box. Out-of-box representatives include the
 * first invalid digit and the largest word in every argument position. */
static int words(void) {
    static const uint64_t bad[] = {2,3,511,512,1024,UINT64_C(1)<<63,UINT64_MAX};
    unsigned d, u, v, k;
    size_t i;
    for (d = 0; d < 32; ++d) {
        const unsigned a = bit(d,0), b = bit(d,1), l = bit(d,2);
        const unsigned m = bit(d,3), c = bit(d,4);
        for (u = 0; u < VALUE; ++u) for (v = 0; v < VALUE; ++v) {
            const unsigned out = (l ? v : u) + VALUE*(a & b & (m ^ c));
            if (l_Molecular_routeWord(a,b,l,m,c,u,v) != out) return 0;
        }
    }
    for (k = 0; k < 7; ++k) for (i = 0; i < COUNT(bad); ++i) {
        uint64_t z[7] = {1,1,1,1,0,511,511};
        if (k >= 5 && bad[i] < VALUE) continue;
        z[k] = bad[i];
        if (l_Molecular_routeWord(z[0],z[1],z[2],z[3],z[4],z[5],z[6]) != REJECT) return 0;
    }
    return 1;
}

/* Encode (-1)^s i^pop(x & z) X^x Z^z by x + 16*z + 256*s. */
typedef struct { unsigned x, z; int weight; } Row;
static const Row original[] = {
    {0,0,-4},{0,1,7},{0,2,-10},{0,4,7},{0,8,-10},
    {0,3,5},{0,12,5},{0,5,7},{0,6,7},{0,9,7},{0,10,7},
    {15,0,2},{15,3,2},{15,12,2},{15,15,2}
};
static const Row shifted[] = {
    {0,0,-18},{0,1,17},{0,4,17},{0,3,-2},{0,12,-2},
    {15,0,2},{15,3,2},{15,12,2},{15,15,2}
};
static const unsigned sector[SECTOR] = {3,5,6,9,10,12};

static unsigned packet(unsigned id) {
    const Row r = shifted[id];
    return r.x + 16u*r.z + 256u*(unsigned)(r.weight < 0);
}

/* The last bank has eight rows of two alternatives (k=0 or k=1).
 * Only row 1 depends on k. The routed words, not the physical matrix,
 * supply all signs and destinations of the exact SELECT oracle. */
static unsigned routed(unsigned j, unsigned m, unsigned control) {
    static const unsigned tail[8][2] = {
        {0,0},{1,2},{3,3},{4,4},{5,5},{6,6},{7,7},{8,8}
    };
    const unsigned a = bit(j,3), b = bit(j,2), l = bit(j,1), k = bit(j,0);
    const unsigned h = 4u*a + 2u*b, f = bit(j,5), g = bit(j,4);
    const unsigned pair_word = (unsigned)l_Molecular_routeWord(a,b,l,m&1u,control&1u,
        packet(tail[h][k]),packet(tail[h+1u][k]));
    const unsigned bank = (unsigned)l_Molecular_routeWord(f,g,g,m>>1,control>>1,
        packet(f ? 2u : 0u),f ? pair_word % VALUE : packet(1));
    return bank ^ (pair_word & VALUE);
}
static int row_sign(unsigned word, unsigned col) {
    const unsigned z = (word >> 4) & 15u, x = word & 15u;
    return parity_sign(z & col) * (((word >> 8) ^ (pop(x & z) >> 1)) & 1u ? -1 : 1);
}
static int entry(const Row *rows, size_t count, unsigned r, unsigned col) {
    size_t i;
    int sum = 0;
    for (i = 0; i < count; ++i) {
        const Row a = rows[i];
        if ((col ^ a.x) == r) sum += a.weight * row_sign(a.x + 16u*a.z,col);
    }
    return sum;
}

/* Independent occupation model. In this orbital order the product of the
 * two adjacent hopping operators has positive sign on the four flippable
 * determinants. The identity coefficient includes nuclear repulsion. */
static int occupation(unsigned r, unsigned col) {
    const int a = (int)bit(col,0), b = (int)bit(col,1);
    const int c = (int)bit(col,2), d = (int)bit(col,3);
    if (r == col)
        return 28 - 52*(a+c) - 18*(b+d) + 20*(a*b+c*d) + 28*(a+b)*(c+d);
    return (col ^ r) == 15u && a != b && c != d ? 8 : 0;
}
static int price(const Row *rows, size_t n) {
    size_t i;
    int sum = 0;
    for (i = 0; i < n; ++i) {
        if (rows[i].x >= SYS || rows[i].z >= SYS || (pop(rows[i].x & rows[i].z) & 1u) ||
            rows[i].weight < -64 || rows[i].weight > 64) return -1;
        sum += rows[i].weight < 0 ? -rows[i].weight : rows[i].weight;
    }
    return sum;
}

/* A dual functional supported only on two-electron columns. Its absolute
 * value on any Pauli string is at most one. Work with twice its value.
 * With flip mask 15 the last entry may be imaginary, still of modulus one. */
static int dual(void) {
    unsigned x, z;
    const int f = -occupation(3,3) - occupation(12,12) - occupation(5,5)
                  + occupation(10,10) + 2*occupation(10,5);
    for (x = 0; x < SYS; ++x) for (z = 0; z < SYS; ++z) {
        const int s = -parity_sign(z & 3u) - parity_sign(z & 12u)
                      - parity_sign(z & 5u) + parity_sign(z & 10u);
        const Four v = x == 0 ? scale(one,s) :
            x == 15 ? scale(omega(2u*pop(x & z)),2*parity_sign(z & 5u)) : zero;
        const Four sq = mul(star(v),v);
        if (!same(sq,zero) && !same(sq,scale(one,4))) return 0;
    }
    return f == 2*ADDR && price(original,COUNT(original)) == 84 &&
           price(shifted,COUNT(shifted)) == ADDR;
}

typedef struct { unsigned bits, phase, seen; } Path;

/* Between the two Walsh layers every clean basis path has one destination.
 * An erasure projects in the X basis. Factor out 1/sqrt(2) for each one.
 * The mask has bits (CZ0,X0,CZ1,X1,swap0,swap1), indexed by the outcome
 * for the first two pairs and by the low address bit for the last pair.
 * Higher bits independently invert the two molecular CZ decisions. */
enum { RIGHT_MASK = 44 };
static int path(const Circuit *p, unsigned start, unsigned end, unsigned m,
                unsigned mask, Path *s) {
    unsigned i;
    for (i = start; i < end; ++i) {
        const Gate g = p->code[i];
        const unsigned a = bit(s->bits,g.a), b = bit(s->bits,g.b), t = bit(s->bits,g.t);
        const unsigned target = 1u << g.t;
        switch (g.op) {
            case X: s->bits ^= target; break;
            case Z: s->phase += 2u*t; break;
            case CX: s->bits ^= a << g.t; break;
            case CZ: s->phase += 2u*(a & t); break;
            case CCZ: s->phase += 2u*(a & b & t); break;
            case COMPUTE: case UNDO: case REL: case ADJ: {
                /* In quarter turns the forward phase is t*(1-2ab).
                 * For the inverse, negate it at the recovered target. */
                const unsigned f = a & b;
                const int inverse = g.op == UNDO || g.op == ADJ;
                const unsigned old = inverse ? t ^ f : t;
                if ((g.op == COMPUTE || g.op == UNDO) && old) return 0;
                s->phase += old * ((f ^ (unsigned)inverse) ? 3u : 1u);
                s->bits ^= f << g.t;
                break;
            }
            case ERASE: {
                const unsigned j = s->seen++;
                const unsigned outcome = bit(m,j);
                const unsigned phase = bit(mask,2u*outcome) ^ bit(mask,6u+j);
                const unsigned reset = bit(mask,2u*outcome+1u);
                if (t != (a & b)) return 0;
                s->phase += 2u*((outcome & t) ^ (phase & a & b));
                s->bits ^= (t ^ outcome ^ reset) << g.t;
                break;
            }
            default: return 0;
        }
    }
    return 1;
}

static int lookup_ok(const Circuit *p, unsigned mask) {
    unsigned m, col;
    const unsigned undo = p->inverse;
    if (undo >= p->count || p->code[undo].op != ADJ || p->code[undo].a != 0) return 0;
    for (m = 0; m < (1u << p->measurements); ++m) for (col = 0; col < 16; ++col) {
        const unsigned l = bit(col,0), a = bit(col,2), b = bit(col,1);
        const unsigned word = (unsigned)l_Molecular_routeWord(a,b,l,m,m,a&b,a|b);
        Path s = {col,0,0};
        if (!path(p,0,undo,m,mask,&s)) return 0;
        /* Change the reverse Fredkin control only for negative tests. */
        s.bits ^= l ^ bit(mask,4u+l);
        if (!path(p,undo,undo+1u,m,mask,&s)) return 0;
        s.bits ^= l ^ bit(mask,4u+l);
        if (!path(p,undo+1u,p->count,m,mask,&s) ||
            s.bits != (col ^ (word << 3)) || (s.phase & 3u) || s.seen != p->measurements) return 0;
    }
    return 1;
}

typedef struct {
    int h[SYS][SYS], shifted_h[SYS][SYS];
    int block[ADDR][SYS][SYS];
    Matrix small[LOOKUP];
} Oracle;

static int sector_test(Oracle *q) {
    unsigned r, col, seen = 0, outside = 0;
    for (col = 0; col < SYS; ++col) {
        const int d = (int)pop(col)-2;
        const int shift = 14*d*d + 20*d;
        if (d == 0) {
            if (seen >= SECTOR || sector[seen++] != col) return 0;
        } else if (shift) ++outside;
        for (r = 0; r < SYS; ++r) {
            const int h = entry(original,COUNT(original),r,col);
            const int e = entry(shifted,COUNT(shifted),r,col);
            if (h != occupation(r,col) || h-e != (r == col ? shift : 0)) return 0;
            if (h && pop(r) != pop(col)) return 0;
            q->h[r][col] = h;
            q->shifted_h[r][col] = e;
        }
    }
    return seen == SECTOR && outside == SYS-SECTOR && dual();
}
static int spectrum(const Oracle *q) {
    /* Blocks on (5,10) and (6,9), with 3 and 12 isolated. In the first
     * block (4,17-sqrt(305)) is a ground eigenvector. Compare the rational
     * and radical coefficients separately. */
    unsigned r, j;
    const int a = q->h[5][5], d = q->h[10][10], b = q->h[5][10];
    for (j = 0; j < SECTOR; ++j) for (r = 0; r < SYS; ++r) {
        unsigned col = sector[j];
        const int diag[SECTOR] = {-22,-48,-14,-14,20,-22};
        const int v = r == col ? diag[j] : (col ^ r) == 15u && col != 3 && col != 12 ? 8 : 0;
        if (q->h[r][col] != v || q->shifted_h[r][col] != v) return 0;
    }
    return a+d == -28 && (a-d)*(a-d)+4*b*b == 4*4*305 &&
           4*a+17*b == -14*4 && -b == -2*4 &&
           4*b+17*d == -14*17+2*305 && -d == 14-2*17 && 4*305 > 8*8;
}
static int prep(const Circuit *p) {
    unsigned i;
    if (p->count < 12 || p->wires != WIRES || p->input != 10) return 0;
    for (i = 0; i < 6; ++i) {
        const Gate a = p->code[i], b = p->code[p->count-i-1u];
        if (a.op != H || b.op != H || a.t != i+4u || b.t != a.t) return 0;
    }
    return 1;
}

/* Test the actual CZ controls separately from the outcomes. The high bit
 * of the scalar result predicts the residual minus sign even on faulty
 * branches. Count a fault only if some address observes the wrong sign. */
static int address_test(const Circuit *p, Oracle *q) {
    unsigned j, col, m, c, k, faults = 0;
    const unsigned n = 1u << p->measurements;
    int histogram[VALUE] = {0};
    size_t i;
    if (!prep(p)) return 0;
    for (j = 0; j < ADDR; ++j) {
        const unsigned word = routed(j,0,0);
        if (word >= VALUE) return 0;
        ++histogram[word];
        for (m = 0; m < n; ++m) for (c = 0; c < n; ++c) {
            const unsigned out = routed(j,m,c);
            const unsigned mask = RIGHT_MASK | ((m ^ c) << 6);
            const int error_sign = out >= VALUE ? -1 : 1;
            if (out >= REJECT || out % VALUE != word) return 0;
            if (error_sign < 0) faults |= 1u << (m*n+c);
            for (col = 0; col < SYS; ++col) {
                const unsigned r = col ^ (word & 15u);
                Path s = {j*SYS+col,0,0};
                if (!path(p,6,p->count-6u,m,mask,&s) ||
                    s.bits != j*SYS+r || s.seen != p->measurements ||
                    (s.phase & 1u) ||
                    ((s.phase & 2u) ? -1 : 1) != error_sign*row_sign(word,col)) return 0;
                if (!p->measurements)
                    for (k = 0; k < ADDR; ++k)
                        q->block[k][r][col] += parity_sign(k & j)*((s.phase & 2u) ? -1 : 1);
            }
        }
    }
    for (m = 0; m < n; ++m) for (c = 0; c < n; ++c)
        if (bit(faults,m*n+c) != (unsigned)(m != c)) return 0;
    for (i = 0; i < COUNT(shifted); ++i) {
        const int weight = shifted[i].weight;
        const unsigned x = packet((unsigned)i);
        if (histogram[x] != (weight < 0 ? -weight : weight)) return 0;
        histogram[x] = 0;
    }
    return 1;
}

/* U[(k,r),(j,col)] = block[k xor j][r][col]/64. It suffices to compare
 * each pair of address columns with difference t. Each numerator has
 * magnitude at most 64. The dot products fit in 64 bits. */
static int walsh(const Oracle *q) {
    unsigned t, i, j, k, r;
    for (t = 0; t < ADDR; ++t) for (i = 0; i < SYS; ++i) for (j = 0; j < SYS; ++j) {
        int64_t s = 0;
        if (q->block[0][i][j] != q->shifted_h[i][j]) return 0;
        for (k = 0; k < ADDR; ++k) for (r = 0; r < SYS; ++r)
            s += (int64_t)q->block[k][r][i]*q->block[k^t][r][j];
        if (s != (t == 0 && i == j ? ADDR*ADDR : 0)) return 0;
    }
    return 1;
}

static int complete(unsigned m) {
    /* Each branch has the same isometry. Check the sum of its unnormalised
     * weights using the actual cyclotomic numerator of every outcome. */
    Four coeff = one, sum = zero;
    unsigned i;
    for (i = 0; i < m; ++i) coeff = mul(coeff,radical);
    for (i = 0; i < (1u << m); ++i) sum = plus(sum,mul(star(coeff),coeff));
    return same(sum,scale(one,INT64_C(1) << (2u*m)));
}
static int certify(Circuit *p, Oracle *q) {
    unsigned i;
    if (!build(p) || !words() || !same(mul(radical,radical),scale(one,2))) return 0;
    for (i = 0; i < LOOKUP; ++i) if (!small(p+i,i,q->small+i)) return 0;
    for (i = CCZ; i < ERASE; ++i) if (!expansion((enum Op)i,q->small+AND4)) return 0;
    if (!lookup_ok(p+LOOKUP,RIGHT_MASK)) return 0;
    for (i = 0; i < 64; ++i)
        if (lookup_ok(p+LOOKUP_M,i) != (i == RIGHT_MASK)) return 0;
    return sector_test(q) && spectrum(q) && address_test(p+BLOCK,q) &&
           address_test(p+BLOCK_M,q) && walsh(q) &&
           complete(p[LOOKUP_M].measurements) && complete(p[BLOCK_M].measurements);
}

static void instruction(FILE *f, Gate g, const char *pad) {
    static const char *const spelling[CCZ] =
        {"x","z","h","t","tdg","s","sdg","cx","cz"};
    fprintf(f,"%s%s ",pad,spelling[g.op]);
    if (g.op >= CX) fprintf(f,"q[%u], ",g.a);
    fprintf(f,"q[%u];\n",g.t);
}

static void feedback(FILE *f, Gate g, unsigned m) {
    instruction(f,(Gate){H,0,0,g.t},"");
    fprintf(f,"m%u = measure q[%u];\nif (m%u) {\n",m,g.t,m);
    instruction(f,(Gate){CZ,g.a,0,g.b},"    ");
    instruction(f,(Gate){X,0,0,g.t},"    ");
    fputs("}\n",f);
}
static void kernel(FILE *f, const Circuit *p) {
    unsigned i, m = 0;
    fputs("// SPDX-License-Identifier: MIT\n"
          "// Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n"
          "// https://github.com/copull-ai/proofs\n",f);
    fprintf(f,"OPENQASM 3.0;\ninclude \"stdgates.inc\";\nqubit[%u] q;\n",p->wires);
    for (i = 0; i < p->measurements; ++i) fprintf(f,"bit m%u;\n",i);
    for (i = 0; i < p->count; ++i) {
        Gate g = p->code[i];
        if (g.op >= CCZ && g.op < ERASE) {
            Circuit piece = {0};
            unsigned j;
            expand(&piece,g);
            for (j = 0; j < piece.count; ++j) instruction(f,piece.code[j],"");
        } else if (g.op == ERASE) {
            feedback(f,g,m++);
        } else instruction(f,g,"");
    }
}
static void four(FILE *f, Four a) {
    fprintf(f,"[%" PRId64 ",%" PRId64 ",%" PRId64 ",%" PRId64 "]",a.v[0],a.v[1],a.v[2],a.v[3]);
}
static void matrix(FILE *f, const int a[SYS][SYS]) {
    unsigned r, j;
    fputc('[',f);
    for (r = 0; r < SYS; ++r) {
        fputs(r ? ",[" : "[",f);
        for (j = 0; j < SYS; ++j) fprintf(f,"%s%d",j ? "," : "",a[r][j]);
        fputc(']',f);
    }
    fputc(']',f);
}
static void branches(FILE *f, const Circuit *p) {
    unsigned i;
    Four n = one;
    for (i = 0; i < p->measurements; ++i) n = mul(n,radical);
    fprintf(f,"\"%s\":[",p->name);
    for (i = 0; i < (1u << p->measurements); ++i) {
        fprintf(f,"%s{\"outcome\":%u,\"h\":%u,\"factor\":",i ? "," : "",i,p->measurements);
        four(f,n);
        fputc('}',f);
    }
    fputc(']',f);
}
static void oracle(FILE *f, const Circuit *p, const Oracle *q) {
    unsigned i, j, r;
    fprintf(f,"{\"unit\":[%u,%u],\"alpha\":%u,\"l1_before\":84,\"sector\":[3,5,6,9,10,12],\n"
              "\"radicand\":305,\"spectrum\":[[-14,-2],[-22,0],[-22,0],[-22,0],[-6,0],[-14,2]],\n"
              "\"expectation\":{\"ground\":[-14,-2],\"reference\":[-48,0]},\n"
              "\"primitives\":{",UNIT,DEN,ADDR);
    for (i = 0; i < LOOKUP; ++i) {
        const Matrix *u = q->small+i;
        fprintf(f,"%s\"%s\":{\"h\":%u,\"entries\":[",i ? "," : "",p[i].name,u->h);
        for (r = 0; r < 8; ++r) for (j = 0; j < 8; ++j) {
            if (r || j) fputc(',',f);
            four(f,u->e[r][j]);
        }
        fputs("]}",f);
    }
    fputs("},\n\"lookup\":[",f);
    for (i = 0; i < 16; ++i) {
        const unsigned a = bit(i,2), b = bit(i,1);
        unsigned y = (unsigned)l_Molecular_routeWord(a,b,i&1u,0,0,a&b,a|b);
        fprintf(f,"%s%u",i ? "," : "",i ^ (y << 3));
    }
    fputs("],\n\"pauli\":[",f);
    for (j = 0; j < ADDR; ++j) fprintf(f,"%s%u",j ? "," : "",routed(j,0,0));
    fputs("],\n\"H\":",f); matrix(f,q->h);
    fputs(",\n\"shifted\":",f); matrix(f,q->shifted_h);
    fputs(",\n\"unitary\":{\"h\":6,\"xor_blocks\":[",f);
    for (i = 0; i < ADDR; ++i) {
        if (i) fputs(",\n",f);
        matrix(f,q->block[i]);
    }
    fputs("]},\n\"kraus\":{",f);
    branches(f,p+LOOKUP_M); fputc(',',f); branches(f,p+BLOCK_M);
    fputs("}}\n",f);
}

/* Use a new private working directory. ISO C99 has no exclusive create.
 * Probe every expected path before opening the first output for writing. */
static int available(const char *name) {
    FILE *old;
    errno = 0;
    old = fopen(name,"rb");
    if (old) { fclose(old); return 0; }
#if defined(ENOENT)
    return errno == ENOENT;
#else
    return 1;
#endif
}
static int emit(const Circuit *p, const Oracle *q) {
    char names[PROGRAMS+1][64] = {"exact.txt"};
    size_t i;
    for (i = 1; i < COUNT(names); ++i) {
        const int n = snprintf(names[i],sizeof(names[i]),"%s.qasm",p[i-1].name);
        if (n <= 0 || (size_t)n >= sizeof(names[i])) return 0;
    }
    for (i = 0; i < COUNT(names); ++i) if (!available(names[i])) return 0;
    for (i = 0; i < COUNT(names); ++i) {
        FILE *f = fopen(names[i],"wb");
        int ok;
        if (!f) return 0;
        if (i == 0) oracle(f,p,q);
        else kernel(f,p+i-1);
        ok = !ferror(f);
        if (fclose(f) != 0 || !ok) return 0;
    }
    return 1;
}

static int report(void) {
    return printf("{\"programs\":%u,\"static\":5,\"dynamic\":2,\"max_qubits\":%u,"
                  "\"lookup_high_bits\":2,\"lookup_low_bits\":1,\"lookup_rows\":8,"
                  "\"addresses\":%u,\"pauli_rows\":%u,\"kraus_branches\":6,"
                  "\"sector_dimension\":%u,\"logical_dimension\":%u,"
                  "\"valid_word_inputs\":8388608,\"rejected_masks\":63,"
                  "\"outside_sector_witnesses\":10,\"l1_before\":84,"
                  "\"l1_after\":64,\"dual_lower_bound\":64,\"unit\":[3,128]}\n",
                  (unsigned)PROGRAMS,(unsigned)WIRES,(unsigned)ADDR,(unsigned)COUNT(shifted),
                  (unsigned)SECTOR,(unsigned)LOGICAL) >= 0 && fflush(stdout) == 0;
}
int main(int argc, char **argv) {
    Circuit p[PROGRAMS] = {0};
    Oracle q = {0};
    const int show = argc == 2 && !strcmp(argv[1],"--report");
    const int write_files = argc == 2 && !strcmp(argv[1],"--emit");
    if (argc != 1 && !show && !write_files) {
        fputs("usage: molecular_block_cert [--report | --emit]\n",stderr);
        return 2;
    }
    if (!certify(p,&q)) {
        fputs("exact verification failed\n",stderr);
        return 1;
    }
    if (write_files && !emit(p,&q)) {
        fputs("export failed, use an empty writable directory\n",stderr);
        return 1;
    }
    return show && !report() ? 1 : 0;
}
