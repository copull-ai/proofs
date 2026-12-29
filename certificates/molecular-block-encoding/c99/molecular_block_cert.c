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
static const char *const replay_source[] = {
    "// SPDX-License-Identifier: MIT\n",
    "// Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n",
    "// https://github.com/copull-ai/proofs\n",
    "#include \"kernels.hpp\"\n",
    "#include <cudaq/algorithms/get_state.h>\n",
    "#include <cudaq/algorithms/run.h>\n",
    "#include <cudaq/algorithms/unitary.h>\n",
    "#include <complex>\n",
    "#include <iomanip>\n",
    "#include <iostream>\n",
    "#include <limits>\n",
    "#include <stdexcept>\n",
    "#include <vector>\n",
    "\n",
    "using amplitude = std::complex<double>;\n",
    "\n",
    "static void emit(amplitude a) {\n",
    "    std::cout << a.real() << ' ' << a.imag() << '\\n';\n",
    "}\n",
    "\n",
    "// The trace API uses q[0] as the most significant bit on both axes.\n",
    "template <class Kernel>\n",
    "static void unitary(const char *name, Kernel kernel, std::size_t n) {\n",
    "    auto u = cudaq::contrib::get_unitary_cmat(kernel, 0);\n",
    "    if (u.rows() != n || u.cols() != n) throw std::runtime_error(\"trace size\");\n",
    "    std::cout << \"trace \" << name << ' ' << n << '\\n';\n",
    "    for (std::size_t i = 0; i < n; ++i)\n",
    "        for (std::size_t j = 0; j < n; ++j) emit(u(i, j));\n",
    "}\n",
    "\n",
    "// Raw state tensors on these two targets have q[0] as the low bit.\n",
    "// Require double precision and declare the actual storage for each column.\n",
    "template <class Kernel, class... Args>\n",
    "static void states(const char *name, Kernel kernel, int wires, int count, Args... args) {\n",
    "    const std::size_t n = std::size_t(1) << wires;\n",
    "    std::vector<amplitude> host(n);\n",
    "    for (int j = 0; j < count; ++j) {\n",
    "        auto psi = cudaq::get_state(kernel, j, args...);\n",
    "        const auto tensor = psi.get_tensor();\n",
    "        if (psi.get_num_qubits() != std::size_t(wires) || tensor.get_num_elements() != n ||\n",
    "            psi.get_precision() != cudaq::SimulationState::precision::fp64)\n",
    "            throw std::runtime_error(\"state format\");\n",
    "        const auto device = cudaq::state_helper::getSimulationState(&psi)->isDeviceData();\n",
    "        const auto *v = static_cast<const amplitude *>(tensor.data);\n",
    "        if (device) {\n",
    "            psi.to_host(host.data(), n);\n",
    "            v = host.data();\n",
    "        }\n",
    "        std::cout << \"state \" << name << ' ' << j << ' ' << n << ' ' << device << '\\n';\n",
    "        for (std::size_t i = 0; i < n; ++i) emit(v[i]);\n",
    "    }\n",
    "}\n",
    "\n",
    "template <class Kernel>\n",
    "static void shots(const char *name, Kernel kernel, int col) {\n",
    "    const auto results = cudaq::run(128, kernel, col, 1);\n",
    "    std::cout << \"shots \" << name << ' ' << col << ' ' << results.size() << '\\n';\n",
    "    for (int v : results) std::cout << v << '\\n';\n",
    "}\n",
    "\n",
    "int main() {\n",
    "    std::cout << std::setprecision(std::numeric_limits<double>::max_digits10);\n",
    "    cudaq::set_random_seed(1729);\n",
    "    unitary(\"temporary_and\", ck_temporary_and{}, 8);\n",
    "    unitary(\"toffoli\", ck_toffoli{}, 8);\n",
    "    unitary(\"fredkin\", ck_fredkin{}, 8);\n",
    "    unitary(\"lookup\", ck_lookup{}, 128);\n",
    "    states(\"temporary_and\", ck_temporary_and{}, 3, 8);\n",
    "    states(\"toffoli\", ck_toffoli{}, 3, 8);\n",
    "    states(\"fredkin\", ck_fredkin{}, 3, 8);\n",
    "    states(\"lookup\", ck_lookup{}, 7, 16);\n",
    "    states(\"lookup_feedback\", ck_lookup_feedback{}, 7, 16, 0);\n",
    "    states(\"molecule\", ck_molecule{}, 13, 16);\n",
    "    states(\"molecule_feedback\", ck_molecule_feedback{}, 13, 16, 0);\n",
    "    shots(\"lookup_feedback\", ck_lookup_feedback{}, 7);\n",
    "    shots(\"molecule_feedback\", ck_molecule_feedback{}, 5);\n",
    "    std::cout.flush();\n",
    "    return std::cout ? 0 : 1;\n",
    "}\n",
};
static const char *const reference_source[] = {
    "# SPDX-License-Identifier: MIT\n",
    "# Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n",
    "# https://github.com/copull-ai/proofs\n",
    "\"\"\"Replay the seven programs with a strict absolute error bound.\"\"\"\n",
    "import argparse\n",
    "from decimal import Decimal, localcontext\n",
    "from importlib.metadata import version\n",
    "import json\n",
    "import math\n",
    "from pathlib import Path\n",
    "\n",
    "import cudaq\n",
    "import numpy as np\n",
    "\n",
    "RAW_TOL = 1e-14\n",
    "UNIT_TOL = 1e-15\n",
    "SHOTS = 128\n",
    "SMALL = (\"temporary_and\", \"toffoli\", \"fredkin\")\n",
    "SAMPLES = {\"lookup_feedback\": 7, \"molecule_feedback\": 5}\n",
    "SECTOR = [3, 5, 6, 9, 10, 12]\n",
    "\n",
    "\n",
    "def require(cond, label):\n",
    "    if not cond:\n",
    "        raise ValueError(label)\n",
    "\n",
    "\n",
    "def error(label, actual, expected, limit):\n",
    "    a, b = np.asarray(actual), np.asarray(expected)\n",
    "    require(a.shape == b.shape, f\"{label} shape {a.shape} vs {b.shape}\")\n",
    "    e = float(np.max(np.abs(a - b)))\n",
    "    require(math.isfinite(e) and e < limit, f\"{label} absolute error {e:.17g}\")\n",
    "    return e\n",
    "\n",
    "\n",
    "def primitive(name, record):\n",
    "    # The unrestricted 4-T product has a nontrivial phase for a dirty target.\n",
    "    a = np.zeros((8, 8, 4), dtype=int)\n",
    "    for j in range(8):\n",
    "        ab = (j & 3) == 3\n",
    "        if name == \"fredkin\":\n",
    "            flip = 6 if j & 1 and (j >> 1) in (1, 2) else 0\n",
    "        else:\n",
    "            flip = 4 * ab\n",
    "        dirty = name == \"temporary_and\" and (j & 4) != 0\n",
    "        a[j ^ flip, j, int(dirty) * 2] = -4 if ab and dirty else 4\n",
    "    require(record == {\"h\": 2, \"entries\": a.reshape(-1, 4).tolist()}, name)\n",
    "    return (a[:, :, 0] + 1j * a[:, :, 2]) / 4\n",
    "\n",
    "\n",
    "def model(d):\n",
    "    # Rebuild the unshifted electronic model (including the constant)\n",
    "    # using occupations, independently of the signed Pauli table.\n",
    "    h = np.zeros((16, 16), dtype=int)\n",
    "    for j in range(16):\n",
    "        a, b, c, e = [(j >> i) & 1 for i in range(4)]\n",
    "        h[j, j] = (28 - 52*(a+c) - 18*(b+e) + 20*(a*b+c*e) + 28*(a+b)*(c+e))\n",
    "        if a != b and c != e:\n",
    "            h[j ^ 15, j] = 8\n",
    "    n = np.array([j.bit_count() - 2 for j in range(16)])\n",
    "    shifted = h - np.diag(14*n*n + 20*n)\n",
    "    require(d[\"H\"] == h.tolist() and d[\"shifted\"] == shifted.tolist(), \"H, H'\")\n",
    "    require(d[\"sector\"] == SECTOR and d[\"unit\"] == [3, 128], \"sector or units\")\n",
    "    require(d[\"alpha\"] == 64 and d[\"l1_before\"] == 84, \"normalization\")\n",
    "    roots = [[-14, -2], [-22, 0], [-22, 0], [-22, 0], [-6, 0], [-14, 2]]\n",
    "    require(d[\"radicand\"] == 305 and d[\"spectrum\"] == roots, \"spectrum\")\n",
    "    require(d[\"expectation\"] == {\"ground\": roots[0], \"reference\": [-48, 0]}, \"energy\")\n",
    "\n",
    "    # A Walsh coefficient is an integer 16-by-16 matrix. For arbitrary\n",
    "    # address input j and output k, use coefficient k xor j.\n",
    "    table = [256]*16 + [16]*16 + [64]*16 + [256, 256, 16, 64]\n",
    "    table += [304, 304, 448, 448, 15, 15, 63, 63, 207, 207, 255, 255]\n",
    "    require(d[\"pauli\"] == table, \"address order\")\n",
    "    rows = np.zeros((64, 16, 16), dtype=int)\n",
    "    for j, p in enumerate(table):\n",
    "        x, z = p & 15, (p >> 4) & 15\n",
    "        phase = (-1)**(p >> 8) * 1j**((x & z).bit_count())\n",
    "        for col in range(16):\n",
    "            rows[j, col ^ x, col] = int(phase.real) * (-1)**((z & col).bit_count())\n",
    "    w = np.array([[(-1)**((j & k).bit_count()) for j in range(64)] for k in range(64)])\n",
    "    blocks = (w @ rows.reshape(64, 256)).reshape(64, 16, 16)\n",
    "    require(d[\"unitary\"] == {\"h\": 6, \"xor_blocks\": blocks.tolist()}, \"unitary\")\n",
    "    require(np.array_equal(shifted, blocks[0]), \"top block\")\n",
    "    y = np.zeros((8192, 16), dtype=complex)\n",
    "    y[:1024] = blocks.reshape(1024, 16) / 64\n",
    "    return y, h\n",
    "\n",
    "\n",
    "def reference():\n",
    "    d = json.loads(Path(\"exact.txt\").read_text())\n",
    "    require(set(d[\"primitives\"]) == set(SMALL) and set(d[\"kraus\"]) == set(SAMPLES),\n",
    "            \"programs\")\n",
    "    refs = {name: primitive(name, d[\"primitives\"][name]) for name in SMALL}\n",
    "    table = [0, 0, 0, 1, 0, 1, 1, 1]\n",
    "    dest = [j ^ (8 * table[j % 8]) for j in range(16)]\n",
    "    require(d[\"lookup\"] == dest, \"lookup\")\n",
    "    refs[\"lookup\"] = refs[\"lookup_feedback\"] = np.eye(128, dtype=complex)[:, dest]\n",
    "    y, h = model(d)\n",
    "    refs[\"molecule\"] = refs[\"molecule_feedback\"] = y\n",
    "    weights = {}\n",
    "    for name, count, factor in [(\"lookup_feedback\", 1, [0, 1, 0, -1]),\n",
    "                                (\"molecule_feedback\", 2, [2, 0, 0, 0])]:\n",
    "        branches = [{\"outcome\": i, \"h\": count, \"factor\": factor} for i in range(1 << count)]\n",
    "        require(d[\"kraus\"][name] == branches, name + \" factors\")\n",
    "        weights[name] = math.sqrt(2)/2 if count == 1 else 0.5\n",
    "    return refs, h, weights\n",
    "\n",
    "\n",
};
static const char *const comparison_source[] = {
    "def energy(block):\n",
    "    # Contract with the analytic ground projector on determinants 5 and 10.\n",
    "    # Extended precision is used for this classical contraction.\n",
    "    with localcontext() as ctx:\n",
    "        ctx.prec = 70\n",
    "        r = Decimal(305).sqrt()\n",
    "        target = (-14 - 2*r) / 64\n",
    "\n",
    "        def contract(a):\n",
    "            p, q, b, c = [Decimal.from_float(float(a[i, j]))\n",
    "                          for i, j in [(5, 5), (10, 10), (5, 10), (10, 5)]]\n",
    "            return (p + q + (17*(p-q) - 4*(b+c))/r) / 2\n",
    "\n",
    "        re, im = contract(block.real), contract(block.imag)\n",
    "        diff = complex(re-target, im)\n",
    "        return float(re*3/2), abs(diff), abs(diff*1.5)\n",
    "\n",
    "\n",
    "def metrics(label, value, ref, h, factor, limit):\n",
    "    scores = {\"entries\": error(label, value, factor * ref, limit)}\n",
    "    if ref.shape[0] > 8:\n",
    "        split = 16 if len(ref) == 128 else 1024\n",
    "        scores[\"work\"] = error(label+\" work\", value[split:], ref[split:], limit)\n",
    "    if len(ref) == 8192:\n",
    "        # A QASM molecular projection has the exact, known factor 1/2.\n",
    "        # CUDA-Q returns a collapsed state, with no such factor.\n",
    "        block = value[:16] / factor\n",
    "        scores[\"sector\"] = error(label+\" sector\", block[:, SECTOR], h[:, SECTOR]/64, limit)\n",
    "        actual, norm, ha = energy(block)\n",
    "        scores[\"expectation\"] = error(label+\" expectation\", norm, 0, limit)\n",
    "        scores[\"energy_Eh\"] = error(label+\" energy\", ha, 0, limit)\n",
    "        return scores, actual\n",
    "    return scores, None\n",
    "\n",
    "\n",
    "def compare(label, value, ref, h, factor=1.0):\n",
    "    # First check all unmodified entries, including the branch weights.\n",
    "    raw, raw_ground = metrics(label, value, ref, h, factor, RAW_TOL)\n",
    "    # A second check removes only common norm drift. Use one positive\n",
    "    # scalar for the entire matrix, including all work and address rows.\n",
    "    # No phase fit, per-column adjustment or sector-dependent rescaling.\n",
    "    a = value.astype(np.clongdouble)\n",
    "    rms = np.sqrt(np.sum(a.real**2 + a.imag**2) / a.shape[1])\n",
    "    raw[\"norm\"] = error(label+\" norm\", rms, factor, RAW_TOL)\n",
    "    unit = np.asarray(a / rms, dtype=np.complex128)\n",
    "    scaled, ground = metrics(label, unit, ref, h, 1.0, UNIT_TOL)\n",
    "    print(json.dumps(dict(program=label, expected_rms=factor,\n",
    "                          measured_rms=format(rms, \".17g\"), raw=raw, unit=scaled,\n",
    "                          raw_ground_Eh=raw_ground, unit_ground_Eh=ground)), flush=True)\n",
    "    return max(raw.values()), max(scaled.values())\n",
    "\n",
    "\n",
    "def reorder(trace, ref, name):\n",
    "    n = len(ref)\n",
    "    require(trace.shape == (n, n), name+\" trace dimensions\")\n",
    "    bits = n.bit_length() - 1\n",
    "    rev = [int(format(i, f\"0{bits}b\")[::-1], 2) for i in range(n)]\n",
    "    return trace[np.ix_(rev, rev)][:, :ref.shape[1]]\n",
    "\n",
    "\n",
    "def check_shots(label, results, ref, col):\n",
    "    n = len(ref)\n",
    "    counts = [0] * (2 if n == 128 else 4)\n",
    "    require(len(results) == SHOTS, label+\" shots\")\n",
    "    for result in results:\n",
    "        m, row = divmod(int(result), n)\n",
    "        require(0 <= m < len(counts) and ref[row, col] != 0, label+\" dirty or impossible shot\")\n",
    "        counts[m] += 1\n",
    "    require(min(counts) > 0, label+\" missing outcome\")\n",
    "    return counts\n",
    "\n",
    "\n",
    "def native(path, refs, h, device):\n",
    "    scores, counts = {}, {}\n",
    "    with open(path) as rows:\n",
    "        def header(expected):\n",
    "            require(next(rows).strip() == expected, expected)\n",
    "\n",
    "        def amplitudes(n):\n",
    "            values = np.empty(n, dtype=complex)\n",
    "            for i in range(n):\n",
    "                re, im = next(rows).split()\n",
    "                values[i] = complex(float(re), float(im))\n",
    "            return values\n",
    "\n",
    "        for name in SMALL + (\"lookup\",):\n",
    "            ref = refs[name]\n",
    "            n = len(ref)\n",
    "            header(f\"trace {name} {n}\")\n",
    "            trace = amplitudes(n*n).reshape(n, n)\n",
    "            scores[name+\"_trace\"] = compare(\"cpp trace \"+name, reorder(trace, ref, name), ref, h)\n",
    "        for name, ref in refs.items():\n",
    "            n = len(ref)\n",
    "            value = np.empty_like(ref)\n",
    "            for col in range(ref.shape[1]):\n",
    "                header(f\"state {name} {col} {n} {int(device)}\")\n",
    "                value[:, col] = amplitudes(n)\n",
    "            scores[name] = compare(\"cpp \"+name, value, ref, h)\n",
    "        for name, col in SAMPLES.items():\n",
    "            header(f\"shots {name} {col} {SHOTS}\")\n",
    "            outcomes = [int(next(rows)) for _ in range(SHOTS)]\n",
    "            counts[name] = check_shots(\"cpp \"+name, outcomes, refs[name], col)\n",
    "        require(not rows.read(), \"trailing native output\")\n",
    "    return scores, counts\n",
    "\n",
    "\n",
    "def python_replay(refs, h):\n",
    "    import kernels\n",
    "    scores, counts = {}, {}\n",
    "    cudaq.set_random_seed(1729)\n",
    "    for name, ref in refs.items():\n",
    "        kernel = getattr(kernels, \"ck_\"+name)\n",
    "        if name in SMALL + (\"lookup\",):\n",
    "            trace = np.asarray(cudaq.get_unitary(kernel, 0))\n",
    "            scores[name+\"_trace\"] = compare(\"python trace \"+name, reorder(trace, ref, name), ref, h)\n",
    "        value = np.empty_like(ref)\n",
    "        args = [0] if name in SAMPLES else []\n",
    "        for col in range(ref.shape[1]):\n",
    "            psi = cudaq.get_state(kernel, col, *args)\n",
    "            a = psi.to_numpy()\n",
    "            require(a.shape == (len(ref),) and a.dtype == np.complex128, name+\" fp64 state\")\n",
    "            value[:, col] = a\n",
    "        scores[name] = compare(\"python \"+name, value, ref, h)\n",
    "    for name, col in SAMPLES.items():\n",
    "        kernel = getattr(kernels, \"ck_\"+name)\n",
    "        outcomes = cudaq.run(kernel, col, 1, shots_count=SHOTS)\n",
    "        counts[name] = check_shots(\"python \"+name, outcomes, refs[name], col)\n",
    "    return scores, counts\n",
    "\n",
    "\n",
};
static const char *const qasm_source[] = {
    "def branch(qc, col, outcome):\n",
    "    # Project without rescaling and evolve the actual imported conditional\n",
    "    # bodies. Wire indices in each body are local to that body.\n",
    "    from qiskit.quantum_info import Statevector\n",
    "    size = 1 << qc.num_qubits\n",
    "    psi = Statevector.from_int(col, size)\n",
    "    seen, corrected = {}, set()\n",
    "    for inst in qc.data:\n",
    "        op = inst.operation\n",
    "        wires = [qc.find_bit(q).index for q in inst.qubits]\n",
    "        if op.name == \"measure\":\n",
    "            key, = inst.clbits\n",
    "            require(key == qc.clbits[len(seen)] and key not in seen, \"measurement order\")\n",
    "            bit = (outcome >> len(seen)) & 1\n",
    "            seen[key] = bit\n",
    "            mask = ((np.arange(size) >> wires[0]) & 1) == bit\n",
    "            psi = Statevector(psi.data * mask)\n",
    "        elif op.name == \"if_else\":\n",
    "            key, test = op.condition\n",
    "            require(key in seen and key not in corrected and test and len(op.blocks) == 1,\n",
    "                    \"feedback condition\")\n",
    "            corrected.add(key)\n",
    "            if seen[key]:\n",
    "                psi = psi.evolve(op.blocks[0], qargs=wires)\n",
    "        else:\n",
    "            require(not inst.clbits, \"unexpected classical input\")\n",
    "            psi = psi.evolve(op, qargs=wires)\n",
    "    require(set(qc.clbits) == corrected and qc.global_phase == 0, \"feedback coverage\")\n",
    "    return psi.data\n",
    "\n",
    "\n",
    "def qasm_replay(refs, h, weights):\n",
    "    from qiskit import qasm3\n",
    "    from qiskit.quantum_info import Operator, Statevector\n",
    "    scores = {}\n",
    "    for name, ref in refs.items():\n",
    "        qc = qasm3.load(name+\".qasm\")\n",
    "        n, columns = ref.shape\n",
    "        bits = 1 if name == \"lookup_feedback\" else 2 if name == \"molecule_feedback\" else 0\n",
    "        require(1 << qc.num_qubits == n and qc.num_clbits == bits, name+\" registers\")\n",
    "        if not bits:\n",
    "            if n <= 128:\n",
    "                scores[name+\"_operator\"] = compare(\"qasm operator \"+name, Operator(qc).data[:, :columns], ref, h)\n",
    "            vectors = [Statevector.from_int(i, n).evolve(qc).data for i in range(columns)]\n",
    "            scores[name] = compare(\"qasm \"+name, np.column_stack(vectors), ref, h)\n",
    "        else:\n",
    "            for m in range(1 << bits):\n",
    "                key = f\"{name}_{m}\"\n",
    "                values = np.column_stack([branch(qc, i, m) for i in range(columns)])\n",
    "                scores[key] = compare(\"qasm \"+key, values, ref, h, weights[name])\n",
    "    return scores\n",
    "\n",
    "\n",
    "def main():\n",
    "    parser = argparse.ArgumentParser(description=__doc__)\n",
    "    parser.add_argument(\"--cpp\", metavar=\"FILE\", help=\"native replay output\")\n",
    "    parser.add_argument(\"--backend\", choices=[\"qpp-cpu\", \"nvidia\"], default=\"qpp-cpu\")\n",
    "    args = parser.parse_args()\n",
    "    device = args.backend == \"nvidia\"\n",
    "    versions = {\"cudaq\": version(\"cudaq-core\"), \"numpy\": np.__version__}\n",
    "    require(versions[\"cudaq\"] == \"0.17.0\", \"CUDA-Q version\")\n",
    "    cudaq.set_target(args.backend, **({\"option\": \"fp64\"} if device else {}))\n",
    "    target = cudaq.get_target()\n",
    "    require(target.name == args.backend and target.get_precision() == cudaq.SimulationPrecision.fp64,\n",
    "            \"backend or precision\")\n",
    "    refs, h, weights = reference()\n",
    "    scores, counts = {}, {}\n",
    "    if args.cpp:\n",
    "        scores[\"cpp\"], counts[\"cpp\"] = native(args.cpp, refs, h, device)\n",
    "    if not device:\n",
    "        versions[\"qiskit\"] = version(\"qiskit\")\n",
    "        versions[\"importer\"] = version(\"qiskit-qasm3-import\")\n",
    "        require(versions[\"qiskit\"] == \"2.6.3\", \"Qiskit version\")\n",
    "        scores[\"qiskit\"] = qasm_replay(refs, h, weights)\n",
    "    scores[\"python\"], counts[\"python\"] = python_replay(refs, h)\n",
    "    peaks = {name: {\"raw\": max(x for x, _ in row.values()),\n",
    "                    \"unit\": max(y for _, y in row.values())} for name, row in scores.items()}\n",
    "    print(json.dumps(dict(status=\"PASS\", programs=len(refs), versions=versions,\n",
    "                          target=target.name, precision=\"fp64\", cpp=bool(args.cpp),\n",
    "                          qasm=not device, sector=SECTOR, shots=counts,\n",
    "                          limits=dict(raw=RAW_TOL, unit=UNIT_TOL), peaks=peaks,\n",
    "                          peak_raw=max(row[\"raw\"] for row in peaks.values()),\n",
    "                          peak_unit=max(row[\"unit\"] for row in peaks.values())), sort_keys=True))\n",
    "\n",
    "\n",
    "if __name__ == \"__main__\":\n",
    "    main()\n",
};

enum Language { PYTHON, CPP, QASM };
static const char *const common[] = {
    "exact.txt", "kernels.py", "kernels.hpp", "replay.cpp", "verify.py"
};
static void credit(FILE *f, enum Language l) {
    const char *prefix = l == PYTHON ? "#" : "//";
    fprintf(f,"%s SPDX-License-Identifier: MIT\n"
              "%s Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>\n"
              "%s https://github.com/copull-ai/proofs\n",prefix,prefix,prefix);
}
static void instruction(FILE *f, enum Language l, Gate g, const char *pad) {
    static const char *const spelling[][CCZ] = {
        {"x","z","h","t","t.adj","s","s.adj","x.ctrl","z.ctrl"},
        {"x","z","h","t","t<cudaq::adj>","s","s<cudaq::adj>","x<cudaq::ctrl>","z<cudaq::ctrl>"},
        {"x","z","h","t","tdg","s","sdg","cx","cz"}
    };
    fprintf(f,"%s%s%s",pad,spelling[l][g.op],l == QASM ? " " : "(");
    if (g.op >= CX) fprintf(f,"q[%u], ",g.a);
    fprintf(f,"q[%u]%s\n",g.t,l == QASM ? ";" : l == CPP ? ");" : ")");
}

static void feedback(FILE *f, enum Language l, Gate g, unsigned m, unsigned wires) {
    instruction(f,l,(Gate){H,0,0,g.t},l == QASM ? "" : "    ");
    if (l == QASM) {
        fprintf(f,"m%u = measure q[%u];\nif (m%u) {\n",m,g.t,m);
    } else if (l == PYTHON) {
        fprintf(f,"    m%u = mz(q[%u])\n    if m%u:\n        result += %u\n",m,g.t,m,1u << (wires+m));
    } else {
        fprintf(f,"    auto m%u = mz(q[%u]);\n    if (m%u) {\n        result += %u;\n",m,g.t,m,1u << (wires+m));
    }
    instruction(f,l,(Gate){CZ,g.a,0,g.b},l == QASM ? "    " : "        ");
    instruction(f,l,(Gate){X,0,0,g.t},l == QASM ? "    " : "        ");
    if (l != PYTHON) fputs(l == QASM ? "}\n" : "    }\n",f);
}
static void begin(FILE *f, enum Language l, const Circuit *p) {
    unsigned i;
    const unsigned m = p->measurements;
    if (l == QASM) {
        fprintf(f,"OPENQASM 3.0;\ninclude \"stdgates.inc\";\nqubit[%u] q;\n",p->wires);
        for (i = 0; i < m; ++i) fprintf(f,"bit m%u;\n",i);
    } else if (l == PYTHON) {
        fprintf(f,"\n@cudaq.kernel\ndef ck_%s(col: int%s:\n    q = cudaq.qvector(%u)\n",
                p->name,m ? ", readout: int) -> int" : ")",p->wires);
        for (i = 0; i < p->input; ++i)
            fprintf(f,"    if col & %u:\n        x(q[%u])\n",1u << i,i);
        if (m) fputs("    result = 0\n",f);
    } else {
        fprintf(f,"\nstruct ck_%s {\n  %s operator()(int col%s) __qpu__ {\n    cudaq::qvector q(%u);\n",
                p->name,m ? "int" : "void",m ? ", int readout" : "",p->wires);
        for (i = 0; i < p->input; ++i)
            fprintf(f,"    if (col & %u) x(q[%u]);\n",1u << i,i);
        if (m) fputs("    int result = 0;\n",f);
    }
}
static void kernel(FILE *f, enum Language l, const Circuit *p) {
    const char *pad = l == QASM ? "" : "    ";
    unsigned i, m = 0;
    begin(f,l,p);
    for (i = 0; i < p->count; ++i) {
        Gate g = p->code[i];
        if (g.op >= CCZ && g.op < ERASE) {
            Circuit piece = {0};
            unsigned j;
            expand(&piece,g);
            for (j = 0; j < piece.count; ++j) instruction(f,l,piece.code[j],pad);
        } else if (g.op == ERASE) {
            feedback(f,l,g,m++,p->wires);
        } else instruction(f,l,g,pad);
    }
    if (m && l == PYTHON) {
        fputs("    if readout:\n",f);
        for (i = 0; i < p->wires; ++i)
            fprintf(f,"        if mz(q[%u]):\n            result += %u\n",i,1u << i);
        fputs("    return result\n",f);
    }
    if (m && l == CPP) {
        fputs("    if (readout) {\n",f);
        for (i = 0; i < p->wires; ++i)
            fprintf(f,"        if (mz(q[%u])) result += %u;\n",i,1u << i);
        fputs("    }\n    return result;\n",f);
    }
    if (l == CPP) fputs("  }\n};\n",f);
}
static void kernels(FILE *f, enum Language l, const Circuit *p) {
    unsigned i;
    credit(f,l);
    fputs(l == PYTHON ? "import cudaq\n" :
          "#ifndef COPULL_MOLECULAR_HPP\n#define COPULL_MOLECULAR_HPP\n#include <cudaq.h>\n",f);
    for (i = 0; i < PROGRAMS; ++i) kernel(f,l,p+i);
    if (l == CPP) fputs("#endif\n",f);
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
static void source(FILE *f, const char *const *lines, size_t count) {
    size_t i;
    for (i = 0; i < count; ++i) fputs(lines[i],f);
}
static int emit(const Circuit *p, const Oracle *q) {
    char qasm[PROGRAMS][64];
    size_t i;
    for (i = 0; i < COUNT(common); ++i) if (!available(common[i])) return 0;
    for (i = 0; i < PROGRAMS; ++i) {
        const int n = snprintf(qasm[i],sizeof(qasm[i]),"%s.qasm",p[i].name);
        if (n <= 0 || (size_t)n >= sizeof(qasm[i]) || !available(qasm[i])) return 0;
    }
    for (i = 0; i < COUNT(common)+PROGRAMS; ++i) {
        const char *name = i < COUNT(common) ? common[i] : qasm[i-COUNT(common)];
        FILE *f = fopen(name,"wb");
        int ok;
        if (!f) return 0;
        switch (i) {
            case 0: oracle(f,p,q); break;
            case 1: kernels(f,PYTHON,p); break;
            case 2: kernels(f,CPP,p); break;
            case 3: source(f,replay_source,COUNT(replay_source)); break;
            case 4:
                source(f,reference_source,COUNT(reference_source));
                source(f,comparison_source,COUNT(comparison_source));
                source(f,qasm_source,COUNT(qasm_source));
                break;
            default: credit(f,QASM); kernel(f,QASM,p+(i-COUNT(common))); break;
        }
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
