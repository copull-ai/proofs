/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 * Spin exchange on a ring. Zero indicates agreement on the finite checks.
 */
#include <stdint.h>

typedef uint32_t Word;
typedef uint64_t Wide;

/* The Boolean inputs below are exactly 0 or 1. The three functions
 * implement Exchange.toggle, Exchange.first and Exchange.second. */
#define LEAN_EXPORT static inline
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint8_t l_Exchange_toggle(uint8_t v_x_7_, uint8_t v_y_8_, uint8_t v_a_9_){
_start:
{
uint8_t v___y_11_; uint8_t v___y_15_; 
if (v_x_7_ == 0)
{
v___y_15_ = v_x_7_;
goto v___jp_14_;
}
else
{
if (v_y_8_ == 0)
{
v___y_15_ = v_y_8_;
goto v___jp_14_;
}
else
{
v___y_11_ = v_a_9_;
goto v___jp_10_;
}
}
v___jp_10_:
{
if (v___y_11_ == 0)
{
uint8_t v___x_12_; 
v___x_12_ = 1;
return v___x_12_;
}
else
{
uint8_t v___x_13_; 
v___x_13_ = 0;
return v___x_13_;
}
}
v___jp_14_:
{
if (v_a_9_ == 0)
{
return v_a_9_;
}
else
{
v___y_11_ = v___y_15_;
goto v___jp_10_;
}
}
}
}
LEAN_EXPORT uint8_t l_Exchange_first(uint8_t v_a_24_, uint8_t v_b_25_, uint8_t v_c_26_){
_start:
{
if (v_c_26_ == 0)
{
if (v_a_24_ == 0)
{
goto v___jp_30_;
}
else
{
goto v___jp_27_;
}
}
else
{
if (v_a_24_ == 0)
{
goto v___jp_27_;
}
else
{
goto v___jp_30_;
}
}
v___jp_27_:
{
uint8_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 1;
v___x_29_ = l_Exchange_toggle(v_b_25_, v___x_28_, v_c_26_);
return v___x_29_;
}
v___jp_30_:
{
uint8_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 0;
v___x_32_ = l_Exchange_toggle(v_b_25_, v___x_31_, v_c_26_);
return v___x_32_;
}
}
}
LEAN_EXPORT uint8_t l_Exchange_second(uint8_t v_b_41_, uint8_t v_c_42_, uint8_t v_d_43_){
_start:
{
uint8_t v___y_45_; 
if (v_d_43_ == 0)
{
if (v_b_41_ == 0)
{
goto v___jp_50_;
}
else
{
goto v___jp_48_;
}
}
else
{
if (v_b_41_ == 0)
{
goto v___jp_48_;
}
else
{
goto v___jp_50_;
}
}
v___jp_44_:
{
uint8_t v___x_46_; 
v___x_46_ = l_Exchange_toggle(v_c_42_, v___y_45_, v_d_43_);
if (v_c_42_ == 0)
{
if (v___x_46_ == 0)
{
uint8_t v___x_47_; 
v___x_47_ = 1;
return v___x_47_;
}
else
{
return v_c_42_;
}
}
else
{
return v___x_46_;
}
}
v___jp_48_:
{
uint8_t v___x_49_; 
v___x_49_ = 1;
v___y_45_ = v___x_49_;
goto v___jp_44_;
}
v___jp_50_:
{
uint8_t v___x_51_; 
v___x_51_ = 0;
v___y_45_ = v___x_51_;
goto v___jp_44_;
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

/* Each local phase is measured in units of pi/4. */
static int phase_test(void) {
    Word row;
    for (row = 0u; row < 16u; ++row) {
        const Word a = row & 1u;
        const Word b = row >> 1u & 1u;
        const Word c = row >> 2u & 1u;
        const Word d = row >> 3u;
        const Word p = l_Exchange_first((uint8_t)a, (uint8_t)b, (uint8_t)c);
        const Word q = l_Exchange_second((uint8_t)b, (uint8_t)c, (uint8_t)d);
        if (p != (b ? a : c) || q != (c ? b : (1u - d))) return 1;
        if (d + p + q != 1u + a*b + c*d) return 2;
        if (l_Exchange_toggle((uint8_t)b, (uint8_t)(a ^ c), (uint8_t)p) != c ||
            l_Exchange_toggle((uint8_t)c, (uint8_t)(b ^ d), (uint8_t)(q ^ c ^ 1u)) != d)
            return 3;
        if (c + (c ^ a ^ b) + 2u*a*b != (c ^ a) + (c ^ b) + 4u*a*b*c) return 4;
    }
    return 0;
}

/* Signed products on three sites, with X before Z on every site. */
static Word parity(Wide x) {
    x ^= x >> 32u;
    x ^= x >> 16u;
    x ^= x >> 8u;
    x ^= x >> 4u;
    x ^= x >> 2u;
    return (Word)((x ^ (x >> 1u)) & 1u);
}

static Word product(Word a, Word b) {
    const Word sign = parity((a >> 3u) & b & 7u);
    return a ^ b ^ (sign << 6u);
}

static Word act(Word a, Word basis) {
    const Word sign = parity((a >> 3u) & basis & 7u) ^ (a >> 6u);
    return basis ^ (a & 7u) ^ (sign << 3u);
}

static int product_test(void) {
    Word a, b;
    for (a = 0u; a < 128u; ++a) {
        for (b = 0u; b < 128u; ++b) {
            Word c;
            const Word ab = product(a, b);
            const Word cross = parity(((a & (b >> 3u)) ^ (b & (a >> 3u))) & 7u);
            if ((ab ^ product(b, a)) != (cross << 6u)) return 5;
            for (c = 0u; c < 8u; ++c) {
                if (act(ab, c) != act(a, act(b, c))) return 6;
            }
            for (c = 0u; c < 128u; ++c) {
                if (product(ab, c) != product(a, product(b, c))) return 7;
            }
        }
    }
    return 0;
}

enum { sites = 100, axes = 400, steps = 4240 };
typedef struct { Wide x[2], z[2]; } Label;

static void insert(Label *p, Word site, Word kind) {
    const Word half = site / 64u;
    const Wide mask = UINT64_C(1) << (site % 64u);
    if ((kind & 1u) != 0u) p->x[half] |= mask;
    if ((kind & 2u) != 0u) p->z[half] |= mask;
}

static Word cross(const Label *a, const Label *b) {
    Wide both = (a->x[0] & b->z[0]) ^ (b->x[0] & a->z[0]);
    both ^= (a->x[1] & b->z[1]) ^ (b->x[1] & a->z[1]);
    return parity(both);
}

static Label sum_label(const Label *a, const Label *b) {
    Label c;
    Word i;
    for (i = 0u; i < 2u; ++i) {
        c.x[i] = a->x[i] ^ b->x[i];
        c.z[i] = a->z[i] ^ b->z[i];
    }
    return c;
}

static void ring(Label p[axes]) {
    Word i;
    for (i = 0u; i < sites; ++i) {
        Word k;
        for (k = 0u; k < 3u; ++k) {
            Label *b = &p[4u*i+k];
            insert(b, i, k+1u);
            insert(b, (i+1u) % sites, k+1u);
        }
        insert(&p[4u*i+3u], i, 2u);
    }
}

/* Counts alone do not distinguish a ring from disjoint long cycles. */
static int topology(const Label p[axes]) {
    Word i, j;
    for (i = 0u; i < axes; ++i) {
        const Word vertex = i / 4u;
        const Word axis = i % 4u;
        for (j = 0u; j < 128u; ++j) {
            const Word half = j / 64u;
            const Word bit = j % 64u;
            const Wide x = (p[i].x[half] >> bit) & 1u;
            const Wide z = (p[i].z[half] >> bit) & 1u;
            const Word incoming = j == 0u ? sites - 1u : j - 1u;
            Word expected = 0u;
            if (axis == 3u && j == vertex) expected = 2u;
            if (axis < 3u && j < sites && (j == vertex || incoming == vertex))
                expected = axis + 1u;
            if (x + 2u*z != expected) return 0;
        }
    }
    return 1;
}

/* Ordered paths. Only a nonzero prefix can contribute. */
static int nested_test(void) {
    static Label p[axes];
    Word i, j;
    Wide second = 0u, third = 0u, fourth = 0u;
    ring(p);
    if (!topology(p)) return 18;
    for (i = 0u; i < axes; ++i) {
        for (j = 0u; j < axes; ++j) {
            Word k;
            const Label s = sum_label(&p[i], &p[j]);
            if (cross(&p[i], &p[j]) == 0u) continue;
            ++second;
            for (k = 0u; k < axes; ++k) {
                const Word hit = cross(&s, &p[k]);
                if (hit != (cross(&p[i], &p[k]) ^ cross(&p[j], &p[k]))) return 8;
                if (hit != 0u) {
                    const Label t = sum_label(&s, &p[k]);
                    Word m;
                    ++third;
                    for (m = 0u; m < axes; ++m) fourth += cross(&t, &p[m]);
                }
            }
        }
    }
    if (second != 2000u || third != 18400u || fourth != 156800u) return 9;
    return 0;
}

/* Exact products of two 64-bit unsigned integers. */
typedef struct { Wide high, low; } Pair;

static Pair long_product(Wide a, Wide b) {
    const Wide lo = UINT64_C(0xffffffff);
    const Wide p = (a & lo)*(b & lo);
    const Wide q = (a >> 32u)*(b & lo);
    const Wide r = (b >> 32u)*(a & lo);
    const Wide s = (b >> 32u)*(a >> 32u);
    const Wide carry = (p >> 32u) + (q & lo) + (r & lo);
    Pair y;
    y.low = (carry << 32u) | (p & lo);
    y.high = s + (q >> 32u) + (r >> 32u) + (carry >> 32u);
    return y;
}

static int below(Pair x, Pair y) {
    return x.high < y.high || (x.high == y.high && x.low < y.low);
}

/* For 60 <= exponent <= 70 and t <= 10^15 the result fits in 120 bits. */
static Pair raised(Wide t, Word exponent) {
    Pair y = {0u, 0u};
    if (exponent < 60u || exponent > 70u) return y;
    if (exponent >= 64u) {
        y.high = t << (exponent & 63u);
    } else {
        const Word carry = (64u - exponent) & 63u;
        y.low = t << exponent;
        y.high = t >> carry;
    }
    return y;
}

/* Given positive binary64 input bits, check ceil(input * 10^18 / steps). */
static int rounded(Wide bits, Wide ceiling) {
    const Word field = (Word)(bits >> 52u);
    const Wide unit = UINT64_C(1) << 52u;
    const Wide mantissa = unit | (bits & (unit - 1u));
    const Pair value = long_product(mantissa, UINT64_C(1000000000000000000));
    const Word shift = 1075u - field;
    if (field < 1005u || field > 1015u) return 0;
    if (!ceiling || ceiling > UINT64_C(1000000000000000)/steps) return 0;
    return below(raised((ceiling-1u)*steps, shift), value) &&
           !below(raised(ceiling*steps, shift), value);
}

static int error_test(void) {
    static const Wide formula[2] = {
        UINT64_C(0x3f48a1e753c84415), UINT64_C(0x3f48a1e753c84430)
    };
    static const Wide onsite = UINT64_C(0x3f0710ae89568318);
    static const Wide local[2] = {
        UINT64_C(0x3f163ff5f5982394), UINT64_C(0x3f10b1045d9be549)
    };
    static const Wide bond[2] = {UINT64_C(20018025877),UINT64_C(15017197146)};
    static const Wide cap[2] = {UINT64_C(880592028022880),UINT64_C(859388514203440)};
    const Wide a = UINT64_C(177292993108);
    const Wide b = UINT64_C(10375780077);
    Word i;
    for (i = 0u; i < 2u; ++i) {
        if (!rounded(formula[i], a) || !rounded(onsite, b)) return 10;
        if (!rounded(local[i], bond[i])) return 11;
        if (rounded(local[i], bond[i]-1u) || rounded(local[i], bond[i]+1u)) return 12;
        if ((a + b + bond[i])*steps != cap[i] || cap[i] > UINT64_C(1000000000000000)) return 13;
    }
    return 0;
}

/* Per-wire depths. A two-wire gate synchronizes both clocks. */
typedef struct { Word count, depth[4]; } Clocks;

static void synchronize(Clocks *p, Word x, Word y) {
    const Word a = p->depth[x], b = p->depth[y];
    p->depth[x] = p->depth[y] = a < b ? b : a;
}

static void advance(Clocks *p, Word q, Word t) {
    p->depth[q] += t;
    p->count += t;
}

static void compute(Clocks *p, Word a, Word b, Word q, Word undo) {
    synchronize(p, q, a);
    synchronize(p, q, b);
    if (!undo) {
        advance(p, a, 1u);
        advance(p, b, 1u);
        advance(p, q, 1u);
    }
    synchronize(p, a, q);
    synchronize(p, b, q);
    advance(p, q, 1u);
    synchronize(p, b, q);
    synchronize(p, a, q);
    if (undo) {
        advance(p, a, 1u);
        advance(p, b, 1u);
        advance(p, q, 1u);
    }
    synchronize(p, q, b);
    synchronize(p, q, a);
}

static void first_phase(Clocks *p, Word w, Word paired) {
    synchronize(p, 0u, 1u);
    if (paired) {
        synchronize(p, 2u, 3u);
        synchronize(p, 2u, 0u);
        compute(p, 1u, 0u, 2u, 0u);
        advance(p, 2u, w);
        advance(p, 3u, w);
        compute(p, 1u, 0u, 2u, 1u);
        synchronize(p, 2u, 0u);
    } else {
        compute(p, 0u, 1u, 2u, 0u);
        advance(p, 2u, w);
        compute(p, 0u, 1u, 2u, 1u);
    }
}

static void last_phase(Clocks *p, Word w) {
    synchronize(p, 3u, 1u);
    compute(p, 2u, 1u, 3u, 0u);
    synchronize(p, 2u, 3u);
    advance(p, 3u, w);
    synchronize(p, 2u, 3u);
    compute(p, 2u, 1u, 3u, 1u);
    synchronize(p, 3u, 1u);
    synchronize(p, 2u, 3u);
}

static int bond_clock(Word w, Word paired, Word *count, Word *depth) {
    Word d = 0u, i;
    Clocks p = {0u, {0u, 0u, 0u, 0u}};
    first_phase(&p, w, paired);
    if (paired) last_phase(&p, w);
    synchronize(&p, 0u, 1u);
    for (i = 0u; i < 4u; ++i) if (p.depth[i] > d) d = p.depth[i];
    if (p.count != (paired ? 3u*w + 16u : w + 8u)) return 0;
    if (d != (paired ? 2u*(w + 4u) : w + 4u)) return 0;
    *count += p.count * (paired ? 25u : 50u);
    *depth += d;
    return 1;
}

static int fields(Word *count, Word *depth) {
    static const Word hist[3][17] = {
        {0,0,0,0,0,5,4,6,28,5,41,1,8,0,0,1,1},
        {0,0,0,1,2,6,3,0,23,5,47,1,12,0,0,0,0},
        {1,0,2,1,3,3,8,13,18,6,37,0,8,0,0,0,0}
    };
    static const Word field_count[3] = {10608u,10613u,10537u};
    static const Word field_depth[3] = {113u,109u,109u};
    Word i;
    for (i = 0u; i < 3u; ++i) {
        Word q = 0u, t = 0u, d = 0u, j;
        for (j = 0u; j < 17u; ++j) {
            q += hist[i][j];
            t += (j + 97u)*hist[i][j];
            if (hist[i][j]) d = j + 97u;
        }
        if (q != sites || t != field_count[i] || d != field_depth[i]) return 0;
        *count += 2u*t;
        *depth += 2u*d;
    }
    return 1;
}

static int resources(Word paired) {
    static const Word words[19] = {
         107,107,105,104,109,109,109,104,107,105,107,104,109,109,109,104,105,107,107
    };
    const Word total = paired ? 946117840u : 731255840u;
    const Word layers = paired ? 20640320u : 11723600u;
    Word i, count = 0u, depth = 0u;
    if (!fields(&count, &depth)) return 14;
    for (i = 0u; i < 19u; ++i) {
        if (words[i] != words[18u-i] || words[i] > 128u) return 15;
        if (!bond_clock(words[i], paired, &count, &depth)) return 16;
    }
    if (count*steps != total || depth*steps != layers) return 17;
    return 0;
}

int main(void) {
    int code = phase_test();
    if (!code) code = product_test();
    if (!code) code = nested_test();
    if (!code) code = error_test();
    if (!code) code = resources(1u);
    if (!code) code = resources(0u);
    return code;
}
