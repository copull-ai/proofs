/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 */
#include <stdint.h>

/* One scalar function from Lean 4.36.0, with fixed-width operations. */
#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Lattice_plaquetteWord(uint64_t v_i_378_){
_start:
{
uint64_t v___y_380_; uint64_t v___y_381_; uint64_t v___y_382_; uint64_t v___y_383_; uint64_t v___y_384_; uint64_t v___y_385_; uint64_t v___y_437_; uint64_t v___y_438_; uint64_t v___y_439_; uint64_t v___y_440_; uint64_t v___y_441_; uint64_t v___y_449_; uint64_t v___y_450_; uint64_t v___y_451_; uint64_t v___y_452_; uint64_t v___y_463_; uint64_t v___y_464_; uint64_t v___y_465_; uint64_t v___y_476_; uint64_t v___x_485_; uint8_t v___x_486_; 
v___x_485_ = 32ULL;
v___x_486_ = lean_uint64_dec_lt(v_i_378_, v___x_485_);
if (v___x_486_ == 0)
{
uint64_t v___x_487_; 
v___x_487_ = 33554432ULL;
return v___x_487_;
}
else
{
uint64_t v___x_488_; uint8_t v___x_489_; 
v___x_488_ = 16ULL;
v___x_489_ = lean_uint64_dec_lt(v_i_378_, v___x_488_);
if (v___x_489_ == 0)
{
uint64_t v___x_490_; 
v___x_490_ = 1ULL;
v___y_476_ = v___x_490_;
goto v___jp_475_;
}
else
{
uint64_t v___x_491_; 
v___x_491_ = 0ULL;
v___y_476_ = v___x_491_;
goto v___jp_475_;
}
}
v___jp_379_:
{
uint64_t v_neg_386_; uint64_t v_pair_387_; uint64_t v___x_388_; uint64_t v___x_389_; uint64_t v___x_390_; uint64_t v___x_391_; uint64_t v___x_392_; uint64_t v_ac_393_; uint64_t v___x_394_; uint64_t v___x_395_; uint64_t v___x_396_; uint64_t v___x_397_; uint64_t v___x_398_; uint64_t v_bd_399_; uint64_t v_mark_400_; uint64_t v___x_401_; uint64_t v___x_402_; uint64_t v_x_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v___x_406_; uint64_t v_work_407_; uint64_t v___x_408_; uint64_t v___x_409_; uint64_t v___x_410_; uint64_t v_y_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v_undoX_415_; uint64_t v___x_416_; uint64_t v___x_417_; uint64_t v_back_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v_reset_422_; uint64_t v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; 
v_neg_386_ = 18446744073709551615ULL;
v_pair_387_ = 18446744073709551614ULL;
v___x_388_ = lean_uint64_add(v___y_381_, v___y_384_);
v___x_389_ = lean_uint64_mul(v_pair_387_, v___y_381_);
v___x_390_ = lean_uint64_mul(v___x_389_, v___y_384_);
v___x_391_ = lean_uint64_add(v___x_388_, v___x_390_);
v___x_392_ = lean_uint64_mul(v_neg_386_, v___x_391_);
v_ac_393_ = lean_uint64_add(v___y_383_, v___x_392_);
v___x_394_ = lean_uint64_add(v___y_380_, v___y_382_);
v___x_395_ = lean_uint64_mul(v_pair_387_, v___y_380_);
v___x_396_ = lean_uint64_mul(v___x_395_, v___y_382_);
v___x_397_ = lean_uint64_add(v___x_394_, v___x_396_);
v___x_398_ = lean_uint64_mul(v_neg_386_, v___x_397_);
v_bd_399_ = lean_uint64_add(v___y_383_, v___x_398_);
v_mark_400_ = lean_uint64_mul(v_ac_393_, v_bd_399_);
v___x_401_ = lean_uint64_add(v___y_381_, v___y_380_);
v___x_402_ = lean_uint64_mul(v___x_389_, v___y_380_);
v_x_403_ = lean_uint64_add(v___x_401_, v___x_402_);
v___x_404_ = lean_uint64_add(v___y_385_, v_mark_400_);
v___x_405_ = lean_uint64_mul(v_pair_387_, v___y_385_);
v___x_406_ = lean_uint64_mul(v___x_405_, v_mark_400_);
v_work_407_ = lean_uint64_add(v___x_404_, v___x_406_);
v___x_408_ = lean_uint64_add(v_x_403_, v_work_407_);
v___x_409_ = lean_uint64_mul(v_pair_387_, v_x_403_);
v___x_410_ = lean_uint64_mul(v___x_409_, v_work_407_);
v_y_411_ = lean_uint64_add(v___x_408_, v___x_410_);
v___x_412_ = lean_uint64_add(v_y_411_, v_work_407_);
v___x_413_ = lean_uint64_mul(v_pair_387_, v_y_411_);
v___x_414_ = lean_uint64_mul(v___x_413_, v_work_407_);
v_undoX_415_ = lean_uint64_add(v___x_412_, v___x_414_);
v___x_416_ = lean_uint64_add(v___y_381_, v_undoX_415_);
v___x_417_ = lean_uint64_mul(v___x_389_, v_undoX_415_);
v_back_418_ = lean_uint64_add(v___x_416_, v___x_417_);
v___x_419_ = lean_uint64_add(v_work_407_, v_mark_400_);
v___x_420_ = lean_uint64_mul(v_pair_387_, v_work_407_);
v___x_421_ = lean_uint64_mul(v___x_420_, v_mark_400_);
v_reset_422_ = lean_uint64_add(v___x_419_, v___x_421_);
v___x_423_ = 17ULL;
v___x_424_ = lean_uint64_mul(v___x_423_, v_reset_422_);
v___x_425_ = lean_uint64_add(v_x_403_, v___x_424_);
v___x_426_ = lean_uint64_mul(v___x_423_, v___x_425_);
v___x_427_ = lean_uint64_add(v_y_411_, v___x_426_);
v___x_428_ = lean_uint64_mul(v___x_423_, v___x_427_);
v___x_429_ = lean_uint64_add(v___y_381_, v___x_428_);
v___x_430_ = lean_uint64_mul(v___x_423_, v___x_429_);
v___x_431_ = lean_uint64_add(v_back_418_, v___x_430_);
v___x_432_ = lean_uint64_mul(v___x_423_, v___x_431_);
v___x_433_ = lean_uint64_add(v___y_384_, v___x_432_);
v___x_434_ = lean_uint64_mul(v___x_423_, v___x_433_);
v___x_435_ = lean_uint64_add(v___y_382_, v___x_434_);
return v___x_435_;
}
v___jp_436_:
{
uint64_t v___x_442_; uint64_t v___x_443_; uint64_t v___x_444_; uint64_t v___x_445_; uint8_t v___x_446_; 
v___x_442_ = lean_uint64_add(v___y_438_, v___y_441_);
v___x_443_ = lean_uint64_add(v___x_442_, v___y_441_);
v___x_444_ = 1ULL;
v___x_445_ = lean_uint64_add(v___x_443_, v___x_444_);
v___x_446_ = lean_uint64_dec_lt(v_i_378_, v___x_445_);
if (v___x_446_ == 0)
{
v___y_380_ = v___y_437_;
v___y_381_ = v___y_439_;
v___y_382_ = v___y_441_;
v___y_383_ = v___x_444_;
v___y_384_ = v___y_440_;
v___y_385_ = v___x_444_;
goto v___jp_379_;
}
else
{
uint64_t v___x_447_; 
v___x_447_ = 0ULL;
v___y_380_ = v___y_437_;
v___y_381_ = v___y_439_;
v___y_382_ = v___y_441_;
v___y_383_ = v___x_444_;
v___y_384_ = v___y_440_;
v___y_385_ = v___x_447_;
goto v___jp_379_;
}
}
v___jp_448_:
{
uint64_t v___x_453_; uint64_t v___x_454_; uint64_t v___x_455_; uint64_t v_w_456_; uint64_t v___x_457_; uint64_t v___x_458_; uint8_t v___x_459_; 
v___x_453_ = 3ULL;
v___x_454_ = lean_uint64_mul(v___x_453_, v___y_452_);
v___x_455_ = lean_uint64_add(v___y_451_, v___x_454_);
v_w_456_ = lean_uint64_add(v___x_455_, v___y_452_);
v___x_457_ = 2ULL;
v___x_458_ = lean_uint64_add(v_w_456_, v___x_457_);
v___x_459_ = lean_uint64_dec_lt(v_i_378_, v___x_458_);
if (v___x_459_ == 0)
{
uint64_t v___x_460_; 
v___x_460_ = 1ULL;
v___y_437_ = v___y_449_;
v___y_438_ = v_w_456_;
v___y_439_ = v___y_450_;
v___y_440_ = v___y_452_;
v___y_441_ = v___x_460_;
goto v___jp_436_;
}
else
{
uint64_t v___x_461_; 
v___x_461_ = 0ULL;
v___y_437_ = v___y_449_;
v___y_438_ = v_w_456_;
v___y_439_ = v___y_450_;
v___y_440_ = v___y_452_;
v___y_441_ = v___x_461_;
goto v___jp_436_;
}
}
v___jp_462_:
{
uint64_t v___x_466_; uint64_t v___x_467_; uint64_t v___x_468_; uint64_t v_v_469_; uint64_t v___x_470_; uint64_t v___x_471_; uint8_t v___x_472_; 
v___x_466_ = 7ULL;
v___x_467_ = lean_uint64_mul(v___x_466_, v___y_465_);
v___x_468_ = lean_uint64_add(v___y_464_, v___x_467_);
v_v_469_ = lean_uint64_add(v___x_468_, v___y_465_);
v___x_470_ = 4ULL;
v___x_471_ = lean_uint64_add(v_v_469_, v___x_470_);
v___x_472_ = lean_uint64_dec_lt(v_i_378_, v___x_471_);
if (v___x_472_ == 0)
{
uint64_t v___x_473_; 
v___x_473_ = 1ULL;
v___y_449_ = v___y_465_;
v___y_450_ = v___y_463_;
v___y_451_ = v_v_469_;
v___y_452_ = v___x_473_;
goto v___jp_448_;
}
else
{
uint64_t v___x_474_; 
v___x_474_ = 0ULL;
v___y_449_ = v___y_465_;
v___y_450_ = v___y_463_;
v___y_451_ = v_v_469_;
v___y_452_ = v___x_474_;
goto v___jp_448_;
}
}
v___jp_475_:
{
uint64_t v___x_477_; uint64_t v___x_478_; uint64_t v_u_479_; uint64_t v___x_480_; uint64_t v___x_481_; uint8_t v___x_482_; 
v___x_477_ = 15ULL;
v___x_478_ = lean_uint64_mul(v___x_477_, v___y_476_);
v_u_479_ = lean_uint64_add(v___x_478_, v___y_476_);
v___x_480_ = 8ULL;
v___x_481_ = lean_uint64_add(v_u_479_, v___x_480_);
v___x_482_ = lean_uint64_dec_lt(v_i_378_, v___x_481_);
if (v___x_482_ == 0)
{
uint64_t v___x_483_; 
v___x_483_ = 1ULL;
v___y_463_ = v___y_476_;
v___y_464_ = v_u_479_;
v___y_465_ = v___x_483_;
goto v___jp_462_;
}
else
{
uint64_t v___x_484_; 
v___x_484_ = 0ULL;
v___y_463_ = v___y_476_;
v___y_464_ = v_u_479_;
v___y_465_ = v___x_484_;
goto v___jp_462_;
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

/* Each bit represents the eigenvalue (-1)^b. */
static int z(unsigned b) {
    return b == 0u ? 1 : -1;
}

static unsigned majority(unsigned a, unsigned b, unsigned c) {
    return a ^ ((a ^ b) & (a ^ c));
}

static unsigned uniform(unsigned a, unsigned b, unsigned c) {
    return (1u ^ a ^ b) & (1u ^ a ^ c);
}

/* Test whether all nine labels on three sites are differences. Compare
 * eight candidate spin assignments with the closed walks based at zero. */
static unsigned edge(unsigned mask, unsigned i, unsigned j) {
    return (mask >> (3u*i + j)) & 1u;
}

static int potential(unsigned mask) {
    unsigned i, j, spins, exact = 0u, closed = 1u;
    for (spins = 0u; spins < 8u; ++spins) {
        unsigned match = 1u;
        for (i = 0u; i < 3u; ++i)
            for (j = 0u; j < 3u; ++j)
                if (edge(mask, i, j) != (((spins >> i) ^ (spins >> j)) & 1u)) match = 0u;
        exact |= match;
    }
    for (i = 0u; i < 3u; ++i) {
        if (edge(mask, 0u, i) != edge(mask, i, 0u)) closed = 0u;
        for (j = 0u; j < 3u; ++j)
            if ((edge(mask, 0u, i) ^ edge(mask, i, j) ^ edge(mask, j, 0u)) != 0u) closed = 0u;
    }
    return exact == closed ? 0 : 12;
}

/* Here the edges are independent, including all eight broken cycles. */
static int closure(unsigned row) {
    const unsigned x = row & 1u, y = (row >> 1) & 1u;
    const unsigned w = (row >> 2) & 1u, last = row >> 3;
    const int edges = z(x) + z(y) + z(w) + z(last);
    const int compact = 2*z(x) - 2*z(x ^ uniform(x, y, w));
    return (edges == compact) == ((x ^ y ^ w ^ last) == 0u) ? 0 : 13;
}

typedef struct {
    unsigned a, b, c, d, x, y, work;
} Reading;

/* Read the digits by Euclidean division, independently of the threshold
 * decoder. Reject extra digits, nonbinary digits and a changed basis. */
static int read_word(unsigned a, unsigned b, unsigned c, unsigned d,
                     unsigned work, Reading *out) {
    const unsigned address = 16u*a + 8u*b + 4u*c + 2u*d + work;
    uint64_t n = l_Lattice_plaquetteWord(address);
    unsigned i, digit[7];
    if (n >= UINT64_C(33554432)) return 14;
    for (i = 0u; i < 7u; ++i) {
        digit[i] = (unsigned)(n % 17u);
        if (digit[i] > 1u) return 15;
        n /= 17u;
    }
    *out = (Reading){digit[3], digit[2], digit[1], digit[0], digit[5], digit[4], digit[6]};
    if (n != 0u || out->a != a || out->b != b || out->c != c || out->d != d) return 16;
    if (out->work != work) return 17;
    if (out->x != (a ^ b)) return 18;
    if (out->y != ((a ^ b) ^ work ^ uniform(a ^ b, b ^ c, c ^ d))) return 19;
    return 0;
}

static int square(unsigned row, unsigned *spectrum) {
    const unsigned a = row & 1u, b = (row >> 1) & 1u;
    const unsigned c = (row >> 2) & 1u, d = (row >> 3) & 1u;
    const unsigned x = a ^ b, y = b ^ c, t = c ^ d, w = d ^ a;
    const int edges = z(a)*z(b) + z(b)*z(c) + z(c)*z(d) + z(d)*z(a);
    Reading clean, dirty;
    int rc = read_word(a, b, c, d, 0u, &clean);
    if (rc != 0) return rc;
    rc = read_word(a, b, c, d, 1u, &dirty);
    if (rc != 0) return rc;
    if ((x ^ y ^ t ^ w) != 0u) return 1;
    if (edges != 2*z(clean.x) - 2*z(clean.y)) return 2;
    if (edges != 2*z(w) + 2*z(majority(x, y, t))) return 3;
    if (edges == 2*z(dirty.x) - 2*z(dirty.y)) return 20;
    if ((clean.x != clean.y) != (a == c && b == d)) return 21;
    *spectrum |= 1u << (unsigned)(edges + 4);
    return 0;
}

/* The second word consumes both shared spins and the restored work bit. */
static int ladder(unsigned row) {
    const unsigned a = row & 1u, b = (row >> 1) & 1u;
    const unsigned c = (row >> 2) & 1u, d = (row >> 3) & 1u;
    const unsigned e = (row >> 4) & 1u, f = row >> 5;
    const int edges = z(a)*z(b) + z(b)*z(c) + z(c)*z(d) + z(d)*z(a)
                    + z(b)*z(e) + z(e)*z(f) + z(f)*z(a);
    Reading left, right;
    int rc = read_word(a, b, c, d, 0u, &left);
    if (rc != 0) return rc;
    rc = read_word(left.a, left.b, e, f, left.work, &right);
    if (rc != 0) return rc;
    if (right.work != 0u || left.x != right.x) return 22;
    return edges == 3*z(left.x) - 2*z(left.y) - 2*z(right.y) ? 0 : 4;
}

static int counter(unsigned row) {
    const unsigned a = row & 1u, b = (row >> 1) & 1u;
    const unsigned c = (row >> 2) & 1u, d = (row >> 3) & 1u, e = row >> 4;
    const unsigned p = a ^ b ^ c, h = majority(a, b, c);
    const unsigned q = majority(p, d, e);
    if (p + 2u*h != a + b + c) return 5;
    if ((p ^ d ^ e) + 2u*(h + q) != a + b + c + d + e) return 6;
    return 0;
}

static void exchange(unsigned control, unsigned *x, unsigned *y) {
    const unsigned mask = control ? (*x ^ *y) : 0u;
    *x ^= mask;
    *y ^= mask;
}

/* Three pairs of Bell bits and two work bits. The two reads share a target. */
static int singlets(unsigned row) {
    const unsigned x = row & 3u, y = (row >> 2) & 3u, w = (row >> 4) & 3u;
    const unsigned s = (row >> 6) & 1u, t = row >> 7;
    const unsigned a = (x == 3u), b = (y == 3u), c = (w == 3u);
    unsigned left = x, right = w;
    unsigned p = s ^ a ^ b, target = t ^ p ^ c;
    const unsigned low = target;
    target ^= p ^ c;
    if (target != t) return 7;
    exchange(p, &left, &right);
    target ^= (unsigned)(left == 3u);
    if ((s | t) == 0u && (low + 2u*target != a + b + c || target != majority(a,b,c))) return 8;
    target ^= (unsigned)(left == 3u);
    exchange(p, &left, &right);
    p ^= (unsigned)(left == 3u) ^ b;
    if (left != x || right != w || p != s || target != t) return 9;
    return 0;
}

typedef struct { int entry[4][4]; } Matrix;

static Matrix bracket(Matrix a, Matrix b) {
    Matrix c = {{{0}}};
    unsigned i, j, k;
    for (i = 0u; i < 4u; ++i)
        for (j = 0u; j < 4u; ++j)
            for (k = 0u; k < 4u; ++k)
                c.entry[i][j] += a.entry[i][k]*b.entry[k][j] - b.entry[i][k]*a.entry[k][j];
    return c;
}

static int adjoint(void) {
    Matrix x = {{{0}}}, zz = {{{0}}}, first, third;
    unsigned i, j;
    int norm = 0;
    for (i = 0u; i < 4u; ++i) {
        x.entry[i ^ 1u][i] = 1;
        x.entry[i ^ 2u][i] = 1;
        zz.entry[i][i] = z(i & 1u)*z(i >> 1);
    }
    first = bracket(x, zz);
    third = bracket(x, bracket(x, first));
    for (i = 0u; i < 4u; ++i) {
        for (j = 0u; j < 4u; ++j) {
            const int v = first.entry[i][j];
            if (third.entry[i][j] != 16*v) return 10;
            norm += v*v;
        }
    }
    return norm == 32 ? 0 : 11;
}

int main(void) {
    unsigned row, spectrum = 0u;
    for (row = 0u; row < 512u; ++row) {
        int rc = potential(row);
        if (rc != 0) return rc;
        if (row < 16u && (rc = closure(row)) != 0) return rc;
        if (row < 16u && (rc = square(row, &spectrum)) != 0) return rc;
        if (row < 32u && (rc = counter(row)) != 0) return rc;
        if (row < 64u && (rc = ladder(row)) != 0) return rc;
        if (row < 256u && (rc = singlets(row)) != 0) return rc;
        if (row >= 32u && l_Lattice_plaquetteWord(row) != UINT64_C(33554432)) return 23;
    }
    if (spectrum != 0x111u) return 24;
    if (l_Lattice_plaquetteWord(UINT64_MAX) != UINT64_C(33554432)) return 25;
    return adjoint();
}
