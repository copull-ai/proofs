/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * erdos834_hypergraph_cert.c — Pure Integer ISO C99 Certifier + Unmodified Lean 4.36.0 M5 Kernel Slice
 *
 * Strictly portable ISO C99 (-std=c99 -pedantic-errors -Wall -Wextra -Werror).
 * ZERO floating-point types, ZERO math.h, ZERO external libraries.
 * Language level: ISO C99 only (standard headers, no POSIX). The embedded Lean-generated
 * kernel slice is freestanding: it includes only <limits.h>, <stdbool.h>, <stddef.h>,
 * <stdint.h> and makes no library call.
 *
 * Companion to the zero-axiom Lean 4.36.0 proof (`pure-math/proof/E834.lean`,
 * theorems `CriticalTriples.erdos_834_ii`, `m7_disjoint9_64_iff`, `m7_properTwoEdge64_iff`,
 * and `m7_properThreeEdge64_iff`) for Erdos Problem #834(ii)
 * (`FormalConjectures/ErdosProblems/834.lean`, R. Li arXiv:2512.24850 Appendix A).
 *
 * Independently certifies on the explicit 9-vertex, 22-edge 3-uniform hypergraph H:
 *   1. Pairwise distinctness of all 22 hyperedges and exact 3-uniformity on {0..8}.
 *   2. Minimum vertex degree >= 7 across all 9 vertices.
 *   3. Agreement of the three Lean word functions with independent C99 predicates.
 *      The two-colour predicate covers all 22 x 512 edge-colouring pairs.
 *      The disjointness and three-colour tests use fixed samples.
 *   4. Proper 3-colourability via the exact Lean witness masks (a = 1, b = 30) and non-2-colourability
 *      across all 2^9 = 512 vertex 2-colourings.
 *   5. One fixed proper two-colouring for each of the 22 edge and 9 vertex deletions.
 *
 * Build & Run:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror erdos834_hypergraph_cert.c -o erdos834_hypergraph_cert
 *   ./erdos834_hypergraph_cert
 */

#include <stdint.h>
#include <stdio.h>

#define E834_NV 9u
#define E834_NE 22u
#define EDGE3(i, j, k) ((uint32_t)((1u << ((i) - 1u)) | (1u << ((j) - 1u)) | (1u << ((k) - 1u))))

static const uint32_t E834_EDGES[E834_NE] = {
    EDGE3(1u, 2u, 3u), EDGE3(1u, 2u, 9u), EDGE3(1u, 3u, 8u), EDGE3(1u, 4u, 6u),
    EDGE3(1u, 4u, 8u), EDGE3(1u, 4u, 9u), EDGE3(1u, 5u, 7u), EDGE3(1u, 5u, 8u),
    EDGE3(1u, 5u, 9u), EDGE3(1u, 6u, 7u), EDGE3(2u, 3u, 6u), EDGE3(2u, 3u, 7u),
    EDGE3(2u, 4u, 9u), EDGE3(2u, 5u, 9u), EDGE3(2u, 6u, 7u), EDGE3(3u, 4u, 8u),
    EDGE3(3u, 5u, 8u), EDGE3(3u, 6u, 7u), EDGE3(4u, 6u, 8u), EDGE3(4u, 6u, 9u),
    EDGE3(5u, 7u, 8u), EDGE3(5u, 7u, 9u)
};

static uint32_t popcount9(uint32_t x) {
    uint32_t c = 0u;
    for (uint32_t i = 0u; i < E834_NV; ++i) {
        c += (x >> i) & 1u;
    }
    return c;
}

static int certify_structure_and_degrees(uint32_t *min_deg_out) {
    uint32_t min_deg = E834_NE;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if (E834_EDGES[i] >= (1u << E834_NV) || popcount9(E834_EDGES[i]) != 3u) return 0;
        for (uint32_t j = i + 1u; j < E834_NE; ++j) {
            if (E834_EDGES[i] == E834_EDGES[j]) return 0;
        }
    }
    for (uint32_t v = 0u; v < E834_NV; ++v) {
        uint32_t deg = 0u;
        for (uint32_t i = 0u; i < E834_NE; ++i) {
            if ((E834_EDGES[i] & (1u << v)) != 0u) deg++;
        }
        if (deg < min_deg) min_deg = deg;
    }
    *min_deg_out = min_deg;
    return (min_deg >= 7u) ? 1 : 0;
}

/* ==================== Unmodified Lean 4.36.0 (`lean -c`) Division-Free 64-bit M5 Kernels ==================== */

/* Only the marked function bodies are verbatim compiler output. The handwritten header defines `static inline` primitives
   that a given slice need not use; clang reports those under -Wunused-function. */
#if defined(__clang__)
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wunused-function"
#endif
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
#include "scalar_shim.h"
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef COPULL_SCALAR_INLINE_THRESHOLD
#define COPULL_LOCAL_THRESHOLD COPULL_SCALAR_INLINE_THRESHOLD
#else
#define COPULL_LOCAL_THRESHOLD 64
#endif
#if 95 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_pow2__64 COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_pow2__64 COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_pow2__64 uint64_t l_CriticalTriples_pow2__64(uint64_t v_k_321_);
#if 25 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_u64Bit COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_u64Bit COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_u64Bit uint64_t l_CriticalTriples_u64Bit(uint64_t v_w_367_, uint64_t v_idx_368_);
#if 105 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_inter9__64 COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_inter9__64 COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_inter9__64 uint64_t l_CriticalTriples_inter9__64(uint64_t v_m_386_, uint64_t v_n_387_);
#if 6 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_u64Ne COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_u64Ne COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_u64Ne uint8_t l_CriticalTriples_u64Ne(uint64_t v_a_446_, uint64_t v_b_447_);
#if 10 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_disjoint9__64 COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_disjoint9__64 COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_disjoint9__64 uint64_t l_CriticalTriples_disjoint9__64(uint64_t v_aMask_456_, uint64_t v_bMask_457_);
#if 13 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_properTwoEdge64 COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_properTwoEdge64 COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_properTwoEdge64 uint64_t l_CriticalTriples_properTwoEdge64(uint64_t v_edgeMask_468_, uint64_t v_blueMask_469_);
#if 26 > COPULL_LOCAL_THRESHOLD
#define COPULL_Q_l_CriticalTriples_properThreeEdge64 COPULL_SCALAR_EXPORT_LARGE
#else
#define COPULL_Q_l_CriticalTriples_properThreeEdge64 COPULL_SCALAR_EXPORT_INLINE
#endif
COPULL_Q_l_CriticalTriples_properThreeEdge64 uint64_t l_CriticalTriples_properThreeEdge64(uint64_t v_edgeMask_481_, uint64_t v_aMask_482_, uint64_t v_bMask_483_);
COPULL_Q_l_CriticalTriples_pow2__64 uint64_t l_CriticalTriples_pow2__64(uint64_t v_k_321_){
_start:
{
uint64_t v___y_323_; uint64_t v___y_324_; uint64_t v___y_329_; uint64_t v___y_330_; uint64_t v___y_336_; uint64_t v___y_337_; uint64_t v___y_343_; uint64_t v___y_344_; uint64_t v___y_350_; uint64_t v___y_351_; uint64_t v___x_356_; uint8_t v___x_357_; uint64_t v___y_359_; 
v___x_356_ = 32ULL;
v___x_357_ = lean_uint64_dec_lt(v_k_321_, v___x_356_);
if (v___x_357_ == 0)
{
uint64_t v___x_362_; 
v___x_362_ = lean_uint64_sub(v_k_321_, v___x_356_);
v___y_359_ = v___x_362_;
goto v___jp_358_;
}
else
{
v___y_359_ = v_k_321_;
goto v___jp_358_;
}
v___jp_322_:
{
uint64_t v___x_325_; uint8_t v___x_326_; 
v___x_325_ = 1ULL;
v___x_326_ = lean_uint64_dec_lt(v___y_323_, v___x_325_);
if (v___x_326_ == 0)
{
uint64_t v___x_327_; 
v___x_327_ = lean_uint64_shift_left(v___y_324_, v___x_325_);
return v___x_327_;
}
else
{
return v___y_324_;
}
}
v___jp_328_:
{
uint64_t v___x_331_; uint8_t v___x_332_; 
v___x_331_ = 2ULL;
v___x_332_ = lean_uint64_dec_lt(v___y_329_, v___x_331_);
if (v___x_332_ == 0)
{
uint64_t v___x_333_; uint64_t v___x_334_; 
v___x_333_ = lean_uint64_sub(v___y_329_, v___x_331_);
v___x_334_ = lean_uint64_shift_left(v___y_330_, v___x_331_);
v___y_323_ = v___x_333_;
v___y_324_ = v___x_334_;
goto v___jp_322_;
}
else
{
v___y_323_ = v___y_329_;
v___y_324_ = v___y_330_;
goto v___jp_322_;
}
}
v___jp_335_:
{
uint64_t v___x_338_; uint8_t v___x_339_; 
v___x_338_ = 4ULL;
v___x_339_ = lean_uint64_dec_lt(v___y_336_, v___x_338_);
if (v___x_339_ == 0)
{
uint64_t v___x_340_; uint64_t v___x_341_; 
v___x_340_ = lean_uint64_sub(v___y_336_, v___x_338_);
v___x_341_ = lean_uint64_shift_left(v___y_337_, v___x_338_);
v___y_329_ = v___x_340_;
v___y_330_ = v___x_341_;
goto v___jp_328_;
}
else
{
v___y_329_ = v___y_336_;
v___y_330_ = v___y_337_;
goto v___jp_328_;
}
}
v___jp_342_:
{
uint64_t v___x_345_; uint8_t v___x_346_; 
v___x_345_ = 8ULL;
v___x_346_ = lean_uint64_dec_lt(v___y_343_, v___x_345_);
if (v___x_346_ == 0)
{
uint64_t v___x_347_; uint64_t v___x_348_; 
v___x_347_ = lean_uint64_sub(v___y_343_, v___x_345_);
v___x_348_ = lean_uint64_shift_left(v___y_344_, v___x_345_);
v___y_336_ = v___x_347_;
v___y_337_ = v___x_348_;
goto v___jp_335_;
}
else
{
v___y_336_ = v___y_343_;
v___y_337_ = v___y_344_;
goto v___jp_335_;
}
}
v___jp_349_:
{
uint64_t v___x_352_; uint8_t v___x_353_; 
v___x_352_ = 16ULL;
v___x_353_ = lean_uint64_dec_lt(v___y_350_, v___x_352_);
if (v___x_353_ == 0)
{
uint64_t v___x_354_; uint64_t v___x_355_; 
v___x_354_ = lean_uint64_sub(v___y_350_, v___x_352_);
v___x_355_ = lean_uint64_shift_left(v___y_351_, v___x_352_);
v___y_343_ = v___x_354_;
v___y_344_ = v___x_355_;
goto v___jp_342_;
}
else
{
v___y_343_ = v___y_350_;
v___y_344_ = v___y_351_;
goto v___jp_342_;
}
}
v___jp_358_:
{
if (v___x_357_ == 0)
{
uint64_t v___x_360_; 
v___x_360_ = 4294967296ULL;
v___y_350_ = v___y_359_;
v___y_351_ = v___x_360_;
goto v___jp_349_;
}
else
{
uint64_t v___x_361_; 
v___x_361_ = 1ULL;
v___y_350_ = v___y_359_;
v___y_351_ = v___x_361_;
goto v___jp_349_;
}
}
}
}
COPULL_Q_l_CriticalTriples_u64Bit uint64_t l_CriticalTriples_u64Bit(uint64_t v_w_367_, uint64_t v_idx_368_){
_start:
{
uint64_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 64ULL;
v___x_370_ = lean_uint64_dec_lt(v_idx_368_, v___x_369_);
if (v___x_370_ == 0)
{
uint64_t v___x_371_; 
v___x_371_ = 0ULL;
return v___x_371_;
}
else
{
uint64_t v___x_372_; uint64_t v___x_373_; uint64_t v___x_374_; uint64_t v___x_375_; uint64_t v___x_376_; uint8_t v___x_377_; 
v___x_372_ = 63ULL;
v___x_373_ = lean_uint64_sub(v___x_372_, v_idx_368_);
v___x_374_ = l_CriticalTriples_pow2__64(v___x_373_);
v___x_375_ = lean_uint64_mul(v_w_367_, v___x_374_);
v___x_376_ = 9223372036854775808ULL;
v___x_377_ = lean_uint64_dec_lt(v___x_375_, v___x_376_);
if (v___x_377_ == 0)
{
uint64_t v___x_378_; 
v___x_378_ = 1ULL;
return v___x_378_;
}
else
{
uint64_t v___x_379_; 
v___x_379_ = 0ULL;
return v___x_379_;
}
}
}
}
COPULL_Q_l_CriticalTriples_inter9__64 uint64_t l_CriticalTriples_inter9__64(uint64_t v_m_386_, uint64_t v_n_387_){
_start:
{
uint64_t v___x_388_; uint64_t v___x_389_; uint64_t v___x_390_; uint64_t v___x_391_; uint64_t v___x_392_; uint64_t v___x_393_; uint64_t v___x_394_; uint64_t v___x_395_; uint64_t v___x_396_; uint64_t v___x_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; uint64_t v___x_401_; uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v___x_404_; uint64_t v___x_405_; uint64_t v___x_406_; uint64_t v___x_407_; uint64_t v___x_408_; uint64_t v___x_409_; uint64_t v___x_410_; uint64_t v___x_411_; uint64_t v___x_412_; uint64_t v___x_413_; uint64_t v___x_414_; uint64_t v___x_415_; uint64_t v___x_416_; uint64_t v___x_417_; uint64_t v___x_418_; uint64_t v___x_419_; uint64_t v___x_420_; uint64_t v___x_421_; uint64_t v___x_422_; uint64_t v___x_423_; uint64_t v___x_424_; uint64_t v___x_425_; uint64_t v___x_426_; uint64_t v___x_427_; uint64_t v___x_428_; uint64_t v___x_429_; uint64_t v___x_430_; uint64_t v___x_431_; uint64_t v___x_432_; uint64_t v___x_433_; uint64_t v___x_434_; uint64_t v___x_435_; uint64_t v___x_436_; uint64_t v___x_437_; uint64_t v___x_438_; uint64_t v___x_439_; 
v___x_388_ = 0ULL;
v___x_389_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_388_);
v___x_390_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_388_);
v___x_391_ = lean_uint64_mul(v___x_389_, v___x_390_);
v___x_392_ = 2ULL;
v___x_393_ = 1ULL;
v___x_394_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_393_);
v___x_395_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_393_);
v___x_396_ = lean_uint64_mul(v___x_394_, v___x_395_);
v___x_397_ = lean_uint64_shift_left(v___x_396_, v___x_393_);
v___x_398_ = lean_uint64_add(v___x_391_, v___x_397_);
v___x_399_ = 4ULL;
v___x_400_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_392_);
v___x_401_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_392_);
v___x_402_ = lean_uint64_mul(v___x_400_, v___x_401_);
v___x_403_ = lean_uint64_shift_left(v___x_402_, v___x_392_);
v___x_404_ = lean_uint64_add(v___x_398_, v___x_403_);
v___x_405_ = 8ULL;
v___x_406_ = 3ULL;
v___x_407_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_406_);
v___x_408_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_406_);
v___x_409_ = lean_uint64_mul(v___x_407_, v___x_408_);
v___x_410_ = lean_uint64_shift_left(v___x_409_, v___x_406_);
v___x_411_ = lean_uint64_add(v___x_404_, v___x_410_);
v___x_412_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_399_);
v___x_413_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_399_);
v___x_414_ = lean_uint64_mul(v___x_412_, v___x_413_);
v___x_415_ = lean_uint64_shift_left(v___x_414_, v___x_399_);
v___x_416_ = lean_uint64_add(v___x_411_, v___x_415_);
v___x_417_ = 5ULL;
v___x_418_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_417_);
v___x_419_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_417_);
v___x_420_ = lean_uint64_mul(v___x_418_, v___x_419_);
v___x_421_ = lean_uint64_shift_left(v___x_420_, v___x_417_);
v___x_422_ = lean_uint64_add(v___x_416_, v___x_421_);
v___x_423_ = 6ULL;
v___x_424_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_423_);
v___x_425_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_423_);
v___x_426_ = lean_uint64_mul(v___x_424_, v___x_425_);
v___x_427_ = lean_uint64_shift_left(v___x_426_, v___x_423_);
v___x_428_ = lean_uint64_add(v___x_422_, v___x_427_);
v___x_429_ = 7ULL;
v___x_430_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_429_);
v___x_431_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_429_);
v___x_432_ = lean_uint64_mul(v___x_430_, v___x_431_);
v___x_433_ = lean_uint64_shift_left(v___x_432_, v___x_429_);
v___x_434_ = lean_uint64_add(v___x_428_, v___x_433_);
v___x_435_ = l_CriticalTriples_u64Bit(v_m_386_, v___x_405_);
v___x_436_ = l_CriticalTriples_u64Bit(v_n_387_, v___x_405_);
v___x_437_ = lean_uint64_mul(v___x_435_, v___x_436_);
v___x_438_ = lean_uint64_shift_left(v___x_437_, v___x_405_);
v___x_439_ = lean_uint64_add(v___x_434_, v___x_438_);
return v___x_439_;
}
}
COPULL_Q_l_CriticalTriples_u64Ne uint8_t l_CriticalTriples_u64Ne(uint64_t v_a_446_, uint64_t v_b_447_){
_start:
{
uint8_t v___x_448_; 
v___x_448_ = lean_uint64_dec_lt(v_a_446_, v_b_447_);
if (v___x_448_ == 0)
{
uint8_t v___x_449_; 
v___x_449_ = lean_uint64_dec_lt(v_b_447_, v_a_446_);
return v___x_449_;
}
else
{
return v___x_448_;
}
}
}
COPULL_Q_l_CriticalTriples_disjoint9__64 uint64_t l_CriticalTriples_disjoint9__64(uint64_t v_aMask_456_, uint64_t v_bMask_457_){
_start:
{
uint64_t v___x_458_; uint64_t v___x_459_; uint8_t v___x_460_; 
v___x_458_ = l_CriticalTriples_inter9__64(v_aMask_456_, v_bMask_457_);
v___x_459_ = 0ULL;
v___x_460_ = l_CriticalTriples_u64Ne(v___x_458_, v___x_459_);
if (v___x_460_ == 0)
{
uint64_t v___x_461_; 
v___x_461_ = 1ULL;
return v___x_461_;
}
else
{
return v___x_459_;
}
}
}
COPULL_Q_l_CriticalTriples_properTwoEdge64 uint64_t l_CriticalTriples_properTwoEdge64(uint64_t v_edgeMask_468_, uint64_t v_blueMask_469_){
_start:
{
uint64_t v_c_470_; uint64_t v___x_471_; uint8_t v___x_472_; 
v_c_470_ = l_CriticalTriples_inter9__64(v_edgeMask_468_, v_blueMask_469_);
v___x_471_ = 0ULL;
v___x_472_ = l_CriticalTriples_u64Ne(v_c_470_, v___x_471_);
if (v___x_472_ == 0)
{
return v___x_471_;
}
else
{
uint8_t v___x_473_; 
v___x_473_ = l_CriticalTriples_u64Ne(v_c_470_, v_edgeMask_468_);
if (v___x_473_ == 0)
{
return v___x_471_;
}
else
{
uint64_t v___x_474_; 
v___x_474_ = 1ULL;
return v___x_474_;
}
}
}
}
COPULL_Q_l_CriticalTriples_properThreeEdge64 uint64_t l_CriticalTriples_properThreeEdge64(uint64_t v_edgeMask_481_, uint64_t v_aMask_482_, uint64_t v_bMask_483_){
_start:
{
uint64_t v___x_484_; uint8_t v___x_485_; 
v___x_484_ = l_CriticalTriples_inter9__64(v_edgeMask_481_, v_aMask_482_);
v___x_485_ = l_CriticalTriples_u64Ne(v___x_484_, v_edgeMask_481_);
if (v___x_485_ == 0)
{
uint64_t v___x_486_; 
v___x_486_ = 0ULL;
return v___x_486_;
}
else
{
uint64_t v___x_487_; uint8_t v___x_488_; 
v___x_487_ = l_CriticalTriples_inter9__64(v_edgeMask_481_, v_bMask_483_);
v___x_488_ = l_CriticalTriples_u64Ne(v___x_487_, v_edgeMask_481_);
if (v___x_488_ == 0)
{
uint64_t v___x_489_; 
v___x_489_ = 0ULL;
return v___x_489_;
}
else
{
uint64_t v___x_490_; uint64_t v___x_491_; uint64_t v___x_492_; uint8_t v___x_493_; 
v___x_490_ = lean_uint64_add(v_aMask_482_, v_bMask_483_);
v___x_491_ = l_CriticalTriples_inter9__64(v_edgeMask_481_, v___x_490_);
v___x_492_ = 0ULL;
v___x_493_ = l_CriticalTriples_u64Ne(v___x_491_, v___x_492_);
if (v___x_493_ == 0)
{
return v___x_492_;
}
else
{
uint64_t v___x_494_; 
v___x_494_ = 1ULL;
return v___x_494_;
}
}
}
}
}
#undef COPULL_Q_l_CriticalTriples_pow2__64
#undef COPULL_Q_l_CriticalTriples_u64Bit
#undef COPULL_Q_l_CriticalTriples_inter9__64
#undef COPULL_Q_l_CriticalTriples_u64Ne
#undef COPULL_Q_l_CriticalTriples_disjoint9__64
#undef COPULL_Q_l_CriticalTriples_properTwoEdge64
#undef COPULL_Q_l_CriticalTriples_properThreeEdge64
#undef COPULL_LOCAL_THRESHOLD
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#if defined(__clang__)
#pragma clang diagnostic pop
#endif
/* ==================== Independent C99 Bitwise Oracles & Two-Way Parity ==================== */

static uint64_t oracle_disjoint9(uint32_t a, uint32_t b) {
    return ((a & b & 0x1FFu) == 0u) ? UINT64_C(1) : UINT64_C(0);
}

static uint64_t oracle_proper_two_edge(uint32_t edge, uint32_t blue) {
    uint32_t c = edge & blue;
    return (c != 0u && c != edge) ? UINT64_C(1) : UINT64_C(0);
}

static uint64_t oracle_proper_three_edge(uint32_t edge, uint32_t a, uint32_t b) {
    return ((edge & a) != edge && (edge & b) != edge && (edge & (a | b)) != 0u)
        ? UINT64_C(1) : UINT64_C(0);
}

static int certify_m5_two_way_parity(uint32_t *checks_out) {
    uint32_t checks = 0u;
    for (uint32_t a = 0u; a < 64u; ++a) {
        for (uint32_t b = 0u; b < 64u; ++b) {
            uint32_t a9 = (a << 3u) ^ a;
            uint32_t b9 = (b << 3u) ^ (b << 1u);
            a9 &= 0x1FFu;
            b9 &= 0x1FFu;
            if (l_CriticalTriples_disjoint9__64((uint64_t)a9, (uint64_t)b9) != oracle_disjoint9(a9, b9)) {
                return 0;
            }
            checks++;
        }
    }
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t e = E834_EDGES[i];
        for (uint32_t blue = 0u; blue < (1u << E834_NV); ++blue) {
            uint64_t lean_two = l_CriticalTriples_properTwoEdge64((uint64_t)e, (uint64_t)blue);
            if (lean_two != oracle_proper_two_edge(e, blue)) return 0;
            checks++;
        }
        for (uint32_t a = 0u; a < (1u << E834_NV); a += 17u) {
            uint32_t b = (~a) & 0x155u;
            if (l_CriticalTriples_disjoint9__64((uint64_t)a, (uint64_t)b) != UINT64_C(1)) return 0;
            if (l_CriticalTriples_properThreeEdge64((uint64_t)e, (uint64_t)a, (uint64_t)b) !=
                oracle_proper_three_edge(e, a, b)) {
                return 0;
            }
            checks++;
        }
    }
    *checks_out = checks;
    return 1;
}

static int is_proper_two_sub(uint32_t active_edge_mask, uint32_t blue) {
    if (blue >= (1u << E834_NV)) return 0;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        if ((active_edge_mask & (1u << i)) != 0u) {
            uint32_t e = E834_EDGES[i];
            uint64_t lean_ok = l_CriticalTriples_properTwoEdge64((uint64_t)e, (uint64_t)blue);
            if (lean_ok != oracle_proper_two_edge(e, blue)) return 0;
            if (lean_ok == UINT64_C(0)) return 0;
        }
    }
    return 1;
}

static int certify_no_two_colouring(void) {
    const uint32_t all_edges = (1u << E834_NE) - 1u;
    for (uint32_t blue = 0u; blue < (1u << E834_NV); ++blue) {
        if (is_proper_two_sub(all_edges, blue)) return 0;
    }
    return 1;
}

static int certify_proper_three_witness(uint32_t a, uint32_t b) {
    uint64_t disj;
    if (a >= (1u << E834_NV) || b >= (1u << E834_NV)) return 0;
    disj = l_CriticalTriples_disjoint9__64((uint64_t)a, (uint64_t)b);
    if (disj != oracle_disjoint9(a, b) || disj == UINT64_C(0)) return 0;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t e = E834_EDGES[i];
        uint64_t ok3 = l_CriticalTriples_properThreeEdge64((uint64_t)e, (uint64_t)a, (uint64_t)b);
        if (ok3 != oracle_proper_three_edge(e, a, b) || ok3 == UINT64_C(0)) return 0;
    }
    return 1;
}

/* Bit j is the colour at vertex j+1. The first list follows E834_EDGES.
 * The second follows the vertex numbers, with the omitted bit set to zero. */
static const uint32_t EDGE_BLUE[E834_NE] = {
    31u, 60u, 58u, 59u, 203u, 178u, 91u, 179u, 202u, 30u, 62u,
    94u, 53u, 77u, 29u, 51u, 75u, 27u, 186u, 195u, 218u, 163u
};
static const uint32_t VERTEX_BLUE[E834_NV] = {
    30u, 29u, 27u, 51u, 75u, 27u, 27u, 51u, 53u
};

static int certify_edge_and_vertex_criticality(const uint32_t edge_blue[E834_NE],
                                                const uint32_t vertex_blue[E834_NV]) {
    uint32_t all_edges = (1u << E834_NE) - 1u;
    for (uint32_t i = 0u; i < E834_NE; ++i) {
        uint32_t sub = all_edges & ~(1u << i);
        if (!is_proper_two_sub(sub, edge_blue[i])) return 0;
    }
    for (uint32_t v = 0u; v < E834_NV; ++v) {
        uint32_t sub = 0u;
        for (uint32_t i = 0u; i < E834_NE; ++i) {
            if ((E834_EDGES[i] & (1u << v)) == 0u) sub |= (1u << i);
        }
        if ((vertex_blue[v] & (1u << v)) != 0u) return 0;
        if (!is_proper_two_sub(sub, vertex_blue[v])) return 0;
    }
    return 1;
}

int main(void) {
    uint32_t min_deg = 0u;
    uint32_t parity_checks = 0u;
    printf("=== Pure-Integer ISO C99 Certifier: Erdos Problem #834(ii) 3-Critical Hypergraph ===\n");
    if (!certify_structure_and_degrees(&min_deg)) {
        fprintf(stderr, "FAIL: 3-uniformity, distinctness, or min-degree >= 7 check failed!\n");
        return 1;
    }
    printf("[PASS] Part 1 (3-Uniformity & Minimum Degree): V=9, E=22 distinct triples, min_degree=%u (>= 7).\n",
           min_deg);

    if (!certify_m5_two_way_parity(&parity_checks)) {
        fprintf(stderr, "FAIL: Lean 4.36.0 M5 vs C99 bitwise oracle parity check failed!\n");
        return 1;
    }
    if (!certify_proper_three_witness(1u, 30u)) {
        fprintf(stderr, "FAIL: 3-colouring witness (a=1, b=30) failed!\n");
        return 1;
    }
    if (!certify_no_two_colouring()) {
        fprintf(stderr, "FAIL: hypergraph unexpectedly admits a 2-colouring!\n");
        return 1;
    }
    printf("[PASS] Part 2 (Chromatic Number chi(H) = 3 & M5 Parity): fixed 3-colouring valid; 0 / 512 proper 2-colourings (%u M5-vs-oracle checks).\n",
           parity_checks);

    if (!certify_edge_and_vertex_criticality(EDGE_BLUE, VERTEX_BLUE)) {
        fprintf(stderr, "FAIL: edge- or vertex-criticality failed!\n");
        return 1;
    }
    printf("[PASS] Part 3 (Full Criticality): 22 fixed edge-deletion and 9 fixed vertex-deletion colourings verified.\n");
    return 0;
}
