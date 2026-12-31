/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified five-word threshold predicate emitted by Lean 4.36.0 for HeightedPlaceMarkThresholdCore. */
#include <stdint.h>
#define COPULL_Q_l_Marked_Measurement_clears

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint8_t lean_uint64_dec_le(uint64_t a, uint64_t b) {
    return (uint8_t)(a <= b);
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) {
    return a - b;
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_Marked_Measurement_clears uint64_t l_Marked_Measurement_clears(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_Marked_Measurement_clears uint64_t l_Marked_Measurement_clears(uint64_t v_n_293_, uint64_t v_d_294_, uint64_t v_r_295_, uint64_t v_h_296_, uint64_t v_q_297_){
_start:
{
uint64_t v___x_298_; uint8_t v___x_299_; 
v___x_298_ = 1ULL;
v___x_299_ = lean_uint64_dec_le(v___x_298_, v_n_293_);
if (v___x_299_ == 0)
{
uint64_t v___x_300_; 
v___x_300_ = 0ULL;
return v___x_300_;
}
else
{
uint64_t v___x_301_; uint8_t v___x_302_; 
v___x_301_ = 2147483647ULL;
v___x_302_ = lean_uint64_dec_le(v_n_293_, v___x_301_);
if (v___x_302_ == 0)
{
uint64_t v___x_303_; 
v___x_303_ = 0ULL;
return v___x_303_;
}
else
{
uint8_t v___x_304_; 
v___x_304_ = lean_uint64_dec_le(v___x_298_, v_d_294_);
if (v___x_304_ == 0)
{
uint64_t v___x_305_; 
v___x_305_ = 0ULL;
return v___x_305_;
}
else
{
uint8_t v___x_306_; 
v___x_306_ = lean_uint64_dec_le(v_d_294_, v___x_301_);
if (v___x_306_ == 0)
{
uint64_t v___x_307_; 
v___x_307_ = 0ULL;
return v___x_307_;
}
else
{
uint8_t v___x_308_; 
v___x_308_ = lean_uint64_dec_le(v_r_295_, v_n_293_);
if (v___x_308_ == 0)
{
uint64_t v___x_309_; 
v___x_309_ = 0ULL;
return v___x_309_;
}
else
{
uint64_t v___x_310_; uint8_t v___x_311_; 
v___x_310_ = 9223372036854775807ULL;
v___x_311_ = lean_uint64_dec_le(v_h_296_, v___x_310_);
if (v___x_311_ == 0)
{
uint64_t v___x_312_; 
v___x_312_ = 0ULL;
return v___x_312_;
}
else
{
uint64_t v_p_313_; uint8_t v___x_314_; 
v_p_313_ = lean_uint64_mul(v_d_294_, v_r_295_);
v___x_314_ = lean_uint64_dec_lt(v_h_296_, v_p_313_);
if (v___x_314_ == 0)
{
uint8_t v___x_315_; 
v___x_315_ = lean_uint64_dec_lt(v_p_313_, v_q_297_);
if (v___x_315_ == 0)
{
uint64_t v_surplus_316_; uint64_t v_t_317_; uint8_t v___x_318_; 
v_surplus_316_ = lean_uint64_sub(v_h_296_, v_p_313_);
v_t_317_ = lean_uint64_add(v_surplus_316_, v_surplus_316_);
v___x_318_ = lean_uint64_dec_lt(v_t_317_, v_p_313_);
if (v___x_318_ == 0)
{
uint64_t v___x_319_; 
v___x_319_ = 0ULL;
return v___x_319_;
}
else
{
uint64_t v___x_320_; uint64_t v___x_321_; uint64_t v___x_322_; uint8_t v___x_323_; 
v___x_320_ = lean_uint64_mul(v_d_294_, v_n_293_);
v___x_321_ = lean_uint64_add(v_t_317_, v___x_320_);
v___x_322_ = lean_uint64_add(v_p_313_, v_p_313_);
v___x_323_ = lean_uint64_dec_lt(v___x_321_, v___x_322_);
if (v___x_323_ == 0)
{
uint64_t v___x_324_; uint8_t v___x_325_; 
v___x_324_ = lean_uint64_add(v_t_317_, v_q_297_);
v___x_325_ = lean_uint64_dec_lt(v___x_324_, v_p_313_);
if (v___x_325_ == 0)
{
uint64_t v___x_326_; 
v___x_326_ = 0ULL;
return v___x_326_;
}
else
{
return v___x_298_;
}
}
else
{
uint64_t v___x_327_; 
v___x_327_ = 0ULL;
return v___x_327_;
}
}
}
else
{
uint64_t v___x_328_; 
v___x_328_ = 0ULL;
return v___x_328_;
}
}
else
{
uint64_t v___x_329_; 
v___x_329_ = 0ULL;
return v___x_329_;
}
}
}
}
}
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
