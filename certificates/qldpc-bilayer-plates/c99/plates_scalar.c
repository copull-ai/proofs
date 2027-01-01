/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified rational-grid squared norm and reversible pulse steps emitted by Lean 4.36.0 for Plates. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_Grid_squared
#define COPULL_Q_l_QldpcCongruentProof_Pulse_step
#define COPULL_Q_l_QldpcCongruentProof_Pulse_bitStep

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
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
COPULL_Q_l_QldpcCongruentProof_Grid_squared uint64_t l_QldpcCongruentProof_Grid_squared(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Pulse_step uint64_t l_QldpcCongruentProof_Pulse_step(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Pulse_bitStep uint64_t l_QldpcCongruentProof_Pulse_bitStep(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Grid_squared uint64_t l_QldpcCongruentProof_Grid_squared(uint64_t v_x_283_, uint64_t v_y_284_, uint64_t v_form_285_){
_start:
{
uint64_t v___x_286_; uint8_t v___x_287_; 
v___x_286_ = 15ULL;
v___x_287_ = lean_uint64_dec_lt(v_x_283_, v___x_286_);
if (v___x_287_ == 0)
{
uint64_t v___x_288_; 
v___x_288_ = 50000000ULL;
return v___x_288_;
}
else
{
uint64_t v___x_289_; uint8_t v___x_290_; 
v___x_289_ = 9ULL;
v___x_290_ = lean_uint64_dec_lt(v_y_284_, v___x_289_);
if (v___x_290_ == 0)
{
uint64_t v___x_291_; 
v___x_291_ = 50000000ULL;
return v___x_291_;
}
else
{
uint64_t v___x_292_; uint8_t v___x_293_; 
v___x_292_ = 1ULL;
v___x_293_ = lean_uint64_dec_lt(v_form_285_, v___x_292_);
if (v___x_293_ == 0)
{
uint64_t v___x_294_; uint64_t v___x_295_; uint64_t v___x_296_; uint64_t v___x_297_; uint64_t v___x_298_; uint64_t v___x_299_; uint64_t v___x_300_; 
v___x_294_ = 251001ULL;
v___x_295_ = lean_uint64_mul(v_x_283_, v_x_283_);
v___x_296_ = lean_uint64_mul(v___x_294_, v___x_295_);
v___x_297_ = 753424ULL;
v___x_298_ = lean_uint64_mul(v_y_284_, v_y_284_);
v___x_299_ = lean_uint64_mul(v___x_297_, v___x_298_);
v___x_300_ = lean_uint64_add(v___x_296_, v___x_299_);
return v___x_300_;
}
else
{
uint64_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; 
v___x_301_ = lean_uint64_mul(v_x_283_, v_x_283_);
v___x_302_ = 3ULL;
v___x_303_ = lean_uint64_mul(v_y_284_, v_y_284_);
v___x_304_ = lean_uint64_mul(v___x_302_, v___x_303_);
v___x_305_ = lean_uint64_add(v___x_301_, v___x_304_);
return v___x_305_;
}
}
}
}
}
COPULL_Q_l_QldpcCongruentProof_Pulse_step uint64_t l_QldpcCongruentProof_Pulse_step(uint64_t v_value_149_, uint64_t v_increment_150_){
_start:
{
uint64_t v___x_151_; uint8_t v___x_152_; 
v___x_151_ = 1ULL;
v___x_152_ = lean_uint64_dec_lt(v_increment_150_, v___x_151_);
if (v___x_152_ == 0)
{
uint64_t v___x_153_; uint64_t v___x_154_; 
v___x_153_ = 18446744073709551615ULL;
v___x_154_ = lean_uint64_sub(v___x_153_, v_value_149_);
return v___x_154_;
}
else
{
return v_value_149_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Pulse_bitStep uint64_t l_QldpcCongruentProof_Pulse_bitStep(uint64_t v_value_161_, uint64_t v_increment_162_){
_start:
{
uint64_t v___x_163_; uint8_t v___x_164_; 
v___x_163_ = 1ULL;
v___x_164_ = lean_uint64_dec_lt(v_increment_162_, v___x_163_);
if (v___x_164_ == 0)
{
uint8_t v___x_165_; 
v___x_165_ = lean_uint64_dec_lt(v_value_161_, v___x_163_);
if (v___x_165_ == 0)
{
uint64_t v___x_166_; 
v___x_166_ = 0ULL;
return v___x_166_;
}
else
{
return v___x_163_;
}
}
else
{
return v_value_161_;
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
