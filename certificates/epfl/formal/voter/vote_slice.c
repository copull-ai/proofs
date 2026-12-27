/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Lean 4.36.0 proofs at https://github.com/copull-ai/proofs */
/* Fixed scalar checks with the required integer operations. */
#include <stdint.h>
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
static inline uint8_t l_Vote_sense(uint64_t v_x_296_);
static inline uint8_t l_Vote_maj(uint8_t v_a_7_, uint8_t v_b_8_, uint8_t v_c_9_);
static inline uint64_t l_Vote_drive(uint8_t v_b_305_);
static inline uint64_t l_Vote_gate(uint64_t v_x_312_, uint64_t v_y_313_, uint64_t v_z_314_);
static inline uint8_t l_Vote_sense(uint64_t v_x_296_){
_start:
{
uint64_t v___x_297_; uint8_t v___x_298_; 
v___x_297_ = 1ULL;
v___x_298_ = lean_uint64_dec_lt(v_x_296_, v___x_297_);
if (v___x_298_ == 0)
{
uint8_t v___x_299_; 
v___x_299_ = 1;
return v___x_299_;
}
else
{
uint8_t v___x_300_; 
v___x_300_ = 0;
return v___x_300_;
}
}
}
static inline uint8_t l_Vote_maj(uint8_t v_a_7_, uint8_t v_b_8_, uint8_t v_c_9_){
_start:
{
if (v_a_7_ == 0)
{
goto v___jp_10_;
}
else
{
if (v_b_8_ == 0)
{
goto v___jp_10_;
}
else
{
return v_b_8_;
}
}
v___jp_10_:
{
if (v_a_7_ == 0)
{
if (v_b_8_ == 0)
{
return v_b_8_;
}
else
{
return v_c_9_;
}
}
else
{
if (v_c_9_ == 0)
{
if (v_b_8_ == 0)
{
return v_b_8_;
}
else
{
return v_c_9_;
}
}
else
{
return v_c_9_;
}
}
}
}
}
static inline uint64_t l_Vote_drive(uint8_t v_b_305_){
_start:
{
if (v_b_305_ == 0)
{
uint64_t v___x_306_; 
v___x_306_ = 0ULL;
return v___x_306_;
}
else
{
uint64_t v___x_307_; 
v___x_307_ = 1ULL;
return v___x_307_;
}
}
}
static inline uint64_t l_Vote_gate(uint64_t v_x_312_, uint64_t v_y_313_, uint64_t v_z_314_){
_start:
{
uint8_t v___x_315_; uint8_t v___x_316_; uint8_t v___x_317_; uint8_t v___x_318_; uint64_t v___x_319_; 
v___x_315_ = l_Vote_sense(v_x_312_);
v___x_316_ = l_Vote_sense(v_y_313_);
v___x_317_ = l_Vote_sense(v_z_314_);
v___x_318_ = l_Vote_maj(v___x_315_, v___x_316_, v___x_317_);
v___x_319_ = l_Vote_drive(v___x_318_);
return v___x_319_;
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
