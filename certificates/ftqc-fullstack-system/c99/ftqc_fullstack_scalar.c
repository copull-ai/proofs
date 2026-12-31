/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified fault-tolerant schedule and syndrome orientation kernels emitted by Lean 4.36.0. */
#include <stdint.h>
#define COPULL_Q_l_FaultTolerant_toggle
#define COPULL_Q_l_FaultTolerant_increasing
#define COPULL_Q_l_FaultTolerant_oriented
#define COPULL_Q_l_FaultTolerant_correction

static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_FaultTolerant_toggle uint8_t l_FaultTolerant_toggle(uint8_t, uint8_t);
COPULL_Q_l_FaultTolerant_increasing uint64_t l_FaultTolerant_increasing(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_FaultTolerant_oriented uint64_t l_FaultTolerant_oriented(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_FaultTolerant_correction uint64_t l_FaultTolerant_correction(uint64_t, uint64_t);
COPULL_Q_l_FaultTolerant_toggle uint8_t l_FaultTolerant_toggle(uint8_t v_a_1_, uint8_t v_b_2_){
_start:
{
if (v_a_1_ == 0)
{
return v_b_2_;
}
else
{
if (v_b_2_ == 0)
{
return v_a_1_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
}
COPULL_Q_l_FaultTolerant_increasing uint64_t l_FaultTolerant_increasing(uint64_t v_a_117_, uint64_t v_b_118_, uint64_t v_count_119_){
_start:
{
uint8_t v___x_120_; 
v___x_120_ = lean_uint64_dec_lt(v_a_117_, v_b_118_);
if (v___x_120_ == 0)
{
uint64_t v___x_121_; 
v___x_121_ = 0ULL;
return v___x_121_;
}
else
{
return v_count_119_;
}
}
}
COPULL_Q_l_FaultTolerant_oriented uint64_t l_FaultTolerant_oriented(uint64_t v_a_130_, uint64_t v_b_131_, uint64_t v_c_132_, uint64_t v_d_133_, uint64_t v_count_134_){
_start:
{
uint8_t v___x_135_; 
v___x_135_ = lean_uint64_dec_lt(v_a_130_, v_b_131_);
if (v___x_135_ == 0)
{
uint8_t v___x_136_; 
v___x_136_ = lean_uint64_dec_lt(v_b_131_, v_a_130_);
if (v___x_136_ == 0)
{
uint64_t v___x_137_; 
v___x_137_ = 0ULL;
return v___x_137_;
}
else
{
uint8_t v___x_138_; 
v___x_138_ = lean_uint64_dec_lt(v_d_133_, v_c_132_);
if (v___x_138_ == 0)
{
uint64_t v___x_139_; 
v___x_139_ = 0ULL;
return v___x_139_;
}
else
{
return v_count_134_;
}
}
}
else
{
uint8_t v___x_140_; 
v___x_140_ = lean_uint64_dec_lt(v_c_132_, v_d_133_);
if (v___x_140_ == 0)
{
uint64_t v___x_141_; 
v___x_141_ = 0ULL;
return v___x_141_;
}
else
{
return v_count_134_;
}
}
}
}
COPULL_Q_l_FaultTolerant_correction uint64_t l_FaultTolerant_correction(uint64_t v_x_154_, uint64_t v_z_155_){
_start:
{
uint8_t v___x_156_; 
v___x_156_ = lean_uint64_dec_lt(v_x_154_, v_z_155_);
if (v___x_156_ == 0)
{
uint8_t v___x_157_; 
v___x_157_ = lean_uint64_dec_lt(v_z_155_, v_x_154_);
if (v___x_157_ == 0)
{
uint64_t v___x_158_; 
v___x_158_ = 4ULL;
return v___x_158_;
}
else
{
uint64_t v___x_159_; 
v___x_159_ = 1ULL;
return v___x_159_;
}
}
else
{
uint64_t v___x_160_; 
v___x_160_ = 3ULL;
return v___x_160_;
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
