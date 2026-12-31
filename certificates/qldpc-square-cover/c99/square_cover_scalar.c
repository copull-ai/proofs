/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified scalar parity and threshold helpers emitted by Lean 4.36.0 for SquareCover. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_toggle
#define COPULL_Q_l_QldpcCongruentProof_bit
#define COPULL_Q_l_QldpcCongruentProof_flag

static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_QldpcCongruentProof_toggle uint8_t l_QldpcCongruentProof_toggle(uint8_t, uint8_t);
COPULL_Q_l_QldpcCongruentProof_bit uint64_t l_QldpcCongruentProof_bit(uint8_t);
COPULL_Q_l_QldpcCongruentProof_flag uint8_t l_QldpcCongruentProof_flag(uint64_t);
COPULL_Q_l_QldpcCongruentProof_toggle uint8_t l_QldpcCongruentProof_toggle(uint8_t v_a_31_, uint8_t v_b_32_){
_start:
{
if (v_a_31_ == 0)
{
return v_b_32_;
}
else
{
if (v_b_32_ == 0)
{
return v_a_31_;
}
else
{
uint8_t v___x_33_; 
v___x_33_ = 0;
return v___x_33_;
}
}
}
}
COPULL_Q_l_QldpcCongruentProof_bit uint64_t l_QldpcCongruentProof_bit(uint8_t v_a_58_){
_start:
{
if (v_a_58_ == 0)
{
uint64_t v___x_59_; 
v___x_59_ = 0ULL;
return v___x_59_;
}
else
{
uint64_t v___x_60_; 
v___x_60_ = 1ULL;
return v___x_60_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_flag uint8_t l_QldpcCongruentProof_flag(uint64_t v_x_65_){
_start:
{
uint64_t v___x_66_; uint8_t v___x_67_; 
v___x_66_ = 1ULL;
v___x_67_ = lean_uint64_dec_lt(v_x_65_, v___x_66_);
if (v___x_67_ == 0)
{
uint8_t v___x_68_; 
v___x_68_ = 1;
return v___x_68_;
}
else
{
uint8_t v___x_69_; 
v___x_69_ = 0;
return v___x_69_;
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
