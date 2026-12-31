/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified saturating 64-bit dot-product update emitted by Lean 4.36.0 for MellinResidueClearanceCore. */
#include <stdint.h>
#define COPULL_Q_l_Mellin_push

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_Mellin_push uint64_t l_Mellin_push(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_Mellin_push uint64_t l_Mellin_push(uint64_t v_s_40_, uint64_t v_a_41_, uint64_t v_b_42_){
_start:
{
uint64_t v___x_43_; uint8_t v___x_44_; 
v___x_43_ = 4294967296ULL;
v___x_44_ = lean_uint64_dec_lt(v_s_40_, v___x_43_);
if (v___x_44_ == 0)
{
return v___x_43_;
}
else
{
uint64_t v___x_45_; uint8_t v___x_46_; 
v___x_45_ = 1ULL;
v___x_46_ = lean_uint64_dec_lt(v_a_41_, v___x_45_);
if (v___x_46_ == 0)
{
uint8_t v___x_47_; 
v___x_47_ = lean_uint64_dec_lt(v_b_42_, v___x_45_);
if (v___x_47_ == 0)
{
uint8_t v___x_48_; 
v___x_48_ = lean_uint64_dec_lt(v_a_41_, v___x_43_);
if (v___x_48_ == 0)
{
return v___x_43_;
}
else
{
uint8_t v___x_49_; 
v___x_49_ = lean_uint64_dec_lt(v_b_42_, v___x_43_);
if (v___x_49_ == 0)
{
return v___x_43_;
}
else
{
uint64_t v___x_50_; uint64_t v_z_51_; uint8_t v___x_52_; 
v___x_50_ = lean_uint64_mul(v_a_41_, v_b_42_);
v_z_51_ = lean_uint64_add(v_s_40_, v___x_50_);
v___x_52_ = lean_uint64_dec_lt(v_z_51_, v___x_43_);
if (v___x_52_ == 0)
{
return v___x_43_;
}
else
{
return v_z_51_;
}
}
}
}
else
{
return v_s_40_;
}
}
else
{
return v_s_40_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
