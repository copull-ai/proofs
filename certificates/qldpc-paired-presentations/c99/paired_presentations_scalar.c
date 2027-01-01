/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified four-function symplectic parity kernel emitted by Lean 4.36.0 for PairedPresentations. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_active
#define COPULL_Q_l_QldpcCongruentProof_encode
#define COPULL_Q_l_QldpcCongruentProof_pulse
#define COPULL_Q_l_QldpcCongruentProof_crossed

static inline uint8_t lean_uint64_dec_eq(uint64_t a, uint64_t b) {
    return (uint8_t)(a == b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_QldpcCongruentProof_active uint8_t l_QldpcCongruentProof_active(uint64_t);
COPULL_Q_l_QldpcCongruentProof_encode uint64_t l_QldpcCongruentProof_encode(uint8_t);
COPULL_Q_l_QldpcCongruentProof_pulse uint64_t l_QldpcCongruentProof_pulse(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_crossed uint64_t l_QldpcCongruentProof_crossed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_active uint8_t l_QldpcCongruentProof_active(uint64_t v_x_1_){
_start:
{
uint64_t v___x_2_; uint8_t v___x_3_; 
v___x_2_ = 0ULL;
v___x_3_ = lean_uint64_dec_eq(v_x_1_, v___x_2_);
if (v___x_3_ == 0)
{
uint8_t v___x_4_; 
v___x_4_ = 1;
return v___x_4_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_encode uint64_t l_QldpcCongruentProof_encode(uint8_t v_b_10_){
_start:
{
if (v_b_10_ == 0)
{
uint64_t v___x_11_; 
v___x_11_ = 0ULL;
return v___x_11_;
}
else
{
uint64_t v___x_12_; 
v___x_12_ = 1ULL;
return v___x_12_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_pulse uint64_t l_QldpcCongruentProof_pulse(uint64_t v_s_17_, uint64_t v_a_18_, uint64_t v_b_19_){
_start:
{
uint8_t v___y_21_; uint8_t v___x_24_; uint8_t v___y_26_; uint8_t v___x_28_; 
v___x_24_ = l_QldpcCongruentProof_active(v_s_17_);
v___x_28_ = l_QldpcCongruentProof_active(v_a_18_);
if (v___x_28_ == 0)
{
v___y_26_ = v___x_28_;
goto v___jp_25_;
}
else
{
uint8_t v___x_29_; 
v___x_29_ = l_QldpcCongruentProof_active(v_b_19_);
if (v___x_29_ == 0)
{
v___y_26_ = v___x_29_;
goto v___jp_25_;
}
else
{
v___y_21_ = v___x_24_;
goto v___jp_20_;
}
}
v___jp_20_:
{
if (v___y_21_ == 0)
{
uint64_t v___x_22_; 
v___x_22_ = 1ULL;
return v___x_22_;
}
else
{
uint64_t v___x_23_; 
v___x_23_ = 0ULL;
return v___x_23_;
}
}
v___jp_25_:
{
if (v___x_24_ == 0)
{
uint64_t v___x_27_; 
v___x_27_ = 0ULL;
return v___x_27_;
}
else
{
v___y_21_ = v___y_26_;
goto v___jp_20_;
}
}
}
}
COPULL_Q_l_QldpcCongruentProof_crossed uint64_t l_QldpcCongruentProof_crossed(uint64_t v_s_38_, uint64_t v_ax_39_, uint64_t v_az_40_, uint64_t v_bx_41_, uint64_t v_bz_42_){
_start:
{
uint64_t v___x_43_; uint64_t v___x_44_; 
v___x_43_ = l_QldpcCongruentProof_pulse(v_s_38_, v_ax_39_, v_bz_42_);
v___x_44_ = l_QldpcCongruentProof_pulse(v___x_43_, v_az_40_, v_bx_41_);
return v___x_44_;
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
