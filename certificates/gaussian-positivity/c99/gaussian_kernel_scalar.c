/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* The adapter supplies the four required unsigned operations.
 * Compile this file together with gaussian_kernel_cert.c. */
#include <stdint.h>
#define COPULL_Q_l_GaussianKernel_observe

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) {
    return a - b;
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
COPULL_Q_l_GaussianKernel_observe uint64_t l_GaussianKernel_observe(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_GaussianKernel_observe uint64_t l_GaussianKernel_observe(uint64_t v_s_446_, uint64_t v_w_447_, uint64_t v_a_448_, uint64_t v_b_449_){
_start:
{
uint64_t v___y_451_; uint8_t v___x_464_; 
v___x_464_ = lean_uint64_dec_lt(v_a_448_, v_b_449_);
if (v___x_464_ == 0)
{
uint64_t v___x_465_; 
v___x_465_ = lean_uint64_sub(v_a_448_, v_b_449_);
v___y_451_ = v___x_465_;
goto v___jp_450_;
}
else
{
uint64_t v___x_466_; 
v___x_466_ = lean_uint64_sub(v_b_449_, v_a_448_);
v___y_451_ = v___x_466_;
goto v___jp_450_;
}
v___jp_450_:
{
uint64_t v___x_452_; uint8_t v___x_453_; 
v___x_452_ = 4294967296ULL;
v___x_453_ = lean_uint64_dec_lt(v_s_446_, v___x_452_);
if (v___x_453_ == 0)
{
return v___x_452_;
}
else
{
uint64_t v___x_454_; uint8_t v___x_455_; 
v___x_454_ = 1ULL;
v___x_455_ = lean_uint64_dec_lt(v___y_451_, v___x_454_);
if (v___x_455_ == 0)
{
uint8_t v___x_456_; 
v___x_456_ = lean_uint64_dec_lt(v_w_447_, v___x_452_);
if (v___x_456_ == 0)
{
return v___x_452_;
}
else
{
uint64_t v___x_457_; uint8_t v___x_458_; 
v___x_457_ = 65536ULL;
v___x_458_ = lean_uint64_dec_lt(v___y_451_, v___x_457_);
if (v___x_458_ == 0)
{
return v___x_452_;
}
else
{
uint64_t v___x_459_; uint64_t v___x_460_; uint64_t v___x_461_; uint64_t v_z_462_; uint8_t v___x_463_; 
v___x_459_ = lean_uint64_add(v_w_447_, v___x_454_);
v___x_460_ = lean_uint64_mul(v___y_451_, v___y_451_);
v___x_461_ = lean_uint64_mul(v___x_459_, v___x_460_);
v_z_462_ = lean_uint64_add(v_s_446_, v___x_461_);
v___x_463_ = lean_uint64_dec_lt(v_z_462_, v___x_452_);
if (v___x_463_ == 0)
{
return v___x_452_;
}
else
{
return v_z_462_;
}
}
}
}
else
{
return v_s_446_;
}
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
