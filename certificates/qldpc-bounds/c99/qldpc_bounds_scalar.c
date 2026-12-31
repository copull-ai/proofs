/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified scalar step function emitted by Lean 4.36.0 for QldpcWeightFourAndBptBounds. */
#include <stdint.h>
#define COPULL_Q_l_QuantumBounds_wordStep

static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) {
    return a - b;
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_QuantumBounds_wordStep uint64_t l_QuantumBounds_wordStep(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QuantumBounds_wordStep uint64_t l_QuantumBounds_wordStep(uint64_t v_s_102_, uint64_t v_a_103_, uint64_t v_b_104_, uint64_t v_z_105_){
_start:
{
uint8_t v___x_106_; 
v___x_106_ = lean_uint64_dec_lt(v_a_103_, v_b_104_);
if (v___x_106_ == 0)
{
uint8_t v___x_107_; 
v___x_107_ = lean_uint64_dec_lt(v_b_104_, v_a_103_);
if (v___x_107_ == 0)
{
return v_s_102_;
}
else
{
uint64_t v___x_108_; uint64_t v___x_109_; 
v___x_108_ = 18446744073709551615ULL;
v___x_109_ = lean_uint64_sub(v___x_108_, v_z_105_);
return v___x_109_;
}
}
else
{
uint64_t v___x_110_; 
v___x_110_ = 0ULL;
return v___x_110_;
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
