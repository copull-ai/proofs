/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0 */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* No patent license is granted. */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
#include <stdint.h>
#define COPULL_Q_l_MagicRank_rowStatus

static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b)
{
    return a * b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b)
{
    return (uint8_t)(a < b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_MagicRank_rowStatus uint64_t l_MagicRank_rowStatus(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_MagicRank_rowStatus uint64_t l_MagicRank_rowStatus(uint64_t v_d_1_, uint64_t v_k_2_, uint64_t v_b_3_){
_start:
{
uint64_t v___x_4_; uint8_t v___x_5_; 
v___x_4_ = 65536ULL;
v___x_5_ = lean_uint64_dec_lt(v_d_1_, v___x_4_);
if (v___x_5_ == 0)
{
uint64_t v___x_6_; 
v___x_6_ = 2ULL;
return v___x_6_;
}
else
{
uint8_t v___x_7_; 
v___x_7_ = lean_uint64_dec_lt(v_k_2_, v___x_4_);
if (v___x_7_ == 0)
{
uint64_t v___x_8_; 
v___x_8_ = 2ULL;
return v___x_8_;
}
else
{
uint8_t v___x_9_; 
v___x_9_ = lean_uint64_dec_lt(v_b_3_, v___x_4_);
if (v___x_9_ == 0)
{
uint64_t v___x_10_; 
v___x_10_ = 2ULL;
return v___x_10_;
}
else
{
uint64_t v___x_11_; uint64_t v___x_12_; uint64_t v___x_13_; uint8_t v___x_14_; 
v___x_11_ = lean_uint64_mul(v_k_2_, v_k_2_);
v___x_12_ = lean_uint64_mul(v___x_11_, v_b_3_);
v___x_13_ = lean_uint64_mul(v_d_1_, v_d_1_);
v___x_14_ = lean_uint64_dec_lt(v___x_12_, v___x_13_);
if (v___x_14_ == 0)
{
uint64_t v___x_15_; 
v___x_15_ = 0ULL;
return v___x_15_;
}
else
{
uint64_t v___x_16_; 
v___x_16_ = 1ULL;
return v___x_16_;
}
}
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
