/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified ribbon cost and saturating acceptance helpers emitted by Lean 4.36.0 for Ribbon. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_Ribbon_reverseCost
#define COPULL_Q_l_QldpcCongruentProof_Ribbon_accept
#define COPULL_Q_l_QldpcCongruentProof_Ribbon_select

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_QldpcCongruentProof_Ribbon_reverseCost uint64_t l_QldpcCongruentProof_Ribbon_reverseCost(uint64_t);
COPULL_Q_l_QldpcCongruentProof_Ribbon_accept uint64_t l_QldpcCongruentProof_Ribbon_accept(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Ribbon_select uint64_t l_QldpcCongruentProof_Ribbon_select(uint8_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Ribbon_reverseCost uint64_t l_QldpcCongruentProof_Ribbon_reverseCost(uint64_t v_x_80_){
_start:
{
uint64_t v___x_81_; uint8_t v___x_82_; 
v___x_81_ = 1ULL;
v___x_82_ = lean_uint64_dec_lt(v_x_80_, v___x_81_);
if (v___x_82_ == 0)
{
uint64_t v___x_83_; uint8_t v___x_84_; 
v___x_83_ = 2ULL;
v___x_84_ = lean_uint64_dec_lt(v_x_80_, v___x_83_);
if (v___x_84_ == 0)
{
uint64_t v___x_85_; 
v___x_85_ = 0ULL;
return v___x_85_;
}
else
{
return v___x_81_;
}
}
else
{
uint64_t v___x_86_; 
v___x_86_ = 2ULL;
return v___x_86_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Ribbon_accept uint64_t l_QldpcCongruentProof_Ribbon_accept(uint64_t v_state_91_, uint64_t v_x_92_){
_start:
{
uint64_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 80ULL;
v___x_94_ = lean_uint64_dec_lt(v_state_91_, v___x_93_);
if (v___x_94_ == 0)
{
return v___x_93_;
}
else
{
uint64_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 1ULL;
v___x_96_ = lean_uint64_dec_lt(v_x_92_, v___x_95_);
if (v___x_96_ == 0)
{
uint64_t v___x_97_; uint8_t v___x_98_; 
v___x_97_ = 2ULL;
v___x_98_ = lean_uint64_dec_lt(v_x_92_, v___x_97_);
if (v___x_98_ == 0)
{
uint64_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 79ULL;
v___x_100_ = lean_uint64_dec_lt(v_state_91_, v___x_99_);
if (v___x_100_ == 0)
{
return v___x_93_;
}
else
{
uint64_t v___x_101_; 
v___x_101_ = lean_uint64_add(v_state_91_, v___x_97_);
return v___x_101_;
}
}
else
{
uint64_t v___x_102_; 
v___x_102_ = lean_uint64_add(v_state_91_, v___x_95_);
return v___x_102_;
}
}
else
{
return v_state_91_;
}
}
}
}
COPULL_Q_l_QldpcCongruentProof_Ribbon_select uint64_t l_QldpcCongruentProof_Ribbon_select(uint8_t v_s_109_, uint64_t v_x_110_){
_start:
{
if (v_s_109_ == 0)
{
uint64_t v___x_111_; 
v___x_111_ = l_QldpcCongruentProof_Ribbon_reverseCost(v_x_110_);
return v___x_111_;
}
else
{
return v_x_110_;
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
