/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 * Scalar output from Lean 4.36.0. Only the preamble is supplied here.
 */
#include <stdint.h>
#define LEAN_EXPORT
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b)
{
    return (uint8_t)(a < b);
}

/* The emitter places an unreferenced entry label on every function. */
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Three_step(uint64_t v_prior_90_, uint64_t v_n_91_, uint64_t v_d_92_, uint64_t v_flag_93_){
_start:
{
uint64_t v___y_95_; uint64_t v___x_97_; uint8_t v___x_98_; 
v___x_97_ = 9ULL;
v___x_98_ = lean_uint64_dec_lt(v_n_91_, v___x_97_);
if (v___x_98_ == 0)
{
uint64_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 5ULL;
v___x_100_ = lean_uint64_dec_lt(v_d_92_, v___x_99_);
if (v___x_100_ == 0)
{
uint64_t v___x_101_; 
v___x_101_ = 179ULL;
v___y_95_ = v___x_101_;
goto v___jp_94_;
}
else
{
uint64_t v___x_102_; uint8_t v___x_103_; 
v___x_102_ = 1ULL;
v___x_103_ = lean_uint64_dec_lt(v_flag_93_, v___x_102_);
if (v___x_103_ == 0)
{
uint64_t v___x_104_; 
v___x_104_ = 136ULL;
v___y_95_ = v___x_104_;
goto v___jp_94_;
}
else
{
uint64_t v___x_105_; 
v___x_105_ = 94ULL;
v___y_95_ = v___x_105_;
goto v___jp_94_;
}
}
}
else
{
uint64_t v___x_106_; 
v___x_106_ = 129ULL;
v___y_95_ = v___x_106_;
goto v___jp_94_;
}
v___jp_94_:
{
uint8_t v___x_96_; 
v___x_96_ = lean_uint64_dec_lt(v_prior_90_, v___y_95_);
if (v___x_96_ == 0)
{
return v_prior_90_;
}
else
{
return v___y_95_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
