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
LEAN_EXPORT uint64_t l_Spokes_step(uint64_t v_prior_87_, uint64_t v_u_88_, uint64_t v_v_89_){
_start:
{
uint64_t v___y_91_; uint64_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 1ULL;
v___x_94_ = lean_uint64_dec_lt(v_u_88_, v___x_93_);
if (v___x_94_ == 0)
{
uint64_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 2ULL;
v___x_96_ = lean_uint64_dec_lt(v_u_88_, v___x_95_);
if (v___x_96_ == 0)
{
uint64_t v___x_97_; uint8_t v___x_98_; 
v___x_97_ = 3ULL;
v___x_98_ = lean_uint64_dec_lt(v_u_88_, v___x_97_);
if (v___x_98_ == 0)
{
uint64_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 4ULL;
v___x_100_ = lean_uint64_dec_lt(v_u_88_, v___x_99_);
if (v___x_100_ == 0)
{
uint8_t v___x_101_; 
v___x_101_ = lean_uint64_dec_lt(v_v_89_, v___x_99_);
if (v___x_101_ == 0)
{
uint64_t v___x_102_; 
v___x_102_ = 91ULL;
v___y_91_ = v___x_102_;
goto v___jp_90_;
}
else
{
uint64_t v___x_103_; 
v___x_103_ = 102ULL;
v___y_91_ = v___x_103_;
goto v___jp_90_;
}
}
else
{
uint64_t v___x_104_; 
v___x_104_ = 114ULL;
v___y_91_ = v___x_104_;
goto v___jp_90_;
}
}
else
{
uint64_t v___x_105_; 
v___x_105_ = 136ULL;
v___y_91_ = v___x_105_;
goto v___jp_90_;
}
}
else
{
uint64_t v___x_106_; 
v___x_106_ = 138ULL;
v___y_91_ = v___x_106_;
goto v___jp_90_;
}
}
else
{
uint64_t v___x_107_; 
v___x_107_ = 120ULL;
v___y_91_ = v___x_107_;
goto v___jp_90_;
}
v___jp_90_:
{
uint8_t v___x_92_; 
v___x_92_ = lean_uint64_dec_lt(v_prior_87_, v___y_91_);
if (v___x_92_ == 0)
{
return v___y_91_;
}
else
{
return v_prior_87_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
