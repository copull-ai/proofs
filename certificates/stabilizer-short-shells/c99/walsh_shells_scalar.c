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
LEAN_EXPORT uint64_t l_Shell_step(uint64_t v_prior_47_, uint64_t v_rows_48_){
_start:
{
uint64_t v___y_50_; uint64_t v___x_52_; uint8_t v___x_53_; 
v___x_52_ = 2ULL;
v___x_53_ = lean_uint64_dec_lt(v_rows_48_, v___x_52_);
if (v___x_53_ == 0)
{
uint64_t v___x_54_; uint8_t v___x_55_; 
v___x_54_ = 3ULL;
v___x_55_ = lean_uint64_dec_lt(v_rows_48_, v___x_54_);
if (v___x_55_ == 0)
{
uint64_t v___x_56_; uint8_t v___x_57_; 
v___x_56_ = 4ULL;
v___x_57_ = lean_uint64_dec_lt(v_rows_48_, v___x_56_);
if (v___x_57_ == 0)
{
uint64_t v___x_58_; uint8_t v___x_59_; 
v___x_58_ = 5ULL;
v___x_59_ = lean_uint64_dec_lt(v_rows_48_, v___x_58_);
if (v___x_59_ == 0)
{
uint64_t v___x_60_; uint8_t v___x_61_; 
v___x_60_ = 6ULL;
v___x_61_ = lean_uint64_dec_lt(v_rows_48_, v___x_60_);
if (v___x_61_ == 0)
{
uint64_t v___x_62_; uint8_t v___x_63_; 
v___x_62_ = 9ULL;
v___x_63_ = lean_uint64_dec_lt(v_rows_48_, v___x_62_);
if (v___x_63_ == 0)
{
uint64_t v___x_64_; uint8_t v___x_65_; 
v___x_64_ = 17ULL;
v___x_65_ = lean_uint64_dec_lt(v_rows_48_, v___x_64_);
if (v___x_65_ == 0)
{
uint64_t v___x_66_; 
v___x_66_ = 0ULL;
v___y_50_ = v___x_66_;
goto v___jp_49_;
}
else
{
uint64_t v___x_67_; 
v___x_67_ = 1ULL;
v___y_50_ = v___x_67_;
goto v___jp_49_;
}
}
else
{
v___y_50_ = v___x_52_;
goto v___jp_49_;
}
}
else
{
v___y_50_ = v___x_54_;
goto v___jp_49_;
}
}
else
{
v___y_50_ = v___x_56_;
goto v___jp_49_;
}
}
else
{
uint64_t v___x_68_; 
v___x_68_ = 5ULL;
v___y_50_ = v___x_68_;
goto v___jp_49_;
}
}
else
{
uint64_t v___x_69_; 
v___x_69_ = 8ULL;
v___y_50_ = v___x_69_;
goto v___jp_49_;
}
}
else
{
uint64_t v___x_70_; 
v___x_70_ = 16ULL;
v___y_50_ = v___x_70_;
goto v___jp_49_;
}
v___jp_49_:
{
uint8_t v___x_51_; 
v___x_51_ = lean_uint64_dec_lt(v_prior_47_, v___y_50_);
if (v___x_51_ == 0)
{
return v___y_50_;
}
else
{
return v_prior_47_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
