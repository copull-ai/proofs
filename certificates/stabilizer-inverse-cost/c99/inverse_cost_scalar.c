/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 * Scalar output from Lean 4.36.0. Only the preamble is supplied here.
 */
#include <stdint.h>
#define LEAN_EXPORT
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b)
{
    return a + b;
}
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b)
{
    return a - b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b)
{
    return (uint8_t)(a < b);
}

/* The emitter places an unreferenced entry label on every function. */
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Budget_step(uint64_t v_z_1_, uint64_t v_p_2_, uint64_t v_s_3_, uint64_t v_t_4_){
_start:
{
uint64_t v___y_6_; uint64_t v___y_7_; uint64_t v___y_8_; uint64_t v___x_19_; uint64_t v___y_21_; uint64_t v___y_22_; uint64_t v___y_27_; uint8_t v___x_31_; 
v___x_19_ = 1ULL;
v___x_31_ = lean_uint64_dec_lt(v_p_2_, v___x_19_);
if (v___x_31_ == 0)
{
uint64_t v___x_32_; 
v___x_32_ = 0ULL;
v___y_27_ = v___x_32_;
goto v___jp_26_;
}
else
{
uint64_t v___x_33_; 
v___x_33_ = 945ULL;
v___y_27_ = v___x_33_;
goto v___jp_26_;
}
v___jp_5_:
{
uint64_t v___x_9_; uint8_t v___x_10_; 
v___x_9_ = 2321ULL;
v___x_10_ = lean_uint64_dec_lt(v_z_1_, v___x_9_);
if (v___x_10_ == 0)
{
return v___x_9_;
}
else
{
uint64_t v___x_11_; uint64_t v_k_12_; uint64_t v___x_13_; uint8_t v___x_14_; 
v___x_11_ = lean_uint64_add(v___y_6_, v___y_8_);
v_k_12_ = lean_uint64_add(v___y_7_, v___x_11_);
v___x_13_ = lean_uint64_add(v_z_1_, v_z_1_);
v___x_14_ = lean_uint64_dec_lt(v___x_13_, v_k_12_);
if (v___x_14_ == 0)
{
uint64_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = lean_uint64_add(v___x_9_, v_k_12_);
v___x_16_ = lean_uint64_dec_lt(v___x_13_, v___x_15_);
if (v___x_16_ == 0)
{
return v___x_9_;
}
else
{
uint64_t v___x_17_; 
v___x_17_ = lean_uint64_sub(v___x_13_, v_k_12_);
return v___x_17_;
}
}
else
{
uint64_t v___x_18_; 
v___x_18_ = 0ULL;
return v___x_18_;
}
}
}
v___jp_20_:
{
uint8_t v___x_23_; 
v___x_23_ = lean_uint64_dec_lt(v_t_4_, v___x_19_);
if (v___x_23_ == 0)
{
uint64_t v___x_24_; 
v___x_24_ = 256ULL;
v___y_6_ = v___y_22_;
v___y_7_ = v___y_21_;
v___y_8_ = v___x_24_;
goto v___jp_5_;
}
else
{
uint64_t v___x_25_; 
v___x_25_ = 0ULL;
v___y_6_ = v___y_22_;
v___y_7_ = v___y_21_;
v___y_8_ = v___x_25_;
goto v___jp_5_;
}
}
v___jp_26_:
{
uint8_t v___x_28_; 
v___x_28_ = lean_uint64_dec_lt(v_s_3_, v___x_19_);
if (v___x_28_ == 0)
{
uint64_t v___x_29_; 
v___x_29_ = 1120ULL;
v___y_21_ = v___y_27_;
v___y_22_ = v___x_29_;
goto v___jp_20_;
}
else
{
uint64_t v___x_30_; 
v___x_30_ = 0ULL;
v___y_21_ = v___y_27_;
v___y_22_ = v___x_30_;
goto v___jp_20_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
