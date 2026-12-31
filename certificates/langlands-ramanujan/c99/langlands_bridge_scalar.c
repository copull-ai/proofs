/*
 * SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copyright (c) 2026 Natsuki Yamaguchi. "Copull"
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 * Academic noncommercial use only. No patent license is granted.
 */

/*
 * Two exported functions from LanglandsRamanujanShtukaBridge.lean.
 * The four primitives below give the unsigned 64-bit semantics needed here.
 * Each function from the Lean compiler follows unchanged, including labels.
 * The caller owns the state. Neither entry reads or writes global memory.
 */
#include <stdint.h>

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b)
{
    return a + b;
}

static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b)
{
    return a * b;
}

static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b)
{
    return a << (b & UINT64_C(63));
}

static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b)
{
    return (uint8_t)(a < b);
}

#define LEAN_EXPORT
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Bridge_Packet_step(uint64_t v_state_2630_, uint64_t v_n_2631_, uint64_t v_a_2632_, uint64_t v_b_2633_, uint64_t v_q_2634_, uint64_t v_d_2635_){
_start:
{
uint64_t v___y_2637_; uint64_t v___x_2651_; uint64_t v___x_2652_; uint64_t v___x_2653_; uint64_t v___x_2654_; uint64_t v___x_2655_; uint64_t v___x_2656_; uint8_t v___y_2658_; uint8_t v___y_2659_; uint8_t v___y_2661_; uint8_t v___y_2662_; uint8_t v___y_2663_; uint64_t v___x_2664_; uint8_t v___y_2666_; uint8_t v___x_2677_; 
v___x_2651_ = 0ULL;
v___x_2652_ = 2ULL;
v___x_2653_ = 4ULL;
v___x_2654_ = 5ULL;
v___x_2655_ = 256ULL;
v___x_2656_ = 32768ULL;
v___x_2664_ = 9223372036854775808ULL;
v___x_2677_ = lean_uint64_dec_lt(v_state_2630_, v___x_2664_);
if (v___x_2677_ == 0)
{
uint8_t v___x_2678_; 
v___x_2678_ = 1;
v___y_2666_ = v___x_2678_;
goto v___jp_2665_;
}
else
{
uint8_t v___x_2679_; 
v___x_2679_ = 0;
v___y_2666_ = v___x_2679_;
goto v___jp_2665_;
}
v___jp_2636_:
{
uint64_t v___x_2638_; uint64_t v___x_2639_; uint64_t v___x_2640_; uint64_t v___x_2641_; uint64_t v___x_2642_; uint64_t v___x_2643_; uint64_t v___x_2644_; uint64_t v___x_2645_; uint64_t v___x_2646_; uint64_t v___x_2647_; uint64_t v___x_2648_; uint64_t v___x_2649_; uint64_t v___x_2650_; 
v___x_2638_ = 8ULL;
v___x_2639_ = lean_uint64_shift_left(v_n_2631_, v___x_2638_);
v___x_2640_ = lean_uint64_add(v_a_2632_, v___x_2639_);
v___x_2641_ = lean_uint64_mul(v_n_2631_, v_b_2633_);
v___x_2642_ = lean_uint64_mul(v_n_2631_, v_q_2634_);
v___x_2643_ = lean_uint64_add(v_d_2635_, v___y_2637_);
v___x_2644_ = 16ULL;
v___x_2645_ = lean_uint64_shift_left(v___x_2643_, v___x_2644_);
v___x_2646_ = lean_uint64_add(v___x_2642_, v___x_2645_);
v___x_2647_ = lean_uint64_shift_left(v___x_2646_, v___x_2644_);
v___x_2648_ = lean_uint64_add(v___x_2641_, v___x_2647_);
v___x_2649_ = lean_uint64_shift_left(v___x_2648_, v___x_2644_);
v___x_2650_ = lean_uint64_add(v___x_2640_, v___x_2649_);
return v___x_2650_;
}
v___jp_2657_:
{
if (v___y_2659_ == 0)
{
if (v___y_2658_ == 0)
{
v___y_2637_ = v___x_2651_;
goto v___jp_2636_;
}
else
{
v___y_2637_ = v___x_2656_;
goto v___jp_2636_;
}
}
else
{
v___y_2637_ = v___x_2651_;
goto v___jp_2636_;
}
}
v___jp_2660_:
{
if (v___y_2661_ == 0)
{
v___y_2658_ = v___y_2662_;
v___y_2659_ = v___y_2662_;
goto v___jp_2657_;
}
else
{
v___y_2658_ = v___y_2662_;
v___y_2659_ = v___y_2663_;
goto v___jp_2657_;
}
}
v___jp_2665_:
{
uint8_t v___x_2667_; 
v___x_2667_ = lean_uint64_dec_lt(v_n_2631_, v___x_2655_);
if (v___x_2667_ == 0)
{
if (v___y_2666_ == 0)
{
return v___x_2651_;
}
else
{
return v___x_2664_;
}
}
else
{
uint8_t v___x_2668_; 
v___x_2668_ = lean_uint64_dec_lt(v_a_2632_, v_n_2631_);
if (v___x_2668_ == 0)
{
if (v___y_2666_ == 0)
{
return v___x_2651_;
}
else
{
return v___x_2664_;
}
}
else
{
uint8_t v___x_2669_; 
v___x_2669_ = lean_uint64_dec_lt(v_b_2633_, v_n_2631_);
if (v___x_2669_ == 0)
{
if (v___y_2666_ == 0)
{
return v___x_2651_;
}
else
{
return v___x_2664_;
}
}
else
{
uint8_t v___x_2670_; 
v___x_2670_ = lean_uint64_dec_lt(v_q_2634_, v_n_2631_);
if (v___x_2670_ == 0)
{
if (v___y_2666_ == 0)
{
return v___x_2651_;
}
else
{
return v___x_2664_;
}
}
else
{
uint8_t v___x_2671_; 
v___x_2671_ = lean_uint64_dec_lt(v_d_2635_, v_n_2631_);
if (v___x_2671_ == 0)
{
if (v___y_2666_ == 0)
{
return v___x_2651_;
}
else
{
return v___x_2664_;
}
}
else
{
uint8_t v___x_2672_; 
v___x_2672_ = lean_uint64_dec_lt(v_n_2631_, v___x_2654_);
if (v___x_2672_ == 0)
{
uint8_t v___x_2673_; 
v___x_2673_ = lean_uint64_dec_lt(v___x_2654_, v_n_2631_);
if (v___x_2673_ == 0)
{
uint8_t v___x_2674_; 
v___x_2674_ = lean_uint64_dec_lt(v_d_2635_, v___x_2652_);
if (v___x_2674_ == 0)
{
uint8_t v___x_2675_; 
v___x_2675_ = lean_uint64_dec_lt(v_d_2635_, v___x_2653_);
if (v___x_2675_ == 0)
{
v___y_2661_ = v___y_2666_;
v___y_2662_ = v___x_2671_;
v___y_2663_ = v___x_2675_;
goto v___jp_2660_;
}
else
{
v___y_2658_ = v___x_2671_;
v___y_2659_ = v___y_2666_;
goto v___jp_2657_;
}
}
else
{
v___y_2661_ = v___y_2666_;
v___y_2662_ = v___x_2671_;
v___y_2663_ = v___x_2673_;
goto v___jp_2660_;
}
}
else
{
v___y_2661_ = v___y_2666_;
v___y_2662_ = v___x_2671_;
v___y_2663_ = v___x_2672_;
goto v___jp_2660_;
}
}
else
{
uint8_t v___x_2676_; 
v___x_2676_ = 0;
v___y_2661_ = v___y_2666_;
v___y_2662_ = v___x_2671_;
v___y_2663_ = v___x_2676_;
goto v___jp_2660_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT uint64_t l_Bridge_UnitProduct_step(uint64_t v_w_2973_, uint64_t v_n_2974_, uint64_t v_d_2975_, uint64_t v_u_2976_, uint64_t v_k_2977_, uint64_t v_q_2978_, uint64_t v_y_2979_){
_start:
{
uint64_t v___x_2980_; uint8_t v___x_2981_; 
v___x_2980_ = 4294967296ULL;
v___x_2981_ = lean_uint64_dec_lt(v_n_2974_, v___x_2980_);
if (v___x_2981_ == 0)
{
return v___x_2980_;
}
else
{
uint8_t v___x_2982_; 
v___x_2982_ = lean_uint64_dec_lt(v_w_2973_, v_n_2974_);
if (v___x_2982_ == 0)
{
return v___x_2980_;
}
else
{
uint8_t v___x_2983_; 
v___x_2983_ = lean_uint64_dec_lt(v_d_2975_, v_n_2974_);
if (v___x_2983_ == 0)
{
return v___x_2980_;
}
else
{
uint8_t v___x_2984_; 
v___x_2984_ = lean_uint64_dec_lt(v_u_2976_, v_n_2974_);
if (v___x_2984_ == 0)
{
return v___x_2980_;
}
else
{
uint8_t v___x_2985_; 
v___x_2985_ = lean_uint64_dec_lt(v_k_2977_, v_n_2974_);
if (v___x_2985_ == 0)
{
return v___x_2980_;
}
else
{
uint8_t v___x_2986_; 
v___x_2986_ = lean_uint64_dec_lt(v_q_2978_, v_n_2974_);
if (v___x_2986_ == 0)
{
return v___x_2980_;
}
else
{
uint8_t v___x_2987_; 
v___x_2987_ = lean_uint64_dec_lt(v_y_2979_, v_n_2974_);
if (v___x_2987_ == 0)
{
return v___x_2980_;
}
else
{
uint64_t v___x_2988_; uint64_t v___x_2989_; uint64_t v___x_2990_; uint64_t v___x_2991_; uint64_t v___x_2992_; uint8_t v___x_2993_; 
v___x_2988_ = lean_uint64_mul(v_u_2976_, v_d_2975_);
v___x_2989_ = lean_uint64_add(v___x_2988_, v_n_2974_);
v___x_2990_ = lean_uint64_mul(v_n_2974_, v_k_2977_);
v___x_2991_ = 1ULL;
v___x_2992_ = lean_uint64_add(v___x_2990_, v___x_2991_);
v___x_2993_ = lean_uint64_dec_lt(v___x_2989_, v___x_2992_);
if (v___x_2993_ == 0)
{
uint8_t v___x_2994_; 
v___x_2994_ = lean_uint64_dec_lt(v___x_2992_, v___x_2989_);
if (v___x_2994_ == 0)
{
uint64_t v___x_2995_; uint64_t v___x_2996_; uint64_t v___x_2997_; uint8_t v___x_2998_; 
v___x_2995_ = lean_uint64_mul(v_w_2973_, v_d_2975_);
v___x_2996_ = lean_uint64_mul(v_n_2974_, v_q_2978_);
v___x_2997_ = lean_uint64_add(v___x_2996_, v_y_2979_);
v___x_2998_ = lean_uint64_dec_lt(v___x_2995_, v___x_2997_);
if (v___x_2998_ == 0)
{
uint8_t v___x_2999_; 
v___x_2999_ = lean_uint64_dec_lt(v___x_2997_, v___x_2995_);
if (v___x_2999_ == 0)
{
return v_y_2979_;
}
else
{
return v___x_2980_;
}
}
else
{
return v___x_2980_;
}
}
else
{
return v___x_2980_;
}
}
else
{
return v___x_2980_;
}
}
}
}
}
}
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT
