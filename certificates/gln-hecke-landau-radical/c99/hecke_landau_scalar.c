/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* The exported function below is verbatim Lean 4.36.0 output.
   Only this freestanding replacement for the runtime header is handwritten. */
#include <stdint.h>
#define LEAN_EXPORT
static inline uint64_t lean_uint64_add(uint64_t x, uint64_t y)
{
    return x + y;
}
static inline uint64_t lean_uint64_mul(uint64_t x, uint64_t y)
{
    return x * y;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t x, uint64_t y)
{
    return (uint8_t)(x < y);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
LEAN_EXPORT uint64_t l_Report_update(uint64_t v_s_1_, uint64_t v_tag_2_, uint64_t v_n_3_, uint64_t v_a_4_, uint64_t v_u_5_, uint64_t v_v_6_, uint64_t v_p_7_){
_start:
{
uint64_t v___x_8_; uint8_t v___x_9_; 
v___x_8_ = 2ULL;
v___x_9_ = lean_uint64_dec_lt(v_s_1_, v___x_8_);
if (v___x_9_ == 0)
{
return v___x_8_;
}
else
{
uint64_t v___x_10_; uint8_t v___x_11_; 
v___x_10_ = 1ULL;
v___x_11_ = lean_uint64_dec_lt(v_tag_2_, v___x_10_);
if (v___x_11_ == 0)
{
uint8_t v___x_12_; 
v___x_12_ = lean_uint64_dec_lt(v_tag_2_, v___x_8_);
if (v___x_12_ == 0)
{
uint64_t v___x_13_; uint8_t v___x_14_; 
v___x_13_ = 4ULL;
v___x_14_ = lean_uint64_dec_lt(v_tag_2_, v___x_13_);
if (v___x_14_ == 0)
{
return v___x_8_;
}
else
{
uint8_t v___x_15_; 
v___x_15_ = lean_uint64_dec_lt(v_n_3_, v___x_10_);
if (v___x_15_ == 0)
{
uint64_t v___x_16_; uint8_t v___x_17_; 
v___x_16_ = 4294967296ULL;
v___x_17_ = lean_uint64_dec_lt(v_n_3_, v___x_16_);
if (v___x_17_ == 0)
{
return v___x_8_;
}
else
{
uint8_t v___x_18_; 
v___x_18_ = lean_uint64_dec_lt(v_a_4_, v___x_16_);
if (v___x_18_ == 0)
{
return v___x_8_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = lean_uint64_dec_lt(v_u_5_, v___x_16_);
if (v___x_19_ == 0)
{
return v___x_8_;
}
else
{
uint8_t v___x_20_; 
v___x_20_ = lean_uint64_dec_lt(v_v_6_, v___x_16_);
if (v___x_20_ == 0)
{
return v___x_8_;
}
else
{
uint64_t v___x_21_; uint8_t v___x_22_; 
v___x_21_ = 3ULL;
v___x_22_ = lean_uint64_dec_lt(v_tag_2_, v___x_21_);
if (v___x_22_ == 0)
{
uint8_t v___x_23_; 
v___x_23_ = lean_uint64_dec_lt(v_p_7_, v___x_8_);
if (v___x_23_ == 0)
{
uint8_t v___x_24_; 
v___x_24_ = lean_uint64_dec_lt(v_p_7_, v___x_16_);
if (v___x_24_ == 0)
{
return v___x_8_;
}
else
{
uint64_t v_x_25_; uint8_t v___x_26_; 
v_x_25_ = lean_uint64_mul(v_p_7_, v_u_5_);
v___x_26_ = lean_uint64_dec_lt(v_x_25_, v_n_3_);
if (v___x_26_ == 0)
{
uint8_t v___x_27_; 
v___x_27_ = lean_uint64_dec_lt(v_n_3_, v_x_25_);
if (v___x_27_ == 0)
{
uint64_t v_y_28_; uint8_t v___x_29_; 
v_y_28_ = lean_uint64_mul(v_p_7_, v_v_6_);
v___x_29_ = lean_uint64_dec_lt(v_y_28_, v_a_4_);
if (v___x_29_ == 0)
{
uint8_t v___x_30_; 
v___x_30_ = lean_uint64_dec_lt(v_a_4_, v_y_28_);
if (v___x_30_ == 0)
{
return v___x_10_;
}
else
{
return v___x_8_;
}
}
else
{
return v___x_8_;
}
}
else
{
return v___x_8_;
}
}
else
{
return v___x_8_;
}
}
}
else
{
return v___x_8_;
}
}
else
{
uint8_t v___x_31_; 
v___x_31_ = lean_uint64_dec_lt(v_n_3_, v___x_8_);
if (v___x_31_ == 0)
{
uint64_t v_x_32_; uint64_t v___x_33_; uint64_t v_y_34_; uint8_t v___x_35_; 
v_x_32_ = lean_uint64_mul(v_a_4_, v_u_5_);
v___x_33_ = lean_uint64_mul(v_n_3_, v_v_6_);
v_y_34_ = lean_uint64_add(v___x_33_, v___x_10_);
v___x_35_ = lean_uint64_dec_lt(v_x_32_, v_y_34_);
if (v___x_35_ == 0)
{
uint8_t v___x_36_; 
v___x_36_ = lean_uint64_dec_lt(v_y_34_, v_x_32_);
if (v___x_36_ == 0)
{
return v___x_10_;
}
else
{
return v___x_8_;
}
}
else
{
return v___x_8_;
}
}
else
{
return v___x_10_;
}
}
}
}
}
}
}
else
{
return v___x_8_;
}
}
}
else
{
uint8_t v___x_37_; 
v___x_37_ = lean_uint64_dec_lt(v_n_3_, v___x_10_);
if (v___x_37_ == 0)
{
uint8_t v___x_38_; 
v___x_38_ = lean_uint64_dec_lt(v_a_4_, v___x_10_);
if (v___x_38_ == 0)
{
return v___x_8_;
}
else
{
return v___x_10_;
}
}
else
{
return v___x_8_;
}
}
}
else
{
return v_s_1_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT
