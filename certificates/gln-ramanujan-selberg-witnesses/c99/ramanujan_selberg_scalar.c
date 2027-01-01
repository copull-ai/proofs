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
LEAN_EXPORT uint64_t l_Evidence_update(uint64_t v_s_462_, uint64_t v_tag_463_, uint64_t v_a_464_, uint64_t v_b_465_, uint64_t v_c_466_, uint64_t v_d_467_){
_start:
{
uint64_t v___x_468_; uint8_t v___x_469_; 
v___x_468_ = 2ULL;
v___x_469_ = lean_uint64_dec_lt(v_s_462_, v___x_468_);
if (v___x_469_ == 0)
{
return v___x_468_;
}
else
{
uint64_t v___x_470_; uint8_t v___x_471_; 
v___x_470_ = 1ULL;
v___x_471_ = lean_uint64_dec_lt(v_tag_463_, v___x_470_);
if (v___x_471_ == 0)
{
uint8_t v___x_472_; 
v___x_472_ = lean_uint64_dec_lt(v_tag_463_, v___x_468_);
if (v___x_472_ == 0)
{
uint64_t v___x_473_; uint8_t v___x_474_; 
v___x_473_ = 3ULL;
v___x_474_ = lean_uint64_dec_lt(v_tag_463_, v___x_473_);
if (v___x_474_ == 0)
{
uint64_t v___x_475_; uint8_t v___x_476_; 
v___x_475_ = 4ULL;
v___x_476_ = lean_uint64_dec_lt(v_tag_463_, v___x_475_);
if (v___x_476_ == 0)
{
return v___x_468_;
}
else
{
uint8_t v___x_477_; 
v___x_477_ = lean_uint64_dec_lt(v_a_464_, v_c_466_);
if (v___x_477_ == 0)
{
uint8_t v___x_478_; 
v___x_478_ = lean_uint64_dec_lt(v_c_466_, v_a_464_);
if (v___x_478_ == 0)
{
uint8_t v___x_479_; 
v___x_479_ = lean_uint64_dec_lt(v_b_465_, v_d_467_);
if (v___x_479_ == 0)
{
return v___x_468_;
}
else
{
return v___x_470_;
}
}
else
{
return v___x_468_;
}
}
else
{
return v___x_470_;
}
}
}
else
{
uint8_t v___x_480_; 
v___x_480_ = lean_uint64_dec_lt(v_a_464_, v___x_468_);
if (v___x_480_ == 0)
{
uint64_t v___x_481_; uint8_t v___x_482_; 
v___x_481_ = 30ULL;
v___x_482_ = lean_uint64_dec_lt(v_a_464_, v___x_481_);
if (v___x_482_ == 0)
{
return v___x_468_;
}
else
{
uint64_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = 268435456ULL;
v___x_484_ = lean_uint64_dec_lt(v_b_465_, v___x_483_);
if (v___x_484_ == 0)
{
return v___x_468_;
}
else
{
uint64_t v_q_485_; uint64_t v_r_486_; uint64_t v___x_487_; uint64_t v___x_488_; uint64_t v_t_489_; uint64_t v_u_490_; uint64_t v___x_491_; uint64_t v___x_492_; uint8_t v___x_493_; 
v_q_485_ = lean_uint64_mul(v_a_464_, v_a_464_);
v_r_486_ = lean_uint64_mul(v_q_485_, v_q_485_);
v___x_487_ = lean_uint64_mul(v_r_486_, v_r_486_);
v___x_488_ = lean_uint64_mul(v___x_487_, v_q_485_);
v_t_489_ = lean_uint64_mul(v___x_488_, v_a_464_);
v_u_490_ = lean_uint64_add(v_t_489_, v_t_489_);
v___x_491_ = lean_uint64_mul(v_b_465_, v_b_465_);
v___x_492_ = lean_uint64_add(v_u_490_, v_u_490_);
v___x_493_ = lean_uint64_dec_lt(v___x_491_, v___x_492_);
if (v___x_493_ == 0)
{
return v___x_468_;
}
else
{
return v___x_470_;
}
}
}
}
else
{
return v___x_468_;
}
}
}
else
{
uint8_t v___x_494_; 
v___x_494_ = lean_uint64_dec_lt(v_a_464_, v___x_470_);
if (v___x_494_ == 0)
{
uint8_t v___x_495_; 
v___x_495_ = lean_uint64_dec_lt(v_a_464_, v___x_468_);
if (v___x_495_ == 0)
{
return v___x_468_;
}
else
{
uint8_t v___x_496_; 
v___x_496_ = lean_uint64_dec_lt(v_b_465_, v___x_470_);
if (v___x_496_ == 0)
{
return v___x_470_;
}
else
{
return v___x_468_;
}
}
}
else
{
return v___x_468_;
}
}
}
else
{
return v_s_462_;
}
}
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT
