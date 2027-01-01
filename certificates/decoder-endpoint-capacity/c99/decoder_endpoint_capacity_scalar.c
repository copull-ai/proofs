/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Freestanding integer primitives. The exported function below is
 * copied byte for byte from the Lean 4.36.0 translation unit.
 */
#include <stdint.h>
#define LEAN_EXPORT
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) {
    return a << (b & UINT64_C(63));
}
/* Keep the compiler's unused entry label in the verbatim slice. */
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_EndpointCapacity_screen(uint64_t v_c_22_, uint64_t v_t_23_, uint64_t v_u_24_, uint64_t v_r_25_){
_start:
{
uint64_t v___x_26_; uint8_t v___x_27_; 
v___x_26_ = 1073741824ULL;
v___x_27_ = lean_uint64_dec_lt(v___x_26_, v_c_22_);
if (v___x_27_ == 0)
{
uint64_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 4294967295ULL;
v___x_29_ = lean_uint64_dec_lt(v___x_28_, v_t_23_);
if (v___x_29_ == 0)
{
uint8_t v___x_30_; 
v___x_30_ = lean_uint64_dec_lt(v___x_26_, v_r_25_);
if (v___x_30_ == 0)
{
uint64_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = lean_uint64_add(v_c_22_, v_t_23_);
v___x_32_ = lean_uint64_dec_lt(v___x_31_, v_u_24_);
if (v___x_32_ == 0)
{
uint64_t v___x_33_; uint64_t v___x_34_; uint64_t v___x_35_; uint8_t v___x_36_; 
v___x_33_ = 30ULL;
v___x_34_ = lean_uint64_shift_left(v_c_22_, v___x_33_);
v___x_35_ = lean_uint64_mul(v_t_23_, v_t_23_);
v___x_36_ = lean_uint64_dec_lt(v___x_34_, v___x_35_);
if (v___x_36_ == 0)
{
uint64_t v___x_37_; uint64_t v___x_38_; uint64_t v_d_39_; uint64_t v___x_40_; uint64_t v___x_41_; uint64_t v___x_42_; uint64_t v___x_43_; uint8_t v___x_44_; 
v___x_37_ = lean_uint64_add(v___x_26_, v_c_22_);
v___x_38_ = lean_uint64_add(v_t_23_, v_t_23_);
v_d_39_ = lean_uint64_add(v___x_37_, v___x_38_);
v___x_40_ = lean_uint64_shift_left(v_d_39_, v___x_33_);
v___x_41_ = lean_uint64_mul(v_r_25_, v_d_39_);
v___x_42_ = lean_uint64_shift_left(v_u_24_, v___x_33_);
v___x_43_ = lean_uint64_add(v___x_41_, v___x_42_);
v___x_44_ = lean_uint64_dec_lt(v___x_40_, v___x_43_);
if (v___x_44_ == 0)
{
uint64_t v___x_45_; 
v___x_45_ = 1ULL;
return v___x_45_;
}
else
{
uint64_t v___x_46_; 
v___x_46_ = 0ULL;
return v___x_46_;
}
}
else
{
uint64_t v___x_47_; uint64_t v___x_48_; uint64_t v___x_49_; uint8_t v___x_50_; 
v___x_47_ = 1152921504606846976ULL;
v___x_48_ = lean_uint64_add(v___x_26_, v_t_23_);
v___x_49_ = lean_uint64_mul(v_r_25_, v___x_48_);
v___x_50_ = lean_uint64_dec_lt(v___x_47_, v___x_49_);
if (v___x_50_ == 0)
{
uint64_t v___x_51_; 
v___x_51_ = 1ULL;
return v___x_51_;
}
else
{
uint64_t v___x_52_; 
v___x_52_ = 0ULL;
return v___x_52_;
}
}
}
else
{
uint64_t v___x_53_; 
v___x_53_ = 2ULL;
return v___x_53_;
}
}
else
{
uint64_t v___x_54_; 
v___x_54_ = 2ULL;
return v___x_54_;
}
}
else
{
uint64_t v___x_55_; 
v___x_55_ = 2ULL;
return v___x_55_;
}
}
else
{
uint64_t v___x_56_; 
v___x_56_ = 2ULL;
return v___x_56_;
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
