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
LEAN_EXPORT uint64_t l_CosetMemory_vote(uint64_t v_a_34_, uint64_t v_b_35_, uint64_t v_c_36_, uint64_t v_d_37_, uint64_t v_target_38_, uint64_t v_p_39_, uint64_t v_q_40_, uint64_t v_rival_41_){
_start:
{
uint64_t v___x_42_; uint8_t v___x_43_; 
v___x_42_ = 65535ULL;
v___x_43_ = lean_uint64_dec_lt(v___x_42_, v_a_34_);
if (v___x_43_ == 0)
{
uint8_t v___x_44_; 
v___x_44_ = lean_uint64_dec_lt(v___x_42_, v_b_35_);
if (v___x_44_ == 0)
{
uint8_t v___x_45_; 
v___x_45_ = lean_uint64_dec_lt(v___x_42_, v_c_36_);
if (v___x_45_ == 0)
{
uint8_t v___x_46_; 
v___x_46_ = lean_uint64_dec_lt(v___x_42_, v_d_37_);
if (v___x_46_ == 0)
{
uint64_t v___x_47_; uint8_t v___x_48_; 
v___x_47_ = 9223372036854775807ULL;
v___x_48_ = lean_uint64_dec_lt(v___x_47_, v_p_39_);
if (v___x_48_ == 0)
{
uint8_t v___x_49_; 
v___x_49_ = lean_uint64_dec_lt(v___x_47_, v_q_40_);
if (v___x_49_ == 0)
{
uint64_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; uint64_t v___x_54_; uint64_t v___x_55_; uint64_t v_key_56_; uint8_t v___x_57_; 
v___x_50_ = 16ULL;
v___x_51_ = lean_uint64_shift_left(v_d_37_, v___x_50_);
v___x_52_ = lean_uint64_add(v_c_36_, v___x_51_);
v___x_53_ = lean_uint64_shift_left(v___x_52_, v___x_50_);
v___x_54_ = lean_uint64_add(v_b_35_, v___x_53_);
v___x_55_ = lean_uint64_shift_left(v___x_54_, v___x_50_);
v_key_56_ = lean_uint64_add(v_a_34_, v___x_55_);
v___x_57_ = lean_uint64_dec_lt(v_key_56_, v_target_38_);
if (v___x_57_ == 0)
{
uint8_t v___x_58_; 
v___x_58_ = lean_uint64_dec_lt(v_target_38_, v_key_56_);
if (v___x_58_ == 0)
{
uint64_t v___x_59_; uint8_t v___x_60_; 
v___x_59_ = lean_uint64_add(v_p_39_, v_q_40_);
v___x_60_ = lean_uint64_dec_lt(v_rival_41_, v___x_59_);
if (v___x_60_ == 0)
{
uint64_t v___x_61_; 
v___x_61_ = 0ULL;
return v___x_61_;
}
else
{
uint64_t v___x_62_; 
v___x_62_ = 1ULL;
return v___x_62_;
}
}
else
{
uint64_t v___x_63_; 
v___x_63_ = 2ULL;
return v___x_63_;
}
}
else
{
uint64_t v___x_64_; 
v___x_64_ = 2ULL;
return v___x_64_;
}
}
else
{
uint64_t v___x_65_; 
v___x_65_ = 3ULL;
return v___x_65_;
}
}
else
{
uint64_t v___x_66_; 
v___x_66_ = 3ULL;
return v___x_66_;
}
}
else
{
uint64_t v___x_67_; 
v___x_67_ = 3ULL;
return v___x_67_;
}
}
else
{
uint64_t v___x_68_; 
v___x_68_ = 3ULL;
return v___x_68_;
}
}
else
{
uint64_t v___x_69_; 
v___x_69_ = 3ULL;
return v___x_69_;
}
}
else
{
uint64_t v___x_70_; 
v___x_70_ = 3ULL;
return v___x_70_;
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
