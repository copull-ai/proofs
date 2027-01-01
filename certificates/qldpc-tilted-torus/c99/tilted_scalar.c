/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified seventeen-function tilted-torus word kernel emitted by Lean 4.36.0 for Tilted. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_Tilted_areaWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_countWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_gapWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_distanceWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_encodedScore
#define COPULL_Q_l_QldpcCongruentProof_Tilted_enoughWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_flag
#define COPULL_Q_l_QldpcCongruentProof_Tilted_bit
#define COPULL_Q_l_QldpcCongruentProof_Tilted_hitBit
#define COPULL_Q_l_QldpcCongruentProof_Tilted_indexWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_mix
#define COPULL_Q_l_QldpcCongruentProof_Tilted_overWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_productWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_reachedWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_siteWord
#define COPULL_Q_l_QldpcCongruentProof_Tilted_stepCount
#define COPULL_Q_l_QldpcCongruentProof_Tilted_stepWord

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) {
    return a << (b & 63ULL);
}
static inline uint64_t lean_uint64_sub(uint64_t a, uint64_t b) {
    return a - b;
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_QldpcCongruentProof_Tilted_areaWord uint64_t l_QldpcCongruentProof_Tilted_areaWord(uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_countWord uint64_t l_QldpcCongruentProof_Tilted_countWord(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_gapWord uint64_t l_QldpcCongruentProof_Tilted_gapWord(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_distanceWord uint64_t l_QldpcCongruentProof_Tilted_distanceWord(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_encodedScore uint64_t l_QldpcCongruentProof_Tilted_encodedScore(uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_enoughWord uint64_t l_QldpcCongruentProof_Tilted_enoughWord(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_flag uint8_t l_QldpcCongruentProof_Tilted_flag(uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_bit uint64_t l_QldpcCongruentProof_Tilted_bit(uint8_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_hitBit uint64_t l_QldpcCongruentProof_Tilted_hitBit(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_indexWord uint64_t l_QldpcCongruentProof_Tilted_indexWord(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_mix uint64_t l_QldpcCongruentProof_Tilted_mix(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_overWord uint64_t l_QldpcCongruentProof_Tilted_overWord(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_productWord uint64_t l_QldpcCongruentProof_Tilted_productWord(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_reachedWord uint64_t l_QldpcCongruentProof_Tilted_reachedWord(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_siteWord uint64_t l_QldpcCongruentProof_Tilted_siteWord(uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_stepCount uint64_t l_QldpcCongruentProof_Tilted_stepCount(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_stepWord uint64_t l_QldpcCongruentProof_Tilted_stepWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Tilted_areaWord uint64_t l_QldpcCongruentProof_Tilted_areaWord(uint64_t v_n_992_){
_start:
{
uint64_t v___x_993_; 
v___x_993_ = lean_uint64_add(v_n_992_, v_n_992_);
return v___x_993_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_countWord uint64_t l_QldpcCongruentProof_Tilted_countWord(uint64_t v_a_951_, uint64_t v_b_952_){
_start:
{
uint64_t v___x_953_; uint64_t v___x_954_; uint64_t v___x_955_; 
v___x_953_ = lean_uint64_mul(v_a_951_, v_b_952_);
v___x_954_ = 1ULL;
v___x_955_ = lean_uint64_add(v___x_953_, v___x_954_);
return v___x_955_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_gapWord uint64_t l_QldpcCongruentProof_Tilted_gapWord(uint64_t v_x_444_, uint64_t v_y_445_){
_start:
{
uint8_t v___x_446_; 
v___x_446_ = lean_uint64_dec_lt(v_x_444_, v_y_445_);
if (v___x_446_ == 0)
{
uint64_t v___x_447_; 
v___x_447_ = lean_uint64_sub(v_x_444_, v_y_445_);
return v___x_447_;
}
else
{
uint64_t v___x_448_; 
v___x_448_ = lean_uint64_sub(v_y_445_, v_x_444_);
return v___x_448_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_distanceWord uint64_t l_QldpcCongruentProof_Tilted_distanceWord(uint64_t v_x_463_, uint64_t v_y_464_, uint64_t v_u_465_, uint64_t v_v_466_){
_start:
{
uint64_t v_a_467_; uint64_t v_b_468_; uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; 
v_a_467_ = l_QldpcCongruentProof_Tilted_gapWord(v_x_463_, v_u_465_);
v_b_468_ = l_QldpcCongruentProof_Tilted_gapWord(v_y_464_, v_v_466_);
v___x_469_ = lean_uint64_mul(v_a_467_, v_a_467_);
v___x_470_ = lean_uint64_mul(v_b_468_, v_b_468_);
v___x_471_ = lean_uint64_add(v___x_469_, v___x_470_);
return v___x_471_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_encodedScore uint64_t l_QldpcCongruentProof_Tilted_encodedScore(uint64_t v_d_984_){
_start:
{
uint64_t v___x_985_; uint64_t v___x_986_; uint64_t v___x_987_; 
v___x_985_ = lean_uint64_mul(v_d_984_, v_d_984_);
v___x_986_ = 1ULL;
v___x_987_ = lean_uint64_shift_left(v___x_985_, v___x_986_);
return v___x_987_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_enoughWord uint64_t l_QldpcCongruentProof_Tilted_enoughWord(uint64_t v_a_968_, uint64_t v_b_969_, uint64_t v_w_970_){
_start:
{
uint64_t v___x_971_; uint64_t v___x_972_; uint8_t v___x_973_; 
v___x_971_ = lean_uint64_mul(v_a_968_, v_b_969_);
v___x_972_ = lean_uint64_mul(v_a_968_, v_w_970_);
v___x_973_ = lean_uint64_dec_lt(v___x_971_, v___x_972_);
if (v___x_973_ == 0)
{
uint64_t v___x_974_; 
v___x_974_ = 0ULL;
return v___x_974_;
}
else
{
uint64_t v___x_975_; 
v___x_975_ = 1ULL;
return v___x_975_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_flag uint8_t l_QldpcCongruentProof_Tilted_flag(uint64_t v_x_65_){
_start:
{
uint64_t v___x_66_; uint8_t v___x_67_; 
v___x_66_ = 1ULL;
v___x_67_ = lean_uint64_dec_lt(v_x_65_, v___x_66_);
if (v___x_67_ == 0)
{
uint8_t v___x_68_; 
v___x_68_ = 1;
return v___x_68_;
}
else
{
uint8_t v___x_69_; 
v___x_69_ = 0;
return v___x_69_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_bit uint64_t l_QldpcCongruentProof_Tilted_bit(uint8_t v_a_58_){
_start:
{
if (v_a_58_ == 0)
{
uint64_t v___x_59_; 
v___x_59_ = 0ULL;
return v___x_59_;
}
else
{
uint64_t v___x_60_; 
v___x_60_ = 1ULL;
return v___x_60_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_hitBit uint64_t l_QldpcCongruentProof_Tilted_hitBit(uint64_t v_x_224_, uint64_t v_z_225_){
_start:
{
uint8_t v___x_226_; 
v___x_226_ = l_QldpcCongruentProof_Tilted_flag(v_x_224_);
if (v___x_226_ == 0)
{
uint8_t v___x_227_; uint64_t v___x_228_; 
v___x_227_ = l_QldpcCongruentProof_Tilted_flag(v_z_225_);
v___x_228_ = l_QldpcCongruentProof_Tilted_bit(v___x_227_);
return v___x_228_;
}
else
{
uint64_t v___x_229_; 
v___x_229_ = l_QldpcCongruentProof_Tilted_bit(v___x_226_);
return v___x_229_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_indexWord uint64_t l_QldpcCongruentProof_Tilted_indexWord(uint64_t v_k_1006_, uint64_t v_d_1007_){
_start:
{
uint64_t v___x_1008_; uint64_t v___x_1009_; 
v___x_1008_ = lean_uint64_mul(v_d_1007_, v_d_1007_);
v___x_1009_ = lean_uint64_mul(v_k_1006_, v___x_1008_);
return v___x_1009_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_mix uint64_t l_QldpcCongruentProof_Tilted_mix(uint64_t v_a_74_, uint64_t v_b_75_){
_start:
{
uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v___x_78_; uint64_t v___x_79_; uint64_t v___x_80_; 
v___x_76_ = lean_uint64_add(v_a_74_, v_b_75_);
v___x_77_ = 1ULL;
v___x_78_ = lean_uint64_shift_left(v_a_74_, v___x_77_);
v___x_79_ = lean_uint64_mul(v___x_78_, v_b_75_);
v___x_80_ = lean_uint64_sub(v___x_76_, v___x_79_);
return v___x_80_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_overWord uint64_t l_QldpcCongruentProof_Tilted_overWord(uint64_t v_k_1016_, uint64_t v_d_1017_, uint64_t v_n_1018_){
_start:
{
uint64_t v___x_1019_; uint64_t v___x_1020_; uint8_t v___x_1021_; 
v___x_1019_ = lean_uint64_add(v_n_1018_, v_n_1018_);
v___x_1020_ = l_QldpcCongruentProof_Tilted_indexWord(v_k_1016_, v_d_1017_);
v___x_1021_ = lean_uint64_dec_lt(v___x_1019_, v___x_1020_);
if (v___x_1021_ == 0)
{
uint64_t v___x_1022_; 
v___x_1022_ = 0ULL;
return v___x_1022_;
}
else
{
uint64_t v___x_1023_; 
v___x_1023_ = 1ULL;
return v___x_1023_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_productWord uint64_t l_QldpcCongruentProof_Tilted_productWord(uint64_t v_a_942_, uint64_t v_b_943_){
_start:
{
uint64_t v___x_944_; 
v___x_944_ = lean_uint64_mul(v_a_942_, v_b_943_);
return v___x_944_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_reachedWord uint64_t l_QldpcCongruentProof_Tilted_reachedWord(uint64_t v_d_1032_, uint64_t v_b_1033_){
_start:
{
uint8_t v___x_1034_; 
v___x_1034_ = lean_uint64_dec_lt(v_b_1033_, v_d_1032_);
if (v___x_1034_ == 0)
{
uint64_t v___x_1035_; 
v___x_1035_ = 1ULL;
return v___x_1035_;
}
else
{
uint64_t v___x_1036_; 
v___x_1036_ = 0ULL;
return v___x_1036_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_siteWord uint64_t l_QldpcCongruentProof_Tilted_siteWord(uint64_t v_d_962_){
_start:
{
uint64_t v___x_963_; 
v___x_963_ = l_QldpcCongruentProof_Tilted_countWord(v_d_962_, v_d_962_);
return v___x_963_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_stepCount uint64_t l_QldpcCongruentProof_Tilted_stepCount(uint64_t v_s_236_, uint64_t v_a_237_){
_start:
{
uint64_t v___x_238_; 
v___x_238_ = lean_uint64_add(v_s_236_, v_a_237_);
return v___x_238_;
}
}
COPULL_Q_l_QldpcCongruentProof_Tilted_stepWord uint64_t l_QldpcCongruentProof_Tilted_stepWord(uint64_t v_s_87_, uint64_t v_x_88_, uint64_t v_z_89_, uint64_t v_u_90_, uint64_t v_v_91_){
_start:
{
uint8_t v___x_92_; uint64_t v___x_93_; uint8_t v___x_94_; uint64_t v___x_95_; uint8_t v___x_96_; uint64_t v___x_97_; uint64_t v___x_98_; uint8_t v___x_99_; uint64_t v___x_100_; uint8_t v___x_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v___x_104_; uint64_t v___x_105_; 
v___x_92_ = l_QldpcCongruentProof_Tilted_flag(v_s_87_);
v___x_93_ = l_QldpcCongruentProof_Tilted_bit(v___x_92_);
v___x_94_ = l_QldpcCongruentProof_Tilted_flag(v_x_88_);
v___x_95_ = l_QldpcCongruentProof_Tilted_bit(v___x_94_);
v___x_96_ = l_QldpcCongruentProof_Tilted_flag(v_v_91_);
v___x_97_ = l_QldpcCongruentProof_Tilted_bit(v___x_96_);
v___x_98_ = lean_uint64_mul(v___x_95_, v___x_97_);
v___x_99_ = l_QldpcCongruentProof_Tilted_flag(v_z_89_);
v___x_100_ = l_QldpcCongruentProof_Tilted_bit(v___x_99_);
v___x_101_ = l_QldpcCongruentProof_Tilted_flag(v_u_90_);
v___x_102_ = l_QldpcCongruentProof_Tilted_bit(v___x_101_);
v___x_103_ = lean_uint64_mul(v___x_100_, v___x_102_);
v___x_104_ = l_QldpcCongruentProof_Tilted_mix(v___x_98_, v___x_103_);
v___x_105_ = l_QldpcCongruentProof_Tilted_mix(v___x_93_, v___x_104_);
return v___x_105_;
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
