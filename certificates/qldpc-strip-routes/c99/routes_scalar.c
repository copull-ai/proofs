/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified seventeen-function two-strip union billing and tagged-walk word kernel emitted by Lean 4.36.0 for Routes. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_flag
#define COPULL_Q_l_QldpcCongruentProof_bit
#define COPULL_Q_l_QldpcCongruentProof_Strips_absentSite
#define COPULL_Q_l_QldpcCongruentProof_Strips_addedSite
#define COPULL_Q_l_QldpcCongruentProof_Strips_bothSite
#define COPULL_Q_l_QldpcCongruentProof_hitBit
#define COPULL_Q_l_QldpcCongruentProof_Strips_axisClash
#define COPULL_Q_l_QldpcCongruentProof_Strips_duplicateCost
#define COPULL_Q_l_QldpcCongruentProof_mix
#define COPULL_Q_l_QldpcCongruentProof_Strips_forkSite
#define COPULL_Q_l_QldpcCongruentProof_Strips_freshCost
#define COPULL_Q_l_QldpcCongruentProof_Strips_reducedCost
#define COPULL_Q_l_QldpcCongruentProof_Strips_unionCost
#define COPULL_Q_l_QldpcCongruentProof_gapWord
#define COPULL_Q_l_QldpcCongruentProof_distanceWord
#define COPULL_Q_l_QldpcCongruentProof_stepCount
#define COPULL_Q_l_QldpcCongruentProof_stepWord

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
COPULL_Q_l_QldpcCongruentProof_flag uint8_t l_QldpcCongruentProof_flag(uint64_t);
COPULL_Q_l_QldpcCongruentProof_bit uint64_t l_QldpcCongruentProof_bit(uint8_t);
COPULL_Q_l_QldpcCongruentProof_Strips_absentSite uint64_t l_QldpcCongruentProof_Strips_absentSite(uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_addedSite uint64_t l_QldpcCongruentProof_Strips_addedSite(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_bothSite uint64_t l_QldpcCongruentProof_Strips_bothSite(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_hitBit uint64_t l_QldpcCongruentProof_hitBit(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_axisClash uint64_t l_QldpcCongruentProof_Strips_axisClash(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_duplicateCost uint64_t l_QldpcCongruentProof_Strips_duplicateCost(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_mix uint64_t l_QldpcCongruentProof_mix(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_forkSite uint64_t l_QldpcCongruentProof_Strips_forkSite(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_freshCost uint64_t l_QldpcCongruentProof_Strips_freshCost(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_reducedCost uint64_t l_QldpcCongruentProof_Strips_reducedCost(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_Strips_unionCost uint64_t l_QldpcCongruentProof_Strips_unionCost(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_gapWord uint64_t l_QldpcCongruentProof_gapWord(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_distanceWord uint64_t l_QldpcCongruentProof_distanceWord(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_stepCount uint64_t l_QldpcCongruentProof_stepCount(uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_stepWord uint64_t l_QldpcCongruentProof_stepWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_flag uint8_t l_QldpcCongruentProof_flag(uint64_t v_x_65_){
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
COPULL_Q_l_QldpcCongruentProof_bit uint64_t l_QldpcCongruentProof_bit(uint8_t v_a_58_){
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
COPULL_Q_l_QldpcCongruentProof_Strips_absentSite uint64_t l_QldpcCongruentProof_Strips_absentSite(uint64_t v_u_998_){
_start:
{
uint64_t v___x_999_; uint8_t v___x_1000_; uint64_t v___x_1001_; uint64_t v___x_1002_; 
v___x_999_ = 1ULL;
v___x_1000_ = l_QldpcCongruentProof_flag(v_u_998_);
v___x_1001_ = l_QldpcCongruentProof_bit(v___x_1000_);
v___x_1002_ = lean_uint64_sub(v___x_999_, v___x_1001_);
return v___x_1002_;
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_addedSite uint64_t l_QldpcCongruentProof_Strips_addedSite(uint64_t v_u_1007_, uint64_t v_v_1008_){
_start:
{
uint64_t v___x_1009_; uint8_t v___x_1010_; uint64_t v___x_1011_; uint64_t v___x_1012_; 
v___x_1009_ = l_QldpcCongruentProof_Strips_absentSite(v_u_1007_);
v___x_1010_ = l_QldpcCongruentProof_flag(v_v_1008_);
v___x_1011_ = l_QldpcCongruentProof_bit(v___x_1010_);
v___x_1012_ = lean_uint64_mul(v___x_1009_, v___x_1011_);
return v___x_1012_;
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_bothSite uint64_t l_QldpcCongruentProof_Strips_bothSite(uint64_t v_u_985_, uint64_t v_v_986_){
_start:
{
uint8_t v___x_987_; uint64_t v___x_988_; uint8_t v___x_989_; uint64_t v___x_990_; uint64_t v___x_991_; 
v___x_987_ = l_QldpcCongruentProof_flag(v_u_985_);
v___x_988_ = l_QldpcCongruentProof_bit(v___x_987_);
v___x_989_ = l_QldpcCongruentProof_flag(v_v_986_);
v___x_990_ = l_QldpcCongruentProof_bit(v___x_989_);
v___x_991_ = lean_uint64_mul(v___x_988_, v___x_990_);
return v___x_991_;
}
}
COPULL_Q_l_QldpcCongruentProof_hitBit uint64_t l_QldpcCongruentProof_hitBit(uint64_t v_x_224_, uint64_t v_z_225_){
_start:
{
uint8_t v___x_226_; 
v___x_226_ = l_QldpcCongruentProof_flag(v_x_224_);
if (v___x_226_ == 0)
{
uint8_t v___x_227_; uint64_t v___x_228_; 
v___x_227_ = l_QldpcCongruentProof_flag(v_z_225_);
v___x_228_ = l_QldpcCongruentProof_bit(v___x_227_);
return v___x_228_;
}
else
{
uint64_t v___x_229_; 
v___x_229_ = l_QldpcCongruentProof_bit(v___x_226_);
return v___x_229_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_axisClash uint64_t l_QldpcCongruentProof_Strips_axisClash(uint64_t v_x_1083_, uint64_t v_z_1084_, uint64_t v_u_1085_, uint64_t v_v_1086_){
_start:
{
uint64_t v___x_1087_; uint64_t v___x_1088_; uint64_t v___x_1089_; 
v___x_1087_ = l_QldpcCongruentProof_Strips_bothSite(v_x_1083_, v_u_1085_);
v___x_1088_ = l_QldpcCongruentProof_Strips_bothSite(v_z_1084_, v_v_1086_);
v___x_1089_ = l_QldpcCongruentProof_hitBit(v___x_1087_, v___x_1088_);
return v___x_1089_;
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_duplicateCost uint64_t l_QldpcCongruentProof_Strips_duplicateCost(uint64_t v_x_1049_, uint64_t v_z_1050_, uint64_t v_u_1051_, uint64_t v_v_1052_){
_start:
{
uint64_t v___x_1053_; uint64_t v___x_1054_; uint64_t v___x_1055_; 
v___x_1053_ = l_QldpcCongruentProof_hitBit(v_x_1049_, v_z_1050_);
v___x_1054_ = l_QldpcCongruentProof_hitBit(v_u_1051_, v_v_1052_);
v___x_1055_ = l_QldpcCongruentProof_Strips_bothSite(v___x_1053_, v___x_1054_);
return v___x_1055_;
}
}
COPULL_Q_l_QldpcCongruentProof_mix uint64_t l_QldpcCongruentProof_mix(uint64_t v_a_74_, uint64_t v_b_75_){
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
COPULL_Q_l_QldpcCongruentProof_Strips_forkSite uint64_t l_QldpcCongruentProof_Strips_forkSite(uint64_t v_u_1019_, uint64_t v_v_1020_){
_start:
{
uint8_t v___x_1021_; uint64_t v___x_1022_; uint8_t v___x_1023_; uint64_t v___x_1024_; uint64_t v___x_1025_; 
v___x_1021_ = l_QldpcCongruentProof_flag(v_u_1019_);
v___x_1022_ = l_QldpcCongruentProof_bit(v___x_1021_);
v___x_1023_ = l_QldpcCongruentProof_flag(v_v_1020_);
v___x_1024_ = l_QldpcCongruentProof_bit(v___x_1023_);
v___x_1025_ = l_QldpcCongruentProof_mix(v___x_1022_, v___x_1024_);
return v___x_1025_;
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_freshCost uint64_t l_QldpcCongruentProof_Strips_freshCost(uint64_t v_x_1066_, uint64_t v_z_1067_, uint64_t v_u_1068_, uint64_t v_v_1069_){
_start:
{
uint64_t v___x_1070_; uint64_t v___x_1071_; uint64_t v___x_1072_; 
v___x_1070_ = l_QldpcCongruentProof_hitBit(v_x_1066_, v_z_1067_);
v___x_1071_ = l_QldpcCongruentProof_hitBit(v_u_1068_, v_v_1069_);
v___x_1072_ = l_QldpcCongruentProof_Strips_addedSite(v___x_1070_, v___x_1071_);
return v___x_1072_;
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_reducedCost uint64_t l_QldpcCongruentProof_Strips_reducedCost(uint64_t v_x_1100_, uint64_t v_z_1101_, uint64_t v_u_1102_, uint64_t v_v_1103_){
_start:
{
uint64_t v___x_1104_; uint64_t v___x_1105_; uint64_t v___x_1106_; 
v___x_1104_ = l_QldpcCongruentProof_Strips_forkSite(v_x_1100_, v_u_1102_);
v___x_1105_ = l_QldpcCongruentProof_Strips_forkSite(v_z_1101_, v_v_1103_);
v___x_1106_ = l_QldpcCongruentProof_hitBit(v___x_1104_, v___x_1105_);
return v___x_1106_;
}
}
COPULL_Q_l_QldpcCongruentProof_Strips_unionCost uint64_t l_QldpcCongruentProof_Strips_unionCost(uint64_t v_x_1032_, uint64_t v_z_1033_, uint64_t v_u_1034_, uint64_t v_v_1035_){
_start:
{
uint64_t v___x_1036_; uint64_t v___x_1037_; uint64_t v___x_1038_; 
v___x_1036_ = l_QldpcCongruentProof_hitBit(v_x_1032_, v_z_1033_);
v___x_1037_ = l_QldpcCongruentProof_hitBit(v_u_1034_, v_v_1035_);
v___x_1038_ = l_QldpcCongruentProof_hitBit(v___x_1036_, v___x_1037_);
return v___x_1038_;
}
}
COPULL_Q_l_QldpcCongruentProof_gapWord uint64_t l_QldpcCongruentProof_gapWord(uint64_t v_x_444_, uint64_t v_y_445_){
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
COPULL_Q_l_QldpcCongruentProof_distanceWord uint64_t l_QldpcCongruentProof_distanceWord(uint64_t v_x_463_, uint64_t v_y_464_, uint64_t v_u_465_, uint64_t v_v_466_){
_start:
{
uint64_t v_a_467_; uint64_t v_b_468_; uint64_t v___x_469_; uint64_t v___x_470_; uint64_t v___x_471_; 
v_a_467_ = l_QldpcCongruentProof_gapWord(v_x_463_, v_u_465_);
v_b_468_ = l_QldpcCongruentProof_gapWord(v_y_464_, v_v_466_);
v___x_469_ = lean_uint64_mul(v_a_467_, v_a_467_);
v___x_470_ = lean_uint64_mul(v_b_468_, v_b_468_);
v___x_471_ = lean_uint64_add(v___x_469_, v___x_470_);
return v___x_471_;
}
}
COPULL_Q_l_QldpcCongruentProof_stepCount uint64_t l_QldpcCongruentProof_stepCount(uint64_t v_s_236_, uint64_t v_a_237_){
_start:
{
uint64_t v___x_238_; 
v___x_238_ = lean_uint64_add(v_s_236_, v_a_237_);
return v___x_238_;
}
}
COPULL_Q_l_QldpcCongruentProof_stepWord uint64_t l_QldpcCongruentProof_stepWord(uint64_t v_s_87_, uint64_t v_x_88_, uint64_t v_z_89_, uint64_t v_u_90_, uint64_t v_v_91_){
_start:
{
uint8_t v___x_92_; uint64_t v___x_93_; uint8_t v___x_94_; uint64_t v___x_95_; uint8_t v___x_96_; uint64_t v___x_97_; uint64_t v___x_98_; uint8_t v___x_99_; uint64_t v___x_100_; uint8_t v___x_101_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v___x_104_; uint64_t v___x_105_; 
v___x_92_ = l_QldpcCongruentProof_flag(v_s_87_);
v___x_93_ = l_QldpcCongruentProof_bit(v___x_92_);
v___x_94_ = l_QldpcCongruentProof_flag(v_x_88_);
v___x_95_ = l_QldpcCongruentProof_bit(v___x_94_);
v___x_96_ = l_QldpcCongruentProof_flag(v_v_91_);
v___x_97_ = l_QldpcCongruentProof_bit(v___x_96_);
v___x_98_ = lean_uint64_mul(v___x_95_, v___x_97_);
v___x_99_ = l_QldpcCongruentProof_flag(v_z_89_);
v___x_100_ = l_QldpcCongruentProof_bit(v___x_99_);
v___x_101_ = l_QldpcCongruentProof_flag(v_u_90_);
v___x_102_ = l_QldpcCongruentProof_bit(v___x_101_);
v___x_103_ = lean_uint64_mul(v___x_100_, v___x_102_);
v___x_104_ = l_QldpcCongruentProof_mix(v___x_98_, v___x_103_);
v___x_105_ = l_QldpcCongruentProof_mix(v___x_93_, v___x_104_);
return v___x_105_;
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
