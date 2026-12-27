/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Lean 4.36.0 proofs at https://github.com/copull-ai/proofs */
/* Fixed scalar checks with the required integer operations. */
#include <stdint.h>
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
static inline uint8_t l_Corner_sense(uint64_t v_x_1032_);
static inline uint8_t l_Corner_sameBit(uint8_t v_x_323_, uint8_t v_y_324_);
static inline uint8_t l_Corner_differentBit(uint8_t v_x_332_, uint8_t v_y_333_);
static inline uint8_t l_Corner_middle(uint8_t v_a_352_, uint8_t v_b_353_, uint8_t v_d_354_, uint8_t v_f_355_);
static inline uint8_t l_Corner_shared(uint8_t v_a_371_, uint8_t v_b_372_, uint8_t v_c_373_, uint8_t v_d_374_, uint8_t v_e_375_, uint8_t v_f_376_);
static inline uint64_t l_Corner_drive(uint8_t v_b_1041_);
static inline uint64_t l_Corner_leftPort(uint64_t v_a_1153_, uint64_t v_b_1154_, uint64_t v_c_1155_, uint64_t v_d_1156_, uint64_t v_e_1157_, uint64_t v_f_1158_);
static inline uint64_t l_Corner_rightPort(uint64_t v_g_1181_, uint64_t v_h_1182_, uint64_t v_c_1183_, uint64_t v_d_1184_, uint64_t v_e_1185_, uint64_t v_f_1186_);
static inline uint64_t l_Corner_bank(uint64_t v_h_1213_);
static inline uint8_t l_Corner_signature(uint8_t v_a_393_, uint8_t v_b_394_, uint8_t v_c_395_, uint8_t v_d_396_, uint8_t v_e_397_, uint8_t v_f_398_, uint8_t v_u_399_, uint8_t v_v_400_, uint8_t v_w_401_, uint8_t v_z_402_);
static inline uint8_t l_Corner_probe(uint8_t v_a_441_, uint8_t v_b_442_, uint8_t v_c_443_, uint8_t v_d_444_, uint8_t v_e_445_, uint8_t v_f_446_, uint8_t v_i_447_, uint8_t v_j_448_, uint8_t v_k_449_, uint8_t v_l_450_, uint8_t v_m_451_, uint8_t v_n_452_);
static inline uint8_t l_Corner_branch(uint8_t v_a_713_, uint8_t v_b_714_, uint8_t v_c_715_, uint8_t v_d_716_, uint8_t v_e_717_, uint8_t v_f_718_, uint8_t v_g_719_, uint8_t v_h_720_, uint8_t v_i_721_, uint8_t v_j_722_, uint8_t v_k_723_, uint8_t v_l_724_, uint8_t v_m_725_, uint8_t v_n_726_, uint8_t v_o_727_, uint8_t v_p_728_);
static inline uint8_t l_Corner_output(uint8_t v_a_766_, uint8_t v_b_767_, uint8_t v_c_768_, uint8_t v_d_769_, uint8_t v_e_770_, uint8_t v_f_771_, uint8_t v_g_772_, uint8_t v_h_773_, uint8_t v_i_774_, uint8_t v_j_775_, uint8_t v_k_776_, uint8_t v_l_777_, uint8_t v_m_778_, uint8_t v_n_779_, uint8_t v_o_780_, uint8_t v_p_781_);
static inline uint64_t l_Corner_query(uint64_t v_a_1085_, uint64_t v_b_1086_, uint64_t v_c_1087_, uint64_t v_d_1088_, uint64_t v_e_1089_, uint64_t v_f_1090_, uint64_t v_g_1091_, uint64_t v_h_1092_, uint64_t v_i_1093_, uint64_t v_j_1094_, uint64_t v_k_1095_, uint64_t v_l_1096_, uint64_t v_m_1097_, uint64_t v_n_1098_, uint64_t v_o_1099_, uint64_t v_p_1100_);
static inline uint64_t l_Corner_selectPin(uint64_t v_a_1221_, uint64_t v_b_1222_, uint64_t v_c_1223_, uint64_t v_d_1224_, uint64_t v_e_1225_, uint64_t v_f_1226_, uint64_t v_g_1227_, uint64_t v_h_1228_, uint64_t v_i_1229_, uint64_t v_j_1230_, uint64_t v_k_1231_, uint64_t v_l_1232_, uint64_t v_m_1233_, uint64_t v_n_1234_, uint64_t v_o_1235_, uint64_t v_p_1236_);
static inline uint8_t l_Corner_sense(uint64_t v_x_1032_){
_start:
{
uint64_t v___x_1033_; uint8_t v___x_1034_; 
v___x_1033_ = 1ULL;
v___x_1034_ = lean_uint64_dec_lt(v_x_1032_, v___x_1033_);
if (v___x_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = 1;
return v___x_1035_;
}
else
{
uint8_t v___x_1036_; 
v___x_1036_ = 0;
return v___x_1036_;
}
}
}
static inline uint8_t l_Corner_sameBit(uint8_t v_x_323_, uint8_t v_y_324_){
_start:
{
if (v_x_323_ == 0)
{
if (v_y_324_ == 0)
{
uint8_t v___x_325_; 
v___x_325_ = 1;
return v___x_325_;
}
else
{
return v_x_323_;
}
}
else
{
return v_y_324_;
}
}
}
static inline uint8_t l_Corner_differentBit(uint8_t v_x_332_, uint8_t v_y_333_){
_start:
{
if (v_x_332_ == 0)
{
return v_y_333_;
}
else
{
if (v_y_333_ == 0)
{
return v_x_332_;
}
else
{
uint8_t v___x_334_; 
v___x_334_ = 0;
return v___x_334_;
}
}
}
}
static inline uint8_t l_Corner_middle(uint8_t v_a_352_, uint8_t v_b_353_, uint8_t v_d_354_, uint8_t v_f_355_){
_start:
{
uint8_t v___x_356_; uint8_t v___x_357_; 
v___x_356_ = l_Corner_differentBit(v_d_354_, v_f_355_);
v___x_357_ = l_Corner_differentBit(v_a_352_, v_f_355_);
if (v___x_357_ == 0)
{
uint8_t v___x_358_; 
v___x_358_ = l_Corner_differentBit(v___x_356_, v___x_357_);
return v___x_358_;
}
else
{
uint8_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = l_Corner_differentBit(v_b_353_, v_d_354_);
v___x_360_ = l_Corner_differentBit(v___x_356_, v___x_359_);
return v___x_360_;
}
}
}
static inline uint8_t l_Corner_shared(uint8_t v_a_371_, uint8_t v_b_372_, uint8_t v_c_373_, uint8_t v_d_374_, uint8_t v_e_375_, uint8_t v_f_376_){
_start:
{
uint8_t v___x_377_; 
v___x_377_ = l_Corner_sameBit(v_c_373_, v_e_375_);
if (v___x_377_ == 0)
{
return v_e_375_;
}
else
{
uint8_t v___x_378_; 
v___x_378_ = l_Corner_middle(v_a_371_, v_b_372_, v_d_374_, v_f_376_);
return v___x_378_;
}
}
}
static inline uint64_t l_Corner_drive(uint8_t v_b_1041_){
_start:
{
if (v_b_1041_ == 0)
{
uint64_t v___x_1042_; 
v___x_1042_ = 0ULL;
return v___x_1042_;
}
else
{
uint64_t v___x_1043_; 
v___x_1043_ = 1ULL;
return v___x_1043_;
}
}
}
static inline uint64_t l_Corner_leftPort(uint64_t v_a_1153_, uint64_t v_b_1154_, uint64_t v_c_1155_, uint64_t v_d_1156_, uint64_t v_e_1157_, uint64_t v_f_1158_){
_start:
{
uint8_t v___x_1159_; uint8_t v___x_1160_; uint8_t v___x_1161_; uint8_t v___x_1162_; uint8_t v___x_1163_; uint8_t v___x_1164_; uint8_t v___x_1165_; uint64_t v___x_1166_; 
v___x_1159_ = l_Corner_sense(v_a_1153_);
v___x_1160_ = l_Corner_sense(v_b_1154_);
v___x_1161_ = l_Corner_sense(v_c_1155_);
v___x_1162_ = l_Corner_sense(v_d_1156_);
v___x_1163_ = l_Corner_sense(v_e_1157_);
v___x_1164_ = l_Corner_sense(v_f_1158_);
v___x_1165_ = l_Corner_shared(v___x_1159_, v___x_1160_, v___x_1161_, v___x_1162_, v___x_1163_, v___x_1164_);
v___x_1166_ = l_Corner_drive(v___x_1165_);
return v___x_1166_;
}
}
static inline uint64_t l_Corner_rightPort(uint64_t v_g_1181_, uint64_t v_h_1182_, uint64_t v_c_1183_, uint64_t v_d_1184_, uint64_t v_e_1185_, uint64_t v_f_1186_){
_start:
{
uint8_t v___x_1187_; uint8_t v___x_1188_; uint8_t v___y_1190_; uint8_t v___x_1196_; 
v___x_1187_ = l_Corner_sense(v_g_1181_);
v___x_1188_ = l_Corner_sense(v_h_1182_);
v___x_1196_ = l_Corner_sense(v_c_1183_);
if (v___x_1196_ == 0)
{
uint8_t v___x_1197_; 
v___x_1197_ = 1;
v___y_1190_ = v___x_1197_;
goto v___jp_1189_;
}
else
{
uint8_t v___x_1198_; 
v___x_1198_ = 0;
v___y_1190_ = v___x_1198_;
goto v___jp_1189_;
}
v___jp_1189_:
{
uint8_t v___x_1191_; uint8_t v___x_1192_; uint8_t v___x_1193_; uint8_t v___x_1194_; uint64_t v___x_1195_; 
v___x_1191_ = l_Corner_sense(v_d_1184_);
v___x_1192_ = l_Corner_sense(v_e_1185_);
v___x_1193_ = l_Corner_sense(v_f_1186_);
v___x_1194_ = l_Corner_shared(v___x_1187_, v___x_1188_, v___y_1190_, v___x_1191_, v___x_1192_, v___x_1193_);
v___x_1195_ = l_Corner_drive(v___x_1194_);
return v___x_1195_;
}
}
}
static inline uint64_t l_Corner_bank(uint64_t v_h_1213_){
_start:
{
uint8_t v___x_1214_; 
v___x_1214_ = l_Corner_sense(v_h_1213_);
if (v___x_1214_ == 0)
{
uint64_t v___x_1215_; 
v___x_1215_ = 1ULL;
return v___x_1215_;
}
else
{
uint64_t v___x_1216_; 
v___x_1216_ = 0ULL;
return v___x_1216_;
}
}
}
static inline uint8_t l_Corner_signature(uint8_t v_a_393_, uint8_t v_b_394_, uint8_t v_c_395_, uint8_t v_d_396_, uint8_t v_e_397_, uint8_t v_f_398_, uint8_t v_u_399_, uint8_t v_v_400_, uint8_t v_w_401_, uint8_t v_z_402_){
_start:
{
uint8_t v_mark_403_; uint8_t v___y_405_; uint8_t v_first_407_; uint8_t v_second_408_; uint8_t v_third_409_; uint8_t v___y_411_; uint8_t v___y_415_; 
v_mark_403_ = l_Corner_shared(v_a_393_, v_b_394_, v_c_395_, v_d_396_, v_e_397_, v_f_398_);
v_first_407_ = l_Corner_sameBit(v_b_394_, v_d_396_);
v_second_408_ = l_Corner_sameBit(v_a_393_, v_f_398_);
v_third_409_ = l_Corner_sameBit(v_mark_403_, v_e_397_);
if (v_first_407_ == 0)
{
v___y_415_ = v_f_398_;
goto v___jp_414_;
}
else
{
v___y_415_ = v_a_393_;
goto v___jp_414_;
}
v___jp_404_:
{
if (v___y_405_ == 0)
{
return v___y_405_;
}
else
{
uint8_t v___x_406_; 
v___x_406_ = l_Corner_sameBit(v_mark_403_, v_z_402_);
return v___x_406_;
}
}
v___jp_410_:
{
if (v___y_411_ == 0)
{
return v___y_411_;
}
else
{
if (v_third_409_ == 0)
{
uint8_t v___x_412_; 
v___x_412_ = l_Corner_sameBit(v_e_397_, v_w_401_);
v___y_405_ = v___x_412_;
goto v___jp_404_;
}
else
{
uint8_t v___x_413_; 
v___x_413_ = l_Corner_sameBit(v_c_395_, v_w_401_);
v___y_405_ = v___x_413_;
goto v___jp_404_;
}
}
}
v___jp_414_:
{
uint8_t v___x_416_; 
v___x_416_ = l_Corner_sameBit(v___y_415_, v_u_399_);
if (v___x_416_ == 0)
{
return v___x_416_;
}
else
{
if (v_second_408_ == 0)
{
uint8_t v___x_417_; 
v___x_417_ = l_Corner_sameBit(v_d_396_, v_v_400_);
v___y_411_ = v___x_417_;
goto v___jp_410_;
}
else
{
uint8_t v___x_418_; 
v___x_418_ = l_Corner_sameBit(v_b_394_, v_v_400_);
v___y_411_ = v___x_418_;
goto v___jp_410_;
}
}
}
}
}
static inline uint8_t l_Corner_probe(uint8_t v_a_441_, uint8_t v_b_442_, uint8_t v_c_443_, uint8_t v_d_444_, uint8_t v_e_445_, uint8_t v_f_446_, uint8_t v_i_447_, uint8_t v_j_448_, uint8_t v_k_449_, uint8_t v_l_450_, uint8_t v_m_451_, uint8_t v_n_452_){
_start:
{
uint8_t v___y_454_; uint8_t v___y_455_; uint8_t v___y_456_; uint8_t v___y_460_; uint8_t v___y_461_; uint8_t v___y_465_; uint8_t v___x_467_; 
v___x_467_ = l_Corner_sameBit(v_b_442_, v_d_444_);
if (v___x_467_ == 0)
{
v___y_465_ = v_n_452_;
goto v___jp_464_;
}
else
{
v___y_465_ = v_i_447_;
goto v___jp_464_;
}
v___jp_453_:
{
uint8_t v___x_457_; uint8_t v___x_458_; 
v___x_457_ = l_Corner_shared(v_i_447_, v_j_448_, v_k_449_, v_l_450_, v_m_451_, v_n_452_);
v___x_458_ = l_Corner_signature(v_a_441_, v_b_442_, v_c_443_, v_d_444_, v_e_445_, v_f_446_, v___y_455_, v___y_454_, v___y_456_, v___x_457_);
return v___x_458_;
}
v___jp_459_:
{
uint8_t v___x_462_; uint8_t v___x_463_; 
v___x_462_ = l_Corner_shared(v_a_441_, v_b_442_, v_c_443_, v_d_444_, v_e_445_, v_f_446_);
v___x_463_ = l_Corner_sameBit(v___x_462_, v_e_445_);
if (v___x_463_ == 0)
{
v___y_454_ = v___y_461_;
v___y_455_ = v___y_460_;
v___y_456_ = v_m_451_;
goto v___jp_453_;
}
else
{
v___y_454_ = v___y_461_;
v___y_455_ = v___y_460_;
v___y_456_ = v_k_449_;
goto v___jp_453_;
}
}
v___jp_464_:
{
uint8_t v___x_466_; 
v___x_466_ = l_Corner_sameBit(v_a_441_, v_f_446_);
if (v___x_466_ == 0)
{
v___y_460_ = v___y_465_;
v___y_461_ = v_l_450_;
goto v___jp_459_;
}
else
{
v___y_460_ = v___y_465_;
v___y_461_ = v_j_448_;
goto v___jp_459_;
}
}
}
}
static inline uint8_t l_Corner_branch(uint8_t v_a_713_, uint8_t v_b_714_, uint8_t v_c_715_, uint8_t v_d_716_, uint8_t v_e_717_, uint8_t v_f_718_, uint8_t v_g_719_, uint8_t v_h_720_, uint8_t v_i_721_, uint8_t v_j_722_, uint8_t v_k_723_, uint8_t v_l_724_, uint8_t v_m_725_, uint8_t v_n_726_, uint8_t v_o_727_, uint8_t v_p_728_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = l_Corner_sameBit(v_g_719_, v_o_727_);
if (v___x_729_ == 0)
{
return v___x_729_;
}
else
{
uint8_t v___x_730_; 
v___x_730_ = l_Corner_sameBit(v_h_720_, v_p_728_);
if (v___x_730_ == 0)
{
return v___x_730_;
}
else
{
uint8_t v___x_731_; 
v___x_731_ = l_Corner_probe(v_a_713_, v_b_714_, v_c_715_, v_d_716_, v_e_717_, v_f_718_, v_i_721_, v_j_722_, v_k_723_, v_l_724_, v_m_725_, v_n_726_);
return v___x_731_;
}
}
}
}
static inline uint8_t l_Corner_output(uint8_t v_a_766_, uint8_t v_b_767_, uint8_t v_c_768_, uint8_t v_d_769_, uint8_t v_e_770_, uint8_t v_f_771_, uint8_t v_g_772_, uint8_t v_h_773_, uint8_t v_i_774_, uint8_t v_j_775_, uint8_t v_k_776_, uint8_t v_l_777_, uint8_t v_m_778_, uint8_t v_n_779_, uint8_t v_o_780_, uint8_t v_p_781_){
_start:
{
uint8_t v___x_782_; uint8_t v___x_783_; uint8_t v___y_785_; uint8_t v___y_786_; uint8_t v___y_789_; 
v___x_782_ = l_Corner_sameBit(v_c_768_, v_e_770_);
v___x_783_ = l_Corner_branch(v_a_766_, v_b_767_, v_c_768_, v_d_769_, v_e_770_, v_f_771_, v_g_772_, v_h_773_, v_i_774_, v_j_775_, v_k_776_, v_l_777_, v_m_778_, v_n_779_, v_o_780_, v_p_781_);
if (v_c_768_ == 0)
{
uint8_t v___x_792_; 
v___x_792_ = 1;
v___y_789_ = v___x_792_;
goto v___jp_788_;
}
else
{
uint8_t v___x_793_; 
v___x_793_ = 0;
v___y_789_ = v___x_793_;
goto v___jp_788_;
}
v___jp_784_:
{
if (v___x_782_ == 0)
{
uint8_t v___x_787_; 
v___x_787_ = l_Corner_branch(v_g_772_, v_h_773_, v___y_785_, v_d_769_, v_e_770_, v_f_771_, v_a_766_, v_b_767_, v_o_780_, v_p_781_, v___y_786_, v_l_777_, v_m_778_, v_n_779_, v_i_774_, v_j_775_);
return v___x_787_;
}
else
{
return v___x_783_;
}
}
v___jp_788_:
{
if (v_k_776_ == 0)
{
uint8_t v___x_790_; 
v___x_790_ = 1;
v___y_785_ = v___y_789_;
v___y_786_ = v___x_790_;
goto v___jp_784_;
}
else
{
uint8_t v___x_791_; 
v___x_791_ = 0;
v___y_785_ = v___y_789_;
v___y_786_ = v___x_791_;
goto v___jp_784_;
}
}
}
}
static inline uint64_t l_Corner_query(uint64_t v_a_1085_, uint64_t v_b_1086_, uint64_t v_c_1087_, uint64_t v_d_1088_, uint64_t v_e_1089_, uint64_t v_f_1090_, uint64_t v_g_1091_, uint64_t v_h_1092_, uint64_t v_i_1093_, uint64_t v_j_1094_, uint64_t v_k_1095_, uint64_t v_l_1096_, uint64_t v_m_1097_, uint64_t v_n_1098_, uint64_t v_o_1099_, uint64_t v_p_1100_){
_start:
{
uint8_t v___x_1101_; uint8_t v___x_1102_; uint8_t v___x_1103_; uint8_t v___x_1104_; uint8_t v___x_1105_; uint8_t v___x_1106_; uint8_t v___x_1107_; uint8_t v___x_1108_; uint8_t v___x_1109_; uint8_t v___x_1110_; uint8_t v___x_1111_; uint8_t v___x_1112_; uint8_t v___x_1113_; uint8_t v___x_1114_; uint8_t v___x_1115_; uint8_t v___x_1116_; uint8_t v___x_1117_; uint64_t v___x_1118_; 
v___x_1101_ = l_Corner_sense(v_a_1085_);
v___x_1102_ = l_Corner_sense(v_b_1086_);
v___x_1103_ = l_Corner_sense(v_c_1087_);
v___x_1104_ = l_Corner_sense(v_d_1088_);
v___x_1105_ = l_Corner_sense(v_e_1089_);
v___x_1106_ = l_Corner_sense(v_f_1090_);
v___x_1107_ = l_Corner_sense(v_g_1091_);
v___x_1108_ = l_Corner_sense(v_h_1092_);
v___x_1109_ = l_Corner_sense(v_i_1093_);
v___x_1110_ = l_Corner_sense(v_j_1094_);
v___x_1111_ = l_Corner_sense(v_k_1095_);
v___x_1112_ = l_Corner_sense(v_l_1096_);
v___x_1113_ = l_Corner_sense(v_m_1097_);
v___x_1114_ = l_Corner_sense(v_n_1098_);
v___x_1115_ = l_Corner_sense(v_o_1099_);
v___x_1116_ = l_Corner_sense(v_p_1100_);
v___x_1117_ = l_Corner_output(v___x_1101_, v___x_1102_, v___x_1103_, v___x_1104_, v___x_1105_, v___x_1106_, v___x_1107_, v___x_1108_, v___x_1109_, v___x_1110_, v___x_1111_, v___x_1112_, v___x_1113_, v___x_1114_, v___x_1115_, v___x_1116_);
v___x_1118_ = l_Corner_drive(v___x_1117_);
return v___x_1118_;
}
}
static inline uint64_t l_Corner_selectPin(uint64_t v_a_1221_, uint64_t v_b_1222_, uint64_t v_c_1223_, uint64_t v_d_1224_, uint64_t v_e_1225_, uint64_t v_f_1226_, uint64_t v_g_1227_, uint64_t v_h_1228_, uint64_t v_i_1229_, uint64_t v_j_1230_, uint64_t v_k_1231_, uint64_t v_l_1232_, uint64_t v_m_1233_, uint64_t v_n_1234_, uint64_t v_o_1235_, uint64_t v_p_1236_){
_start:
{
uint64_t v___x_1237_; uint64_t v___x_1238_; 
v___x_1237_ = l_Corner_bank(v_h_1228_);
v___x_1238_ = l_Corner_query(v_a_1221_, v_b_1222_, v_c_1223_, v_d_1224_, v_e_1225_, v_f_1226_, v_g_1227_, v___x_1237_, v_i_1229_, v_j_1230_, v_k_1231_, v_l_1232_, v_m_1233_, v_n_1234_, v_o_1235_, v_p_1236_);
return v___x_1238_;
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
