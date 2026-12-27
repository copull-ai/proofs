/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Lean 4.36.0 proofs at https://github.com/copull-ai/proofs */
/* Fixed scalar checks with the required integer operations. */
#include <stdint.h>
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
static inline uint8_t l_Limits_leftOnly(uint8_t v_a_108_, uint8_t v_b_109_);
static inline uint8_t l_Limits_together(uint8_t v_a_126_, uint8_t v_b_127_);
static inline uint8_t l_Limits_neither(uint8_t v_a_98_, uint8_t v_b_99_);
static inline uint8_t l_Limits_rightOnly(uint8_t v_a_117_, uint8_t v_b_118_);
static inline uint8_t l_Limits_either(uint8_t v_a_134_, uint8_t v_b_135_);
static inline uint8_t l_Limits_controlCell0(uint8_t v_x0_152_, uint8_t v_x1_153_, uint8_t v_x2_154_, uint8_t v_x3_155_, uint8_t v_x4_156_);
static inline uint8_t l_Limits_controlCell1(uint8_t v_x0_184_, uint8_t v_x1_185_, uint8_t v_x2_186_, uint8_t v_x3_187_, uint8_t v_x4_188_);
static inline uint8_t l_Limits_controlCell2(uint8_t v_x0_216_, uint8_t v_x1_217_, uint8_t v_x2_218_, uint8_t v_x3_219_, uint8_t v_x4_220_);
static inline uint8_t l_Limits_controlCell3(uint8_t v_x0_247_, uint8_t v_x1_248_, uint8_t v_x2_249_, uint8_t v_x3_250_, uint8_t v_x4_251_);
static inline uint8_t l_Limits_controlCell4(uint8_t v_x0_279_, uint8_t v_x1_280_, uint8_t v_x2_281_, uint8_t v_x3_282_, uint8_t v_x4_283_, uint8_t v_x5_284_, uint8_t v_x6_285_);
static inline uint8_t l_Limits_controlCell5(uint8_t v_x1_324_, uint8_t v_x2_325_, uint8_t v_x3_326_, uint8_t v_x4_327_, uint8_t v_x6_328_);
static inline uint8_t l_Limits_controlCell6(uint8_t v_x0_354_, uint8_t v_x1_355_, uint8_t v_x2_356_, uint8_t v_x3_357_, uint8_t v_x4_358_);
static inline uint8_t l_Limits_controlCell7(uint8_t v_x0_387_, uint8_t v_x1_388_, uint8_t v_x2_389_, uint8_t v_x3_390_, uint8_t v_x4_391_);
static inline uint8_t l_Limits_controlCell8(uint8_t v_x0_423_, uint8_t v_x1_424_, uint8_t v_x2_425_, uint8_t v_x3_426_, uint8_t v_x4_427_);
static inline uint8_t l_Limits_controlCell9(uint8_t v_x0_452_, uint8_t v_x1_453_, uint8_t v_x2_454_, uint8_t v_x3_455_, uint8_t v_x4_456_);
static inline uint8_t l_Limits_controlCell10(uint8_t v_x0_484_, uint8_t v_x1_485_, uint8_t v_x2_486_, uint8_t v_x3_487_, uint8_t v_x4_488_);
static inline uint8_t l_Limits_controlCell11(uint8_t v_x0_516_, uint8_t v_x1_517_, uint8_t v_x2_518_, uint8_t v_x3_519_, uint8_t v_x4_520_);
static inline uint8_t l_Limits_controlCell12(uint8_t v_x0_541_, uint8_t v_x1_542_, uint8_t v_x2_543_, uint8_t v_x3_544_, uint8_t v_x4_545_);
static inline uint8_t l_Limits_controlCell13(uint8_t v_x0_574_, uint8_t v_x2_575_, uint8_t v_x3_576_, uint8_t v_x4_577_);
static inline uint8_t l_Limits_controlCell14(uint8_t v_x0_594_, uint8_t v_x2_595_, uint8_t v_x3_596_, uint8_t v_x4_597_);
static inline uint8_t l_Limits_controlCell15(uint8_t v_x0_614_, uint8_t v_x1_615_, uint8_t v_x2_616_, uint8_t v_x3_617_, uint8_t v_x4_618_);
static inline uint8_t l_Limits_controlCell16(uint8_t v_x0_639_, uint8_t v_x1_640_, uint8_t v_x2_641_, uint8_t v_x3_642_, uint8_t v_x4_643_);
static inline uint8_t l_Limits_controlCell17(uint8_t v_x0_664_, uint8_t v_x1_665_, uint8_t v_x2_666_, uint8_t v_x3_667_, uint8_t v_x4_668_);
static inline uint8_t l_Limits_controlCell18(uint8_t v_x0_689_, uint8_t v_x1_690_, uint8_t v_x2_691_, uint8_t v_x3_692_, uint8_t v_x4_693_);
static inline uint8_t l_Limits_controlCell19(uint8_t v_x2_714_, uint8_t v_x3_715_, uint8_t v_x4_716_);
static inline uint8_t l_Limits_controlCell20(uint8_t v_x0_729_, uint8_t v_x1_730_, uint8_t v_x2_731_, uint8_t v_x3_732_, uint8_t v_x4_733_, uint8_t v_x5_734_);
static inline uint8_t l_Limits_controlCell21(uint8_t v_x0_769_, uint8_t v_x1_770_, uint8_t v_x2_771_, uint8_t v_x3_772_, uint8_t v_x4_773_, uint8_t v_x5_774_, uint8_t v_x6_775_);
static inline uint8_t l_Limits_controlCell22(uint8_t v_x0_806_, uint8_t v_x1_807_, uint8_t v_x2_808_, uint8_t v_x3_809_, uint8_t v_x4_810_, uint8_t v_x5_811_, uint8_t v_x6_812_);
static inline uint8_t l_Limits_controlCell23(uint8_t v_x0_848_, uint8_t v_x1_849_, uint8_t v_x2_850_, uint8_t v_x3_851_, uint8_t v_x4_852_);
static inline uint8_t l_Limits_controlCell24(uint8_t v_x0_876_, uint8_t v_x1_877_, uint8_t v_x2_878_, uint8_t v_x3_879_, uint8_t v_x4_880_);
static inline uint8_t l_Limits_decoderCell(uint8_t v_x0_1172_, uint8_t v_x1_1173_, uint8_t v_x2_1174_, uint8_t v_x3_1175_, uint8_t v_x4_1176_, uint8_t v_x5_1177_, uint8_t v_x6_1178_, uint8_t v_x7_1179_);
static inline uint8_t l_Limits_tokenCell(uint8_t v_x0_1283_, uint8_t v_x1_1284_, uint8_t v_x2_1285_, uint8_t v_x3_1286_, uint8_t v_x4_1287_, uint8_t v_x5_1288_, uint8_t v_x6_1289_, uint8_t v_x7_1290_);
static inline uint8_t l_Limits_notBoth(uint8_t v_a_142_, uint8_t v_b_143_);
static inline uint8_t l_Limits_exponentCell(uint8_t v_x2_1399_, uint8_t v_x3_1400_, uint8_t v_x4_1401_, uint8_t v_x5_1402_, uint8_t v_x6_1403_, uint8_t v_x7_1404_, uint8_t v_x8_1405_, uint8_t v_x9_1406_, uint8_t v_00x10_1407_);
static inline uint8_t l_Limits_controllerCell(uint8_t v_x3_1523_, uint8_t v_x4_1524_, uint8_t v_x7_1525_, uint8_t v_x9_1526_, uint8_t v_00x12_1527_, uint8_t v_00x54_1528_, uint8_t v_00x129_1529_);
static uint8_t l_Limits_routeCell(uint8_t v_x0_1621_, uint8_t v_x1_1622_, uint8_t v_x2_1623_, uint8_t v_x3_1624_, uint8_t v_x4_1625_, uint8_t v_x5_1626_, uint8_t v_x6_1627_, uint8_t v_x7_1628_, uint8_t v_x8_1629_, uint8_t v_x9_1630_, uint8_t v_00x10_1631_, uint8_t v_00x11_1632_, uint8_t v_00x12_1633_, uint8_t v_00x13_1634_, uint8_t v_00x14_1635_, uint8_t v_00x15_1636_, uint8_t v_00x16_1637_, uint8_t v_00x17_1638_, uint8_t v_00x18_1639_, uint8_t v_00x19_1640_, uint8_t v_00x20_1641_, uint8_t v_00x21_1642_, uint8_t v_00x22_1643_, uint8_t v_00x23_1644_, uint8_t v_00x24_1645_, uint8_t v_00x25_1646_, uint8_t v_00x26_1647_, uint8_t v_00x27_1648_, uint8_t v_00x28_1649_, uint8_t v_00x29_1650_, uint8_t v_00x30_1651_, uint8_t v_00x31_1652_, uint8_t v_00x32_1653_, uint8_t v_00x33_1654_, uint8_t v_00x34_1655_, uint8_t v_00x35_1656_, uint8_t v_00x36_1657_, uint8_t v_00x37_1658_, uint8_t v_00x38_1659_, uint8_t v_00x39_1660_, uint8_t v_00x40_1661_, uint8_t v_00x41_1662_, uint8_t v_00x42_1663_, uint8_t v_00x43_1664_, uint8_t v_00x44_1665_, uint8_t v_00x45_1666_, uint8_t v_00x46_1667_, uint8_t v_00x47_1668_, uint8_t v_00x48_1669_, uint8_t v_00x49_1670_, uint8_t v_00x50_1671_, uint8_t v_00x51_1672_, uint8_t v_00x52_1673_, uint8_t v_00x53_1674_, uint8_t v_00x54_1675_, uint8_t v_00x55_1676_, uint8_t v_00x56_1677_, uint8_t v_00x57_1678_, uint8_t v_00x58_1679_, uint8_t v_00x59_1680_);
static inline uint8_t l_Limits_majority(uint8_t v_a_2703_, uint8_t v_b_2704_, uint8_t v_c_2705_);
static inline uint8_t l_Limits_differs(uint8_t v_a_47_, uint8_t v_b_48_);
static inline uint8_t l_Limits_leftOnly(uint8_t v_a_108_, uint8_t v_b_109_){
_start:
{
if (v_a_108_ == 0)
{
return v_a_108_;
}
else
{
if (v_b_109_ == 0)
{
return v_a_108_;
}
else
{
uint8_t v___x_110_; 
v___x_110_ = 0;
return v___x_110_;
}
}
}
}
static inline uint8_t l_Limits_together(uint8_t v_a_126_, uint8_t v_b_127_){
_start:
{
if (v_a_126_ == 0)
{
return v_a_126_;
}
else
{
return v_b_127_;
}
}
}
static inline uint8_t l_Limits_neither(uint8_t v_a_98_, uint8_t v_b_99_){
_start:
{
if (v_a_98_ == 0)
{
if (v_b_99_ == 0)
{
uint8_t v___x_100_; 
v___x_100_ = 1;
return v___x_100_;
}
else
{
return v_a_98_;
}
}
else
{
uint8_t v___x_101_; 
v___x_101_ = 0;
return v___x_101_;
}
}
}
static inline uint8_t l_Limits_rightOnly(uint8_t v_a_117_, uint8_t v_b_118_){
_start:
{
if (v_a_117_ == 0)
{
return v_b_118_;
}
else
{
uint8_t v___x_119_; 
v___x_119_ = 0;
return v___x_119_;
}
}
}
static inline uint8_t l_Limits_either(uint8_t v_a_134_, uint8_t v_b_135_){
_start:
{
if (v_a_134_ == 0)
{
return v_b_135_;
}
else
{
return v_a_134_;
}
}
}
static inline uint8_t l_Limits_controlCell0(uint8_t v_x0_152_, uint8_t v_x1_153_, uint8_t v_x2_154_, uint8_t v_x3_155_, uint8_t v_x4_156_){
_start:
{
uint8_t v_v7_157_; uint8_t v_v8_158_; uint8_t v_v9_159_; uint8_t v_v10_160_; uint8_t v_v11_161_; uint8_t v_v12_162_; uint8_t v_v13_163_; uint8_t v_v14_164_; uint8_t v_v15_165_; uint8_t v_v16_166_; uint8_t v_v17_167_; uint8_t v_v18_168_; uint8_t v_v19_169_; uint8_t v_v20_170_; uint8_t v_v21_171_; 
v_v7_157_ = l_Limits_leftOnly(v_x0_152_, v_x1_153_);
v_v8_158_ = l_Limits_together(v_x3_155_, v_x4_156_);
v_v9_159_ = l_Limits_together(v_v7_157_, v_v8_158_);
v_v10_160_ = l_Limits_together(v_x1_153_, v_x3_155_);
v_v11_161_ = l_Limits_together(v_x4_156_, v_v10_160_);
v_v12_162_ = l_Limits_neither(v_v9_159_, v_v11_161_);
v_v13_163_ = l_Limits_neither(v_x2_154_, v_v12_162_);
v_v14_164_ = l_Limits_rightOnly(v_x1_153_, v_x3_155_);
v_v15_165_ = l_Limits_together(v_x4_156_, v_v14_164_);
v_v16_166_ = l_Limits_neither(v_x3_155_, v_x4_156_);
v_v17_167_ = l_Limits_neither(v_v8_158_, v_v16_166_);
v_v18_168_ = l_Limits_leftOnly(v_x1_153_, v_v17_167_);
v_v19_169_ = l_Limits_neither(v_v15_165_, v_v18_168_);
v_v20_170_ = l_Limits_leftOnly(v_x2_154_, v_v19_169_);
v_v21_171_ = l_Limits_either(v_v13_163_, v_v20_170_);
return v_v21_171_;
}
}
static inline uint8_t l_Limits_controlCell1(uint8_t v_x0_184_, uint8_t v_x1_185_, uint8_t v_x2_186_, uint8_t v_x3_187_, uint8_t v_x4_188_){
_start:
{
uint8_t v_v8_189_; uint8_t v_v16_190_; uint8_t v_v22_191_; uint8_t v_v23_192_; uint8_t v_v24_193_; uint8_t v_v25_194_; uint8_t v_v26_195_; uint8_t v_v27_196_; uint8_t v_v28_197_; uint8_t v_v29_198_; uint8_t v_v30_199_; uint8_t v_v31_200_; uint8_t v_v32_201_; uint8_t v_v33_202_; uint8_t v_v34_203_; 
v_v8_189_ = l_Limits_together(v_x3_187_, v_x4_188_);
v_v16_190_ = l_Limits_neither(v_x3_187_, v_x4_188_);
v_v22_191_ = l_Limits_neither(v_x0_184_, v_v8_189_);
v_v23_192_ = l_Limits_neither(v_x0_184_, v_v22_191_);
v_v24_193_ = l_Limits_neither(v_x1_185_, v_v23_192_);
v_v25_194_ = l_Limits_neither(v_x3_187_, v_v16_190_);
v_v26_195_ = l_Limits_leftOnly(v_x1_185_, v_v25_194_);
v_v27_196_ = l_Limits_neither(v_v24_193_, v_v26_195_);
v_v28_197_ = l_Limits_neither(v_x2_186_, v_v27_196_);
v_v29_198_ = l_Limits_rightOnly(v_x3_187_, v_x4_188_);
v_v30_199_ = l_Limits_neither(v_x3_187_, v_v29_198_);
v_v31_200_ = l_Limits_leftOnly(v_x1_185_, v_v30_199_);
v_v32_201_ = l_Limits_leftOnly(v_x1_185_, v_v31_200_);
v_v33_202_ = l_Limits_leftOnly(v_x2_186_, v_v32_201_);
v_v34_203_ = l_Limits_neither(v_v28_197_, v_v33_202_);
return v_v34_203_;
}
}
static inline uint8_t l_Limits_controlCell2(uint8_t v_x0_216_, uint8_t v_x1_217_, uint8_t v_x2_218_, uint8_t v_x3_219_, uint8_t v_x4_220_){
_start:
{
uint8_t v_v8_221_; uint8_t v_v16_222_; uint8_t v_v17_223_; uint8_t v_v22_224_; uint8_t v_v23_225_; uint8_t v_v24_226_; uint8_t v_v35_227_; uint8_t v_v36_228_; uint8_t v_v37_229_; uint8_t v_v38_230_; uint8_t v_v39_231_; uint8_t v_v40_232_; uint8_t v_v41_233_; uint8_t v_v42_234_; 
v_v8_221_ = l_Limits_together(v_x3_219_, v_x4_220_);
v_v16_222_ = l_Limits_neither(v_x3_219_, v_x4_220_);
v_v17_223_ = l_Limits_neither(v_v8_221_, v_v16_222_);
v_v22_224_ = l_Limits_neither(v_x0_216_, v_v8_221_);
v_v23_225_ = l_Limits_neither(v_x0_216_, v_v22_224_);
v_v24_226_ = l_Limits_neither(v_x1_217_, v_v23_225_);
v_v35_227_ = l_Limits_neither(v_x0_216_, v_v17_223_);
v_v36_228_ = l_Limits_leftOnly(v_x3_219_, v_v8_221_);
v_v37_229_ = l_Limits_leftOnly(v_x0_216_, v_v36_228_);
v_v38_230_ = l_Limits_neither(v_v35_227_, v_v37_229_);
v_v39_231_ = l_Limits_leftOnly(v_x1_217_, v_v38_230_);
v_v40_232_ = l_Limits_neither(v_v24_226_, v_v39_231_);
v_v41_233_ = l_Limits_neither(v_x2_218_, v_v40_232_);
v_v42_234_ = l_Limits_neither(v_x2_218_, v_v41_233_);
return v_v42_234_;
}
}
static inline uint8_t l_Limits_controlCell3(uint8_t v_x0_247_, uint8_t v_x1_248_, uint8_t v_x2_249_, uint8_t v_x3_250_, uint8_t v_x4_251_){
_start:
{
uint8_t v_v8_252_; uint8_t v_v16_253_; uint8_t v_v17_254_; uint8_t v_v25_255_; uint8_t v_v26_256_; uint8_t v_v29_257_; uint8_t v_v43_258_; uint8_t v_v44_259_; uint8_t v_v45_260_; uint8_t v_v46_261_; uint8_t v_v47_262_; uint8_t v_v48_263_; uint8_t v_v49_264_; uint8_t v_v50_265_; uint8_t v_v51_266_; 
v_v8_252_ = l_Limits_together(v_x3_250_, v_x4_251_);
v_v16_253_ = l_Limits_neither(v_x3_250_, v_x4_251_);
v_v17_254_ = l_Limits_neither(v_v8_252_, v_v16_253_);
v_v25_255_ = l_Limits_neither(v_x3_250_, v_v16_253_);
v_v26_256_ = l_Limits_leftOnly(v_x1_248_, v_v25_255_);
v_v29_257_ = l_Limits_rightOnly(v_x3_250_, v_x4_251_);
v_v43_258_ = l_Limits_neither(v_x0_247_, v_x3_250_);
v_v44_259_ = l_Limits_rightOnly(v_v29_257_, v_v43_258_);
v_v45_260_ = l_Limits_leftOnly(v_x0_247_, v_v17_254_);
v_v46_261_ = l_Limits_neither(v_v44_259_, v_v45_260_);
v_v47_262_ = l_Limits_neither(v_x1_248_, v_v46_261_);
v_v48_263_ = l_Limits_neither(v_v26_256_, v_v47_262_);
v_v49_264_ = l_Limits_neither(v_x2_249_, v_v48_263_);
v_v50_265_ = l_Limits_leftOnly(v_x2_249_, v_v25_255_);
v_v51_266_ = l_Limits_neither(v_v49_264_, v_v50_265_);
return v_v51_266_;
}
}
static inline uint8_t l_Limits_controlCell4(uint8_t v_x0_279_, uint8_t v_x1_280_, uint8_t v_x2_281_, uint8_t v_x3_282_, uint8_t v_x4_283_, uint8_t v_x5_284_, uint8_t v_x6_285_){
_start:
{
uint8_t v_v8_286_; uint8_t v_v16_287_; uint8_t v_v25_288_; uint8_t v_v52_289_; uint8_t v_v53_290_; uint8_t v_v54_291_; uint8_t v_v55_292_; uint8_t v_v56_293_; uint8_t v_v57_294_; uint8_t v_v58_295_; uint8_t v_v59_296_; uint8_t v_v60_297_; uint8_t v_v61_298_; uint8_t v_v62_299_; uint8_t v_v63_300_; uint8_t v_v64_301_; uint8_t v_v65_302_; uint8_t v_v66_303_; uint8_t v_v67_304_; uint8_t v_v68_305_; uint8_t v_v69_306_; uint8_t v_v70_307_; 
v_v8_286_ = l_Limits_together(v_x3_282_, v_x4_283_);
v_v16_287_ = l_Limits_neither(v_x3_282_, v_x4_283_);
v_v25_288_ = l_Limits_neither(v_x3_282_, v_v16_287_);
v_v52_289_ = l_Limits_rightOnly(v_x0_279_, v_x3_282_);
v_v53_290_ = l_Limits_together(v_x4_283_, v_x5_284_);
v_v54_291_ = l_Limits_together(v_v52_289_, v_v53_290_);
v_v55_292_ = l_Limits_leftOnly(v_x3_282_, v_x6_285_);
v_v56_293_ = l_Limits_rightOnly(v_v8_286_, v_v55_292_);
v_v57_294_ = l_Limits_leftOnly(v_x3_282_, v_x5_284_);
v_v58_295_ = l_Limits_rightOnly(v_v8_286_, v_v57_294_);
v_v59_296_ = l_Limits_together(v_x3_282_, v_x5_284_);
v_v60_297_ = l_Limits_neither(v_v58_295_, v_v59_296_);
v_v61_298_ = l_Limits_leftOnly(v_x6_285_, v_v60_297_);
v_v62_299_ = l_Limits_neither(v_v56_293_, v_v61_298_);
v_v63_300_ = l_Limits_leftOnly(v_x0_279_, v_v62_299_);
v_v64_301_ = l_Limits_neither(v_v54_291_, v_v63_300_);
v_v65_302_ = l_Limits_leftOnly(v_x1_280_, v_v64_301_);
v_v66_303_ = l_Limits_neither(v_x2_281_, v_v65_302_);
v_v67_304_ = l_Limits_leftOnly(v_x0_279_, v_v25_288_);
v_v68_305_ = l_Limits_leftOnly(v_x0_279_, v_v67_304_);
v_v69_306_ = l_Limits_leftOnly(v_x2_281_, v_v68_305_);
v_v70_307_ = l_Limits_neither(v_v66_303_, v_v69_306_);
return v_v70_307_;
}
}
static inline uint8_t l_Limits_controlCell5(uint8_t v_x1_324_, uint8_t v_x2_325_, uint8_t v_x3_326_, uint8_t v_x4_327_, uint8_t v_x6_328_){
_start:
{
uint8_t v_v8_329_; uint8_t v_v16_330_; uint8_t v_v25_331_; uint8_t v_v26_332_; uint8_t v_v55_333_; uint8_t v_v56_334_; uint8_t v_v71_335_; uint8_t v_v72_336_; uint8_t v_v73_337_; uint8_t v_v74_338_; uint8_t v_v75_339_; uint8_t v_v76_340_; uint8_t v_v77_341_; 
v_v8_329_ = l_Limits_together(v_x3_326_, v_x4_327_);
v_v16_330_ = l_Limits_neither(v_x3_326_, v_x4_327_);
v_v25_331_ = l_Limits_neither(v_x3_326_, v_v16_330_);
v_v26_332_ = l_Limits_leftOnly(v_x1_324_, v_v25_331_);
v_v55_333_ = l_Limits_leftOnly(v_x3_326_, v_x6_328_);
v_v56_334_ = l_Limits_rightOnly(v_v8_329_, v_v55_333_);
v_v71_335_ = l_Limits_together(v_x3_326_, v_x6_328_);
v_v72_336_ = l_Limits_neither(v_v56_334_, v_v71_335_);
v_v73_337_ = l_Limits_leftOnly(v_x1_324_, v_v72_336_);
v_v74_338_ = l_Limits_neither(v_x2_325_, v_v73_337_);
v_v75_339_ = l_Limits_leftOnly(v_x1_324_, v_v26_332_);
v_v76_340_ = l_Limits_leftOnly(v_x2_325_, v_v75_339_);
v_v77_341_ = l_Limits_neither(v_v74_338_, v_v76_340_);
return v_v77_341_;
}
}
static inline uint8_t l_Limits_controlCell6(uint8_t v_x0_354_, uint8_t v_x1_355_, uint8_t v_x2_356_, uint8_t v_x3_357_, uint8_t v_x4_358_){
_start:
{
uint8_t v_v8_359_; uint8_t v_v16_360_; uint8_t v_v22_361_; uint8_t v_v29_362_; uint8_t v_v30_363_; uint8_t v_v78_364_; uint8_t v_v79_365_; uint8_t v_v80_366_; uint8_t v_v81_367_; uint8_t v_v82_368_; uint8_t v_v83_369_; uint8_t v_v84_370_; uint8_t v_v85_371_; uint8_t v_v86_372_; uint8_t v_v87_373_; uint8_t v_v88_374_; 
v_v8_359_ = l_Limits_together(v_x3_357_, v_x4_358_);
v_v16_360_ = l_Limits_neither(v_x3_357_, v_x4_358_);
v_v22_361_ = l_Limits_neither(v_x0_354_, v_v8_359_);
v_v29_362_ = l_Limits_rightOnly(v_x3_357_, v_x4_358_);
v_v30_363_ = l_Limits_neither(v_x3_357_, v_v29_362_);
v_v78_364_ = l_Limits_neither(v_x1_355_, v_v8_359_);
v_v79_365_ = l_Limits_rightOnly(v_v16_360_, v_v78_364_);
v_v80_366_ = l_Limits_rightOnly(v_v16_360_, v_v22_361_);
v_v81_367_ = l_Limits_leftOnly(v_x0_354_, v_v30_363_);
v_v82_368_ = l_Limits_neither(v_v80_366_, v_v81_367_);
v_v83_369_ = l_Limits_leftOnly(v_x1_355_, v_v82_368_);
v_v84_370_ = l_Limits_neither(v_v79_365_, v_v83_369_);
v_v85_371_ = l_Limits_neither(v_x2_356_, v_v84_370_);
v_v86_372_ = l_Limits_together(v_x2_356_, v_x3_357_);
v_v87_373_ = l_Limits_together(v_x4_358_, v_v86_372_);
v_v88_374_ = l_Limits_either(v_v85_371_, v_v87_373_);
return v_v88_374_;
}
}
static inline uint8_t l_Limits_controlCell7(uint8_t v_x0_387_, uint8_t v_x1_388_, uint8_t v_x2_389_, uint8_t v_x3_390_, uint8_t v_x4_391_){
_start:
{
uint8_t v_v7_392_; uint8_t v_v8_393_; uint8_t v_v9_394_; uint8_t v_v16_395_; uint8_t v_v17_396_; uint8_t v_v22_397_; uint8_t v_v23_398_; uint8_t v_v24_399_; uint8_t v_v29_400_; uint8_t v_v43_401_; uint8_t v_v44_402_; uint8_t v_v45_403_; uint8_t v_v46_404_; uint8_t v_v89_405_; uint8_t v_v90_406_; uint8_t v_v91_407_; uint8_t v_v92_408_; uint8_t v_v93_409_; uint8_t v_v94_410_; 
v_v7_392_ = l_Limits_leftOnly(v_x0_387_, v_x1_388_);
v_v8_393_ = l_Limits_together(v_x3_390_, v_x4_391_);
v_v9_394_ = l_Limits_together(v_v7_392_, v_v8_393_);
v_v16_395_ = l_Limits_neither(v_x3_390_, v_x4_391_);
v_v17_396_ = l_Limits_neither(v_v8_393_, v_v16_395_);
v_v22_397_ = l_Limits_neither(v_x0_387_, v_v8_393_);
v_v23_398_ = l_Limits_neither(v_x0_387_, v_v22_397_);
v_v24_399_ = l_Limits_neither(v_x1_388_, v_v23_398_);
v_v29_400_ = l_Limits_rightOnly(v_x3_390_, v_x4_391_);
v_v43_401_ = l_Limits_neither(v_x0_387_, v_x3_390_);
v_v44_402_ = l_Limits_rightOnly(v_v29_400_, v_v43_401_);
v_v45_403_ = l_Limits_leftOnly(v_x0_387_, v_v17_396_);
v_v46_404_ = l_Limits_neither(v_v44_402_, v_v45_403_);
v_v89_405_ = l_Limits_neither(v_x1_388_, v_x2_389_);
v_v90_406_ = l_Limits_rightOnly(v_v24_399_, v_v89_405_);
v_v91_407_ = l_Limits_leftOnly(v_x1_388_, v_v46_404_);
v_v92_408_ = l_Limits_neither(v_v9_394_, v_v91_407_);
v_v93_409_ = l_Limits_leftOnly(v_x2_389_, v_v92_408_);
v_v94_410_ = l_Limits_either(v_v90_406_, v_v93_409_);
return v_v94_410_;
}
}
static inline uint8_t l_Limits_controlCell8(uint8_t v_x0_423_, uint8_t v_x1_424_, uint8_t v_x2_425_, uint8_t v_x3_426_, uint8_t v_x4_427_){
_start:
{
uint8_t v_v8_428_; uint8_t v_v16_429_; uint8_t v_v17_430_; uint8_t v_v25_431_; uint8_t v_v95_432_; uint8_t v_v96_433_; uint8_t v_v97_434_; uint8_t v_v98_435_; uint8_t v_v99_436_; uint8_t v_v100_437_; uint8_t v_v101_438_; uint8_t v_v102_439_; 
v_v8_428_ = l_Limits_together(v_x3_426_, v_x4_427_);
v_v16_429_ = l_Limits_neither(v_x3_426_, v_x4_427_);
v_v17_430_ = l_Limits_neither(v_v8_428_, v_v16_429_);
v_v25_431_ = l_Limits_neither(v_x3_426_, v_v16_429_);
v_v95_432_ = l_Limits_neither(v_x0_423_, v_v25_431_);
v_v96_433_ = l_Limits_neither(v_x0_423_, v_v95_432_);
v_v97_434_ = l_Limits_leftOnly(v_x1_424_, v_v96_433_);
v_v98_435_ = l_Limits_leftOnly(v_x1_424_, v_x2_425_);
v_v99_436_ = l_Limits_rightOnly(v_v97_434_, v_v98_435_);
v_v100_437_ = l_Limits_together(v_x1_424_, v_x2_425_);
v_v101_438_ = l_Limits_rightOnly(v_v17_430_, v_v100_437_);
v_v102_439_ = l_Limits_either(v_v99_436_, v_v101_438_);
return v_v102_439_;
}
}
static inline uint8_t l_Limits_controlCell9(uint8_t v_x0_452_, uint8_t v_x1_453_, uint8_t v_x2_454_, uint8_t v_x3_455_, uint8_t v_x4_456_){
_start:
{
uint8_t v_v8_457_; uint8_t v_v16_458_; uint8_t v_v25_459_; uint8_t v_v29_460_; uint8_t v_v30_461_; uint8_t v_v31_462_; uint8_t v_v32_463_; uint8_t v_v33_464_; uint8_t v_v78_465_; uint8_t v_v95_466_; uint8_t v_v96_467_; uint8_t v_v97_468_; uint8_t v_v103_469_; uint8_t v_v104_470_; uint8_t v_v105_471_; 
v_v8_457_ = l_Limits_together(v_x3_455_, v_x4_456_);
v_v16_458_ = l_Limits_neither(v_x3_455_, v_x4_456_);
v_v25_459_ = l_Limits_neither(v_x3_455_, v_v16_458_);
v_v29_460_ = l_Limits_rightOnly(v_x3_455_, v_x4_456_);
v_v30_461_ = l_Limits_neither(v_x3_455_, v_v29_460_);
v_v31_462_ = l_Limits_leftOnly(v_x1_453_, v_v30_461_);
v_v32_463_ = l_Limits_leftOnly(v_x1_453_, v_v31_462_);
v_v33_464_ = l_Limits_leftOnly(v_x2_454_, v_v32_463_);
v_v78_465_ = l_Limits_neither(v_x1_453_, v_v8_457_);
v_v95_466_ = l_Limits_neither(v_x0_452_, v_v25_459_);
v_v96_467_ = l_Limits_neither(v_x0_452_, v_v95_466_);
v_v97_468_ = l_Limits_leftOnly(v_x1_453_, v_v96_467_);
v_v103_469_ = l_Limits_neither(v_v78_465_, v_v97_468_);
v_v104_470_ = l_Limits_neither(v_x2_454_, v_v103_469_);
v_v105_471_ = l_Limits_neither(v_v33_464_, v_v104_470_);
return v_v105_471_;
}
}
static inline uint8_t l_Limits_controlCell10(uint8_t v_x0_484_, uint8_t v_x1_485_, uint8_t v_x2_486_, uint8_t v_x3_487_, uint8_t v_x4_488_){
_start:
{
uint8_t v_v8_489_; uint8_t v_v16_490_; uint8_t v_v25_491_; uint8_t v_v29_492_; uint8_t v_v30_493_; uint8_t v_v50_494_; uint8_t v_v52_495_; uint8_t v_v78_496_; uint8_t v_v79_497_; uint8_t v_v81_498_; uint8_t v_v106_499_; uint8_t v_v107_500_; uint8_t v_v108_501_; uint8_t v_v109_502_; uint8_t v_v110_503_; 
v_v8_489_ = l_Limits_together(v_x3_487_, v_x4_488_);
v_v16_490_ = l_Limits_neither(v_x3_487_, v_x4_488_);
v_v25_491_ = l_Limits_neither(v_x3_487_, v_v16_490_);
v_v29_492_ = l_Limits_rightOnly(v_x3_487_, v_x4_488_);
v_v30_493_ = l_Limits_neither(v_x3_487_, v_v29_492_);
v_v50_494_ = l_Limits_leftOnly(v_x2_486_, v_v25_491_);
v_v52_495_ = l_Limits_rightOnly(v_x0_484_, v_x3_487_);
v_v78_496_ = l_Limits_neither(v_x1_485_, v_v8_489_);
v_v79_497_ = l_Limits_rightOnly(v_v16_490_, v_v78_496_);
v_v81_498_ = l_Limits_leftOnly(v_x0_484_, v_v30_493_);
v_v106_499_ = l_Limits_neither(v_v52_495_, v_v81_498_);
v_v107_500_ = l_Limits_leftOnly(v_x1_485_, v_v106_499_);
v_v108_501_ = l_Limits_neither(v_x2_486_, v_v79_497_);
v_v109_502_ = l_Limits_rightOnly(v_v107_500_, v_v108_501_);
v_v110_503_ = l_Limits_neither(v_v50_494_, v_v109_502_);
return v_v110_503_;
}
}
static inline uint8_t l_Limits_controlCell11(uint8_t v_x0_516_, uint8_t v_x1_517_, uint8_t v_x2_518_, uint8_t v_x3_519_, uint8_t v_x4_520_){
_start:
{
uint8_t v_v29_521_; uint8_t v_v30_522_; uint8_t v_v111_523_; uint8_t v_v112_524_; uint8_t v_v113_525_; uint8_t v_v114_526_; uint8_t v_v115_527_; uint8_t v_v116_528_; 
v_v29_521_ = l_Limits_rightOnly(v_x3_519_, v_x4_520_);
v_v30_522_ = l_Limits_neither(v_x3_519_, v_v29_521_);
v_v111_523_ = l_Limits_neither(v_x0_516_, v_v30_522_);
v_v112_524_ = l_Limits_neither(v_x0_516_, v_v111_523_);
v_v113_525_ = l_Limits_neither(v_x1_517_, v_v112_524_);
v_v114_526_ = l_Limits_neither(v_x1_517_, v_v113_525_);
v_v115_527_ = l_Limits_neither(v_x2_518_, v_v114_526_);
v_v116_528_ = l_Limits_neither(v_x2_518_, v_v115_527_);
return v_v116_528_;
}
}
static inline uint8_t l_Limits_controlCell12(uint8_t v_x0_541_, uint8_t v_x1_542_, uint8_t v_x2_543_, uint8_t v_x3_544_, uint8_t v_x4_545_){
_start:
{
uint8_t v_v8_546_; uint8_t v_v29_547_; uint8_t v_v30_548_; uint8_t v_v31_549_; uint8_t v_v36_550_; uint8_t v_v52_551_; uint8_t v_v81_552_; uint8_t v_v106_553_; uint8_t v_v117_554_; uint8_t v_v118_555_; uint8_t v_v119_556_; uint8_t v_v120_557_; uint8_t v_v121_558_; uint8_t v_v122_559_; uint8_t v_v123_560_; uint8_t v_v124_561_; 
v_v8_546_ = l_Limits_together(v_x3_544_, v_x4_545_);
v_v29_547_ = l_Limits_rightOnly(v_x3_544_, v_x4_545_);
v_v30_548_ = l_Limits_neither(v_x3_544_, v_v29_547_);
v_v31_549_ = l_Limits_leftOnly(v_x1_542_, v_v30_548_);
v_v36_550_ = l_Limits_leftOnly(v_x3_544_, v_v8_546_);
v_v52_551_ = l_Limits_rightOnly(v_x0_541_, v_x3_544_);
v_v81_552_ = l_Limits_leftOnly(v_x0_541_, v_v30_548_);
v_v106_553_ = l_Limits_neither(v_v52_551_, v_v81_552_);
v_v117_554_ = l_Limits_neither(v_x1_542_, v_v106_553_);
v_v118_555_ = l_Limits_neither(v_v31_549_, v_v117_554_);
v_v119_556_ = l_Limits_neither(v_x2_543_, v_v118_555_);
v_v120_557_ = l_Limits_rightOnly(v_x1_542_, v_x4_545_);
v_v121_558_ = l_Limits_leftOnly(v_x1_542_, v_v36_550_);
v_v122_559_ = l_Limits_neither(v_v120_557_, v_v121_558_);
v_v123_560_ = l_Limits_leftOnly(v_x2_543_, v_v122_559_);
v_v124_561_ = l_Limits_either(v_v119_556_, v_v123_560_);
return v_v124_561_;
}
}
static inline uint8_t l_Limits_controlCell13(uint8_t v_x0_574_, uint8_t v_x2_575_, uint8_t v_x3_576_, uint8_t v_x4_577_){
_start:
{
uint8_t v_v29_578_; uint8_t v_v30_579_; uint8_t v_v81_580_; uint8_t v_v125_581_; uint8_t v_v126_582_; uint8_t v_v127_583_; 
v_v29_578_ = l_Limits_rightOnly(v_x3_576_, v_x4_577_);
v_v30_579_ = l_Limits_neither(v_x3_576_, v_v29_578_);
v_v81_580_ = l_Limits_leftOnly(v_x0_574_, v_v30_579_);
v_v125_581_ = l_Limits_leftOnly(v_x0_574_, v_v81_580_);
v_v126_582_ = l_Limits_leftOnly(v_x2_575_, v_v125_581_);
v_v127_583_ = l_Limits_leftOnly(v_x2_575_, v_v126_582_);
return v_v127_583_;
}
}
static inline uint8_t l_Limits_controlCell14(uint8_t v_x0_594_, uint8_t v_x2_595_, uint8_t v_x3_596_, uint8_t v_x4_597_){
_start:
{
uint8_t v_v29_598_; uint8_t v_v30_599_; uint8_t v_v111_600_; uint8_t v_v112_601_; uint8_t v_v128_602_; uint8_t v_v129_603_; 
v_v29_598_ = l_Limits_rightOnly(v_x3_596_, v_x4_597_);
v_v30_599_ = l_Limits_neither(v_x3_596_, v_v29_598_);
v_v111_600_ = l_Limits_neither(v_x0_594_, v_v30_599_);
v_v112_601_ = l_Limits_neither(v_x0_594_, v_v111_600_);
v_v128_602_ = l_Limits_leftOnly(v_x2_595_, v_v112_601_);
v_v129_603_ = l_Limits_leftOnly(v_x2_595_, v_v128_602_);
return v_v129_603_;
}
}
static inline uint8_t l_Limits_controlCell15(uint8_t v_x0_614_, uint8_t v_x1_615_, uint8_t v_x2_616_, uint8_t v_x3_617_, uint8_t v_x4_618_){
_start:
{
uint8_t v_v8_619_; uint8_t v_v36_620_; uint8_t v_v130_621_; uint8_t v_v131_622_; uint8_t v_v132_623_; uint8_t v_v133_624_; uint8_t v_v134_625_; uint8_t v_v135_626_; 
v_v8_619_ = l_Limits_together(v_x3_617_, v_x4_618_);
v_v36_620_ = l_Limits_leftOnly(v_x3_617_, v_v8_619_);
v_v130_621_ = l_Limits_neither(v_x0_614_, v_v36_620_);
v_v131_622_ = l_Limits_neither(v_x0_614_, v_v130_621_);
v_v132_623_ = l_Limits_neither(v_x1_615_, v_v131_622_);
v_v133_624_ = l_Limits_neither(v_x1_615_, v_v132_623_);
v_v134_625_ = l_Limits_leftOnly(v_x2_616_, v_v133_624_);
v_v135_626_ = l_Limits_leftOnly(v_x2_616_, v_v134_625_);
return v_v135_626_;
}
}
static inline uint8_t l_Limits_controlCell16(uint8_t v_x0_639_, uint8_t v_x1_640_, uint8_t v_x2_641_, uint8_t v_x3_642_, uint8_t v_x4_643_){
_start:
{
uint8_t v_v8_644_; uint8_t v_v36_645_; uint8_t v_v37_646_; uint8_t v_v136_647_; uint8_t v_v137_648_; uint8_t v_v138_649_; uint8_t v_v139_650_; uint8_t v_v140_651_; 
v_v8_644_ = l_Limits_together(v_x3_642_, v_x4_643_);
v_v36_645_ = l_Limits_leftOnly(v_x3_642_, v_v8_644_);
v_v37_646_ = l_Limits_leftOnly(v_x0_639_, v_v36_645_);
v_v136_647_ = l_Limits_leftOnly(v_x0_639_, v_v37_646_);
v_v137_648_ = l_Limits_neither(v_x1_640_, v_v136_647_);
v_v138_649_ = l_Limits_neither(v_x1_640_, v_v137_648_);
v_v139_650_ = l_Limits_leftOnly(v_x2_641_, v_v138_649_);
v_v140_651_ = l_Limits_leftOnly(v_x2_641_, v_v139_650_);
return v_v140_651_;
}
}
static inline uint8_t l_Limits_controlCell17(uint8_t v_x0_664_, uint8_t v_x1_665_, uint8_t v_x2_666_, uint8_t v_x3_667_, uint8_t v_x4_668_){
_start:
{
uint8_t v_v8_669_; uint8_t v_v36_670_; uint8_t v_v37_671_; uint8_t v_v136_672_; uint8_t v_v141_673_; uint8_t v_v142_674_; uint8_t v_v143_675_; uint8_t v_v144_676_; 
v_v8_669_ = l_Limits_together(v_x3_667_, v_x4_668_);
v_v36_670_ = l_Limits_leftOnly(v_x3_667_, v_v8_669_);
v_v37_671_ = l_Limits_leftOnly(v_x0_664_, v_v36_670_);
v_v136_672_ = l_Limits_leftOnly(v_x0_664_, v_v37_671_);
v_v141_673_ = l_Limits_leftOnly(v_x1_665_, v_v136_672_);
v_v142_674_ = l_Limits_leftOnly(v_x1_665_, v_v141_673_);
v_v143_675_ = l_Limits_leftOnly(v_x2_666_, v_v142_674_);
v_v144_676_ = l_Limits_leftOnly(v_x2_666_, v_v143_675_);
return v_v144_676_;
}
}
static inline uint8_t l_Limits_controlCell18(uint8_t v_x0_689_, uint8_t v_x1_690_, uint8_t v_x2_691_, uint8_t v_x3_692_, uint8_t v_x4_693_){
_start:
{
uint8_t v_v8_694_; uint8_t v_v36_695_; uint8_t v_v130_696_; uint8_t v_v131_697_; uint8_t v_v145_698_; uint8_t v_v146_699_; uint8_t v_v147_700_; uint8_t v_v148_701_; 
v_v8_694_ = l_Limits_together(v_x3_692_, v_x4_693_);
v_v36_695_ = l_Limits_leftOnly(v_x3_692_, v_v8_694_);
v_v130_696_ = l_Limits_neither(v_x0_689_, v_v36_695_);
v_v131_697_ = l_Limits_neither(v_x0_689_, v_v130_696_);
v_v145_698_ = l_Limits_leftOnly(v_x1_690_, v_v131_697_);
v_v146_699_ = l_Limits_leftOnly(v_x1_690_, v_v145_698_);
v_v147_700_ = l_Limits_leftOnly(v_x2_691_, v_v146_699_);
v_v148_701_ = l_Limits_leftOnly(v_x2_691_, v_v147_700_);
return v_v148_701_;
}
}
static inline uint8_t l_Limits_controlCell19(uint8_t v_x2_714_, uint8_t v_x3_715_, uint8_t v_x4_716_){
_start:
{
uint8_t v_v29_717_; uint8_t v_v30_718_; uint8_t v_v149_719_; uint8_t v_v150_720_; 
v_v29_717_ = l_Limits_rightOnly(v_x3_715_, v_x4_716_);
v_v30_718_ = l_Limits_neither(v_x3_715_, v_v29_717_);
v_v149_719_ = l_Limits_leftOnly(v_x2_714_, v_v30_718_);
v_v150_720_ = l_Limits_leftOnly(v_x2_714_, v_v149_719_);
return v_v150_720_;
}
}
static inline uint8_t l_Limits_controlCell20(uint8_t v_x0_729_, uint8_t v_x1_730_, uint8_t v_x2_731_, uint8_t v_x3_732_, uint8_t v_x4_733_, uint8_t v_x5_734_){
_start:
{
uint8_t v_v7_735_; uint8_t v_v8_736_; uint8_t v_v22_737_; uint8_t v_v23_738_; uint8_t v_v36_739_; uint8_t v_v37_740_; uint8_t v_v57_741_; uint8_t v_v58_742_; uint8_t v_v59_743_; uint8_t v_v60_744_; uint8_t v_v78_745_; uint8_t v_v151_746_; uint8_t v_v152_747_; uint8_t v_v153_748_; uint8_t v_v154_749_; uint8_t v_v155_750_; uint8_t v_v156_751_; uint8_t v_v157_752_; uint8_t v_v158_753_; uint8_t v_v159_754_; 
v_v7_735_ = l_Limits_leftOnly(v_x0_729_, v_x1_730_);
v_v8_736_ = l_Limits_together(v_x3_732_, v_x4_733_);
v_v22_737_ = l_Limits_neither(v_x0_729_, v_v8_736_);
v_v23_738_ = l_Limits_neither(v_x0_729_, v_v22_737_);
v_v36_739_ = l_Limits_leftOnly(v_x3_732_, v_v8_736_);
v_v37_740_ = l_Limits_leftOnly(v_x0_729_, v_v36_739_);
v_v57_741_ = l_Limits_leftOnly(v_x3_732_, v_x5_734_);
v_v58_742_ = l_Limits_rightOnly(v_v8_736_, v_v57_741_);
v_v59_743_ = l_Limits_together(v_x3_732_, v_x5_734_);
v_v60_744_ = l_Limits_neither(v_v58_742_, v_v59_743_);
v_v78_745_ = l_Limits_neither(v_x1_730_, v_v8_736_);
v_v151_746_ = l_Limits_together(v_x0_729_, v_x1_730_);
v_v152_747_ = l_Limits_rightOnly(v_v60_744_, v_v151_746_);
v_v153_748_ = l_Limits_leftOnly(v_v7_735_, v_v37_740_);
v_v154_749_ = l_Limits_neither(v_x2_731_, v_v153_748_);
v_v155_750_ = l_Limits_rightOnly(v_v152_747_, v_v154_749_);
v_v156_751_ = l_Limits_leftOnly(v_x1_730_, v_v23_738_);
v_v157_752_ = l_Limits_neither(v_v78_745_, v_v156_751_);
v_v158_753_ = l_Limits_leftOnly(v_x2_731_, v_v157_752_);
v_v159_754_ = l_Limits_neither(v_v155_750_, v_v158_753_);
return v_v159_754_;
}
}
static inline uint8_t l_Limits_controlCell21(uint8_t v_x0_769_, uint8_t v_x1_770_, uint8_t v_x2_771_, uint8_t v_x3_772_, uint8_t v_x4_773_, uint8_t v_x5_774_, uint8_t v_x6_775_){
_start:
{
uint8_t v_v8_776_; uint8_t v_v36_777_; uint8_t v_v37_778_; uint8_t v_v136_779_; uint8_t v_v137_780_; uint8_t v_v160_781_; uint8_t v_v161_782_; uint8_t v_v162_783_; uint8_t v_v163_784_; uint8_t v_v164_785_; uint8_t v_v165_786_; uint8_t v_v166_787_; uint8_t v_v167_788_; uint8_t v_v168_789_; 
v_v8_776_ = l_Limits_together(v_x3_772_, v_x4_773_);
v_v36_777_ = l_Limits_leftOnly(v_x3_772_, v_v8_776_);
v_v37_778_ = l_Limits_leftOnly(v_x0_769_, v_v36_777_);
v_v136_779_ = l_Limits_leftOnly(v_x0_769_, v_v37_778_);
v_v137_780_ = l_Limits_neither(v_x1_770_, v_v136_779_);
v_v160_781_ = l_Limits_together(v_x5_774_, v_v8_776_);
v_v161_782_ = l_Limits_neither(v_x6_775_, v_v160_781_);
v_v162_783_ = l_Limits_neither(v_x6_775_, v_v161_782_);
v_v163_784_ = l_Limits_leftOnly(v_x0_769_, v_v162_783_);
v_v164_785_ = l_Limits_leftOnly(v_x0_769_, v_v163_784_);
v_v165_786_ = l_Limits_leftOnly(v_x1_770_, v_v164_785_);
v_v166_787_ = l_Limits_neither(v_v137_780_, v_v165_786_);
v_v167_788_ = l_Limits_neither(v_x2_771_, v_v166_787_);
v_v168_789_ = l_Limits_neither(v_x2_771_, v_v167_788_);
return v_v168_789_;
}
}
static inline uint8_t l_Limits_controlCell22(uint8_t v_x0_806_, uint8_t v_x1_807_, uint8_t v_x2_808_, uint8_t v_x3_809_, uint8_t v_x4_810_, uint8_t v_x5_811_, uint8_t v_x6_812_){
_start:
{
uint8_t v_v8_813_; uint8_t v_v22_814_; uint8_t v_v23_815_; uint8_t v_v55_816_; uint8_t v_v56_817_; uint8_t v_v57_818_; uint8_t v_v58_819_; uint8_t v_v59_820_; uint8_t v_v60_821_; uint8_t v_v61_822_; uint8_t v_v62_823_; uint8_t v_v78_824_; uint8_t v_v151_825_; uint8_t v_v156_826_; uint8_t v_v157_827_; uint8_t v_v158_828_; uint8_t v_v169_829_; uint8_t v_v170_830_; uint8_t v_v171_831_; 
v_v8_813_ = l_Limits_together(v_x3_809_, v_x4_810_);
v_v22_814_ = l_Limits_neither(v_x0_806_, v_v8_813_);
v_v23_815_ = l_Limits_neither(v_x0_806_, v_v22_814_);
v_v55_816_ = l_Limits_leftOnly(v_x3_809_, v_x6_812_);
v_v56_817_ = l_Limits_rightOnly(v_v8_813_, v_v55_816_);
v_v57_818_ = l_Limits_leftOnly(v_x3_809_, v_x5_811_);
v_v58_819_ = l_Limits_rightOnly(v_v8_813_, v_v57_818_);
v_v59_820_ = l_Limits_together(v_x3_809_, v_x5_811_);
v_v60_821_ = l_Limits_neither(v_v58_819_, v_v59_820_);
v_v61_822_ = l_Limits_leftOnly(v_x6_812_, v_v60_821_);
v_v62_823_ = l_Limits_neither(v_v56_817_, v_v61_822_);
v_v78_824_ = l_Limits_neither(v_x1_807_, v_v8_813_);
v_v151_825_ = l_Limits_together(v_x0_806_, v_x1_807_);
v_v156_826_ = l_Limits_leftOnly(v_x1_807_, v_v23_815_);
v_v157_827_ = l_Limits_neither(v_v78_824_, v_v156_826_);
v_v158_828_ = l_Limits_leftOnly(v_x2_808_, v_v157_827_);
v_v169_829_ = l_Limits_rightOnly(v_v62_823_, v_v151_825_);
v_v170_830_ = l_Limits_neither(v_x2_808_, v_v169_829_);
v_v171_831_ = l_Limits_neither(v_v158_828_, v_v170_830_);
return v_v171_831_;
}
}
static inline uint8_t l_Limits_controlCell23(uint8_t v_x0_848_, uint8_t v_x1_849_, uint8_t v_x2_850_, uint8_t v_x3_851_, uint8_t v_x4_852_){
_start:
{
uint8_t v_v16_853_; uint8_t v_v25_854_; uint8_t v_v67_855_; uint8_t v_v68_856_; uint8_t v_v95_857_; uint8_t v_v96_858_; uint8_t v_v172_859_; uint8_t v_v173_860_; uint8_t v_v174_861_; uint8_t v_v175_862_; uint8_t v_v176_863_; 
v_v16_853_ = l_Limits_neither(v_x3_851_, v_x4_852_);
v_v25_854_ = l_Limits_neither(v_x3_851_, v_v16_853_);
v_v67_855_ = l_Limits_leftOnly(v_x0_848_, v_v25_854_);
v_v68_856_ = l_Limits_leftOnly(v_x0_848_, v_v67_855_);
v_v95_857_ = l_Limits_neither(v_x0_848_, v_v25_854_);
v_v96_858_ = l_Limits_neither(v_x0_848_, v_v95_857_);
v_v172_859_ = l_Limits_neither(v_x1_849_, v_v96_858_);
v_v173_860_ = l_Limits_leftOnly(v_x1_849_, v_v68_856_);
v_v174_861_ = l_Limits_neither(v_v172_859_, v_v173_860_);
v_v175_862_ = l_Limits_neither(v_x2_850_, v_v174_861_);
v_v176_863_ = l_Limits_neither(v_x2_850_, v_v175_862_);
return v_v176_863_;
}
}
static inline uint8_t l_Limits_controlCell24(uint8_t v_x0_876_, uint8_t v_x1_877_, uint8_t v_x2_878_, uint8_t v_x3_879_, uint8_t v_x4_880_){
_start:
{
uint8_t v_v16_881_; uint8_t v_v25_882_; uint8_t v_v67_883_; uint8_t v_v68_884_; uint8_t v_v177_885_; uint8_t v_v178_886_; uint8_t v_v179_887_; uint8_t v_v180_888_; 
v_v16_881_ = l_Limits_neither(v_x3_879_, v_x4_880_);
v_v25_882_ = l_Limits_neither(v_x3_879_, v_v16_881_);
v_v67_883_ = l_Limits_leftOnly(v_x0_876_, v_v25_882_);
v_v68_884_ = l_Limits_leftOnly(v_x0_876_, v_v67_883_);
v_v177_885_ = l_Limits_neither(v_x1_877_, v_v68_884_);
v_v178_886_ = l_Limits_neither(v_x1_877_, v_v177_885_);
v_v179_887_ = l_Limits_neither(v_x2_878_, v_v178_886_);
v_v180_888_ = l_Limits_neither(v_x2_878_, v_v179_887_);
return v_v180_888_;
}
}
static inline uint8_t l_Limits_decoderCell(uint8_t v_x0_1172_, uint8_t v_x1_1173_, uint8_t v_x2_1174_, uint8_t v_x3_1175_, uint8_t v_x4_1176_, uint8_t v_x5_1177_, uint8_t v_x6_1178_, uint8_t v_x7_1179_){
_start:
{
uint8_t v_v8_1180_; uint8_t v_v9_1181_; uint8_t v_v10_1182_; uint8_t v_v11_1183_; uint8_t v_v12_1184_; uint8_t v_v13_1185_; uint8_t v_v14_1186_; 
v_v8_1180_ = l_Limits_neither(v_x4_1176_, v_x5_1177_);
v_v9_1181_ = l_Limits_rightOnly(v_x6_1178_, v_x7_1179_);
v_v10_1182_ = l_Limits_together(v_v8_1180_, v_v9_1181_);
v_v11_1183_ = l_Limits_neither(v_x0_1172_, v_x2_1174_);
v_v12_1184_ = l_Limits_neither(v_x1_1173_, v_x3_1175_);
v_v13_1185_ = l_Limits_together(v_v11_1183_, v_v12_1184_);
v_v14_1186_ = l_Limits_together(v_v10_1182_, v_v13_1185_);
return v_v14_1186_;
}
}
static inline uint8_t l_Limits_tokenCell(uint8_t v_x0_1283_, uint8_t v_x1_1284_, uint8_t v_x2_1285_, uint8_t v_x3_1286_, uint8_t v_x4_1287_, uint8_t v_x5_1288_, uint8_t v_x6_1289_, uint8_t v_x7_1290_){
_start:
{
uint8_t v_v51_1291_; uint8_t v_v122_1292_; uint8_t v_v215_1293_; uint8_t v_v281_1294_; uint8_t v_v347_1295_; uint8_t v_v411_1296_; uint8_t v_v413_1297_; uint8_t v_v418_1298_; uint8_t v_v419_1299_; uint8_t v_v420_1300_; uint8_t v_v421_1301_; uint8_t v_v422_1302_; 
v_v51_1291_ = l_Limits_neither(v_x0_1283_, v_x1_1284_);
v_v122_1292_ = l_Limits_together(v_x5_1288_, v_x6_1289_);
v_v215_1293_ = l_Limits_neither(v_x1_1284_, v_x2_1285_);
v_v281_1294_ = l_Limits_rightOnly(v_x3_1286_, v_x4_1287_);
v_v347_1295_ = l_Limits_rightOnly(v_x2_1285_, v_v281_1294_);
v_v411_1296_ = l_Limits_leftOnly(v_x3_1286_, v_x4_1287_);
v_v413_1297_ = l_Limits_rightOnly(v_x0_1283_, v_v215_1293_);
v_v418_1298_ = l_Limits_together(v_v51_1291_, v_v347_1295_);
v_v419_1299_ = l_Limits_leftOnly(v_v411_1296_, v_v413_1297_);
v_v420_1300_ = l_Limits_neither(v_v418_1298_, v_v419_1299_);
v_v421_1301_ = l_Limits_neither(v_x7_1290_, v_v420_1300_);
v_v422_1302_ = l_Limits_together(v_v122_1292_, v_v421_1301_);
return v_v422_1302_;
}
}
static inline uint8_t l_Limits_notBoth(uint8_t v_a_142_, uint8_t v_b_143_){
_start:
{
if (v_a_142_ == 0)
{
uint8_t v___x_144_; 
v___x_144_ = 1;
return v___x_144_;
}
else
{
if (v_b_143_ == 0)
{
return v_a_142_;
}
else
{
uint8_t v___x_145_; 
v___x_145_ = 0;
return v___x_145_;
}
}
}
}
static inline uint8_t l_Limits_exponentCell(uint8_t v_x2_1399_, uint8_t v_x3_1400_, uint8_t v_x4_1401_, uint8_t v_x5_1402_, uint8_t v_x6_1403_, uint8_t v_x7_1404_, uint8_t v_x8_1405_, uint8_t v_x9_1406_, uint8_t v_00x10_1407_){
_start:
{
uint8_t v_v45_1408_; uint8_t v_v85_1409_; uint8_t v_v212_1410_; uint8_t v_v266_1411_; uint8_t v_v267_1412_; uint8_t v_v268_1413_; uint8_t v_v269_1414_; uint8_t v_v270_1415_; 
v_v45_1408_ = l_Limits_neither(v_x7_1404_, v_x8_1405_);
v_v85_1409_ = l_Limits_together(v_x3_1400_, v_x4_1401_);
v_v212_1410_ = l_Limits_together(v_x5_1402_, v_x6_1403_);
v_v266_1411_ = l_Limits_together(v_x2_1399_, v_v85_1409_);
v_v267_1412_ = l_Limits_together(v_v212_1410_, v_v266_1411_);
v_v268_1413_ = l_Limits_neither(v_x9_1406_, v_v267_1412_);
v_v269_1414_ = l_Limits_rightOnly(v_00x10_1407_, v_v268_1413_);
v_v270_1415_ = l_Limits_notBoth(v_v45_1408_, v_v269_1414_);
return v_v270_1415_;
}
}
static inline uint8_t l_Limits_controllerCell(uint8_t v_x3_1523_, uint8_t v_x4_1524_, uint8_t v_x7_1525_, uint8_t v_x9_1526_, uint8_t v_00x12_1527_, uint8_t v_00x54_1528_, uint8_t v_00x129_1529_){
_start:
{
uint8_t v_v1462_1530_; uint8_t v_v1463_1531_; uint8_t v_v1464_1532_; uint8_t v_v1465_1533_; uint8_t v_v1466_1534_; uint8_t v_v1467_1535_; 
v_v1462_1530_ = l_Limits_neither(v_x4_1524_, v_00x12_1527_);
v_v1463_1531_ = l_Limits_neither(v_x7_1525_, v_x9_1526_);
v_v1464_1532_ = l_Limits_together(v_v1462_1530_, v_v1463_1531_);
v_v1465_1533_ = l_Limits_neither(v_00x129_1529_, v_v1464_1532_);
v_v1466_1534_ = l_Limits_rightOnly(v_x3_1523_, v_v1465_1533_);
v_v1467_1535_ = l_Limits_together(v_00x54_1528_, v_v1466_1534_);
return v_v1467_1535_;
}
}
static uint8_t l_Limits_routeCell(uint8_t v_x0_1621_, uint8_t v_x1_1622_, uint8_t v_x2_1623_, uint8_t v_x3_1624_, uint8_t v_x4_1625_, uint8_t v_x5_1626_, uint8_t v_x6_1627_, uint8_t v_x7_1628_, uint8_t v_x8_1629_, uint8_t v_x9_1630_, uint8_t v_00x10_1631_, uint8_t v_00x11_1632_, uint8_t v_00x12_1633_, uint8_t v_00x13_1634_, uint8_t v_00x14_1635_, uint8_t v_00x15_1636_, uint8_t v_00x16_1637_, uint8_t v_00x17_1638_, uint8_t v_00x18_1639_, uint8_t v_00x19_1640_, uint8_t v_00x20_1641_, uint8_t v_00x21_1642_, uint8_t v_00x22_1643_, uint8_t v_00x23_1644_, uint8_t v_00x24_1645_, uint8_t v_00x25_1646_, uint8_t v_00x26_1647_, uint8_t v_00x27_1648_, uint8_t v_00x28_1649_, uint8_t v_00x29_1650_, uint8_t v_00x30_1651_, uint8_t v_00x31_1652_, uint8_t v_00x32_1653_, uint8_t v_00x33_1654_, uint8_t v_00x34_1655_, uint8_t v_00x35_1656_, uint8_t v_00x36_1657_, uint8_t v_00x37_1658_, uint8_t v_00x38_1659_, uint8_t v_00x39_1660_, uint8_t v_00x40_1661_, uint8_t v_00x41_1662_, uint8_t v_00x42_1663_, uint8_t v_00x43_1664_, uint8_t v_00x44_1665_, uint8_t v_00x45_1666_, uint8_t v_00x46_1667_, uint8_t v_00x47_1668_, uint8_t v_00x48_1669_, uint8_t v_00x49_1670_, uint8_t v_00x50_1671_, uint8_t v_00x51_1672_, uint8_t v_00x52_1673_, uint8_t v_00x53_1674_, uint8_t v_00x54_1675_, uint8_t v_00x55_1676_, uint8_t v_00x56_1677_, uint8_t v_00x57_1678_, uint8_t v_00x58_1679_, uint8_t v_00x59_1680_){
_start:
{
uint8_t v_v60_1681_; uint8_t v_v61_1682_; uint8_t v_v62_1683_; uint8_t v_v63_1684_; uint8_t v_v64_1685_; uint8_t v_v65_1686_; uint8_t v_v66_1687_; uint8_t v_v67_1688_; uint8_t v_v68_1689_; uint8_t v_v69_1690_; uint8_t v_v70_1691_; uint8_t v_v71_1692_; uint8_t v_v72_1693_; uint8_t v_v73_1694_; uint8_t v_v74_1695_; uint8_t v_v75_1696_; uint8_t v_v76_1697_; uint8_t v_v77_1698_; uint8_t v_v78_1699_; uint8_t v_v79_1700_; uint8_t v_v80_1701_; uint8_t v_v81_1702_; uint8_t v_v82_1703_; uint8_t v_v83_1704_; uint8_t v_v84_1705_; uint8_t v_v85_1706_; uint8_t v_v86_1707_; uint8_t v_v87_1708_; uint8_t v_v88_1709_; uint8_t v_v89_1710_; uint8_t v_v90_1711_; uint8_t v_v91_1712_; uint8_t v_v92_1713_; uint8_t v_v93_1714_; uint8_t v_v94_1715_; uint8_t v_v95_1716_; uint8_t v_v96_1717_; uint8_t v_v97_1718_; uint8_t v_v98_1719_; uint8_t v_v99_1720_; uint8_t v_v100_1721_; uint8_t v_v101_1722_; uint8_t v_v102_1723_; uint8_t v_v103_1724_; uint8_t v_v104_1725_; uint8_t v_v105_1726_; uint8_t v_v106_1727_; uint8_t v_v107_1728_; uint8_t v_v108_1729_; uint8_t v_v109_1730_; uint8_t v_v110_1731_; uint8_t v_v111_1732_; uint8_t v_v112_1733_; uint8_t v_v113_1734_; uint8_t v_v114_1735_; uint8_t v_v115_1736_; uint8_t v_v116_1737_; uint8_t v_v117_1738_; uint8_t v_v118_1739_; uint8_t v_v119_1740_; uint8_t v_v120_1741_; uint8_t v_v121_1742_; uint8_t v_v122_1743_; uint8_t v_v123_1744_; uint8_t v_v124_1745_; uint8_t v_v125_1746_; uint8_t v_v126_1747_; uint8_t v_v127_1748_; uint8_t v_v128_1749_; uint8_t v_v129_1750_; uint8_t v_v130_1751_; uint8_t v_v131_1752_; uint8_t v_v132_1753_; uint8_t v_v133_1754_; uint8_t v_v134_1755_; uint8_t v_v135_1756_; uint8_t v_v136_1757_; uint8_t v_v137_1758_; uint8_t v_v138_1759_; uint8_t v_v139_1760_; uint8_t v_v140_1761_; uint8_t v_v141_1762_; uint8_t v_v142_1763_; uint8_t v_v143_1764_; uint8_t v_v144_1765_; uint8_t v_v145_1766_; uint8_t v_v146_1767_; uint8_t v_v147_1768_; uint8_t v_v148_1769_; uint8_t v_v149_1770_; uint8_t v_v150_1771_; uint8_t v_v151_1772_; uint8_t v_v152_1773_; uint8_t v_v153_1774_; uint8_t v_v154_1775_; uint8_t v_v155_1776_; uint8_t v_v156_1777_; uint8_t v_v157_1778_; uint8_t v_v158_1779_; uint8_t v_v159_1780_; uint8_t v_v160_1781_; uint8_t v_v161_1782_; uint8_t v_v162_1783_; uint8_t v_v163_1784_; uint8_t v_v164_1785_; uint8_t v_v165_1786_; uint8_t v_v166_1787_; uint8_t v_v167_1788_; uint8_t v_v168_1789_; uint8_t v_v169_1790_; uint8_t v_v170_1791_; uint8_t v_v171_1792_; uint8_t v_v172_1793_; uint8_t v_v173_1794_; uint8_t v_v174_1795_; uint8_t v_v175_1796_; uint8_t v_v176_1797_; uint8_t v_v177_1798_; uint8_t v_v178_1799_; uint8_t v_v179_1800_; uint8_t v_v180_1801_; uint8_t v_v181_1802_; uint8_t v_v182_1803_; uint8_t v_v183_1804_; uint8_t v_v184_1805_; uint8_t v_v185_1806_; uint8_t v_v186_1807_; uint8_t v_v187_1808_; uint8_t v_v188_1809_; uint8_t v_v189_1810_; uint8_t v_v190_1811_; uint8_t v_v191_1812_; uint8_t v_v192_1813_; uint8_t v_v193_1814_; uint8_t v_v194_1815_; uint8_t v_v195_1816_; uint8_t v_v196_1817_; uint8_t v_v197_1818_; uint8_t v_v198_1819_; uint8_t v_v199_1820_; uint8_t v_v200_1821_; uint8_t v_v201_1822_; uint8_t v_v202_1823_; uint8_t v_v203_1824_; uint8_t v_v204_1825_; uint8_t v_v208_1826_; uint8_t v_v209_1827_; uint8_t v_v210_1828_; uint8_t v_v211_1829_; uint8_t v_v212_1830_; uint8_t v_v213_1831_; uint8_t v_v214_1832_; uint8_t v_v215_1833_; uint8_t v_v216_1834_; uint8_t v_v217_1835_; uint8_t v_v218_1836_; uint8_t v_v219_1837_; uint8_t v_v220_1838_; uint8_t v_v221_1839_; uint8_t v_v222_1840_; uint8_t v_v223_1841_; uint8_t v_v224_1842_; uint8_t v_v225_1843_; uint8_t v_v226_1844_; uint8_t v_v227_1845_; uint8_t v_v228_1846_; uint8_t v_v229_1847_; uint8_t v_v230_1848_; uint8_t v_v231_1849_; uint8_t v_v232_1850_; uint8_t v_v233_1851_; uint8_t v_v234_1852_; uint8_t v_v235_1853_; uint8_t v_v236_1854_; uint8_t v_v237_1855_; uint8_t v_v238_1856_; uint8_t v_v239_1857_; uint8_t v_v240_1858_; uint8_t v_v241_1859_; uint8_t v_v242_1860_; uint8_t v_v243_1861_; uint8_t v_v244_1862_; uint8_t v_v245_1863_; uint8_t v_v246_1864_; uint8_t v_v247_1865_; uint8_t v_v248_1866_; uint8_t v_v249_1867_; uint8_t v_v250_1868_; uint8_t v_v280_1869_; uint8_t v_v281_1870_; uint8_t v_v282_1871_; uint8_t v_v283_1872_; uint8_t v_v284_1873_; uint8_t v_v285_1874_; uint8_t v_v286_1875_; uint8_t v_v287_1876_; uint8_t v_v288_1877_; uint8_t v_v289_1878_; uint8_t v_v290_1879_; uint8_t v_v291_1880_; uint8_t v_v292_1881_; uint8_t v_v293_1882_; uint8_t v_v294_1883_; uint8_t v_v295_1884_; uint8_t v_v296_1885_; uint8_t v_v297_1886_; uint8_t v_v298_1887_; uint8_t v_v299_1888_; uint8_t v_v300_1889_; uint8_t v_v301_1890_; uint8_t v_v302_1891_; uint8_t v_v303_1892_; uint8_t v_v304_1893_; uint8_t v_v305_1894_; uint8_t v_v306_1895_; uint8_t v_v307_1896_; uint8_t v_v313_1897_; uint8_t v_v314_1898_; uint8_t v_v315_1899_; uint8_t v_v316_1900_; 
v_v60_1681_ = l_Limits_neither(v_x9_1630_, v_00x10_1631_);
v_v61_1682_ = l_Limits_together(v_x9_1630_, v_00x10_1631_);
v_v62_1683_ = l_Limits_neither(v_v60_1681_, v_v61_1682_);
v_v63_1684_ = l_Limits_leftOnly(v_00x11_1632_, v_v60_1681_);
v_v64_1685_ = l_Limits_rightOnly(v_00x11_1632_, v_v60_1681_);
v_v65_1686_ = l_Limits_neither(v_v63_1684_, v_v64_1685_);
v_v66_1687_ = l_Limits_neither(v_00x12_1633_, v_v63_1684_);
v_v67_1688_ = l_Limits_together(v_00x12_1633_, v_v63_1684_);
v_v68_1689_ = l_Limits_neither(v_v66_1687_, v_v67_1688_);
v_v69_1690_ = l_Limits_rightOnly(v_00x13_1634_, v_v66_1687_);
v_v70_1691_ = l_Limits_leftOnly(v_00x13_1634_, v_v66_1687_);
v_v71_1692_ = l_Limits_neither(v_v69_1690_, v_v70_1691_);
v_v72_1693_ = l_Limits_leftOnly(v_00x14_1635_, v_v69_1690_);
v_v73_1694_ = l_Limits_rightOnly(v_00x14_1635_, v_v69_1690_);
v_v74_1695_ = l_Limits_neither(v_v72_1693_, v_v73_1694_);
v_v75_1696_ = l_Limits_leftOnly(v_00x15_1636_, v_v72_1693_);
v_v76_1697_ = l_Limits_rightOnly(v_00x15_1636_, v_v72_1693_);
v_v77_1698_ = l_Limits_neither(v_v75_1696_, v_v76_1697_);
v_v78_1699_ = l_Limits_together(v_00x15_1636_, v_v72_1693_);
v_v79_1700_ = l_Limits_neither(v_00x16_1637_, v_v78_1699_);
v_v80_1701_ = l_Limits_together(v_00x16_1637_, v_v78_1699_);
v_v81_1702_ = l_Limits_neither(v_v79_1700_, v_v80_1701_);
v_v82_1703_ = l_Limits_leftOnly(v_00x17_1638_, v_v79_1700_);
v_v83_1704_ = l_Limits_rightOnly(v_00x17_1638_, v_v79_1700_);
v_v84_1705_ = l_Limits_neither(v_v82_1703_, v_v83_1704_);
v_v85_1706_ = l_Limits_neither(v_00x18_1639_, v_v82_1703_);
v_v86_1707_ = l_Limits_together(v_00x18_1639_, v_v82_1703_);
v_v87_1708_ = l_Limits_neither(v_v85_1706_, v_v86_1707_);
v_v88_1709_ = l_Limits_leftOnly(v_00x19_1640_, v_v85_1706_);
v_v89_1710_ = l_Limits_rightOnly(v_00x19_1640_, v_v85_1706_);
v_v90_1711_ = l_Limits_neither(v_v88_1709_, v_v89_1710_);
v_v91_1712_ = l_Limits_leftOnly(v_00x20_1641_, v_v88_1709_);
v_v92_1713_ = l_Limits_rightOnly(v_00x20_1641_, v_v88_1709_);
v_v93_1714_ = l_Limits_neither(v_v91_1712_, v_v92_1713_);
v_v94_1715_ = l_Limits_together(v_00x20_1641_, v_v88_1709_);
v_v95_1716_ = l_Limits_neither(v_00x21_1642_, v_v94_1715_);
v_v96_1717_ = l_Limits_together(v_00x21_1642_, v_v94_1715_);
v_v97_1718_ = l_Limits_neither(v_v95_1716_, v_v96_1717_);
v_v98_1719_ = l_Limits_rightOnly(v_00x22_1643_, v_v95_1716_);
v_v99_1720_ = l_Limits_leftOnly(v_00x22_1643_, v_v95_1716_);
v_v100_1721_ = l_Limits_neither(v_v98_1719_, v_v99_1720_);
v_v101_1722_ = l_Limits_leftOnly(v_00x23_1644_, v_v98_1719_);
v_v102_1723_ = l_Limits_rightOnly(v_00x23_1644_, v_v98_1719_);
v_v103_1724_ = l_Limits_neither(v_v101_1722_, v_v102_1723_);
v_v104_1725_ = l_Limits_leftOnly(v_00x24_1645_, v_v101_1722_);
v_v105_1726_ = l_Limits_rightOnly(v_00x24_1645_, v_v101_1722_);
v_v106_1727_ = l_Limits_neither(v_v104_1725_, v_v105_1726_);
v_v107_1728_ = l_Limits_together(v_00x24_1645_, v_v101_1722_);
v_v108_1729_ = l_Limits_leftOnly(v_00x25_1646_, v_v107_1728_);
v_v109_1730_ = l_Limits_rightOnly(v_00x25_1646_, v_v107_1728_);
v_v110_1731_ = l_Limits_neither(v_v108_1729_, v_v109_1730_);
v_v111_1732_ = l_Limits_together(v_00x25_1646_, v_v107_1728_);
v_v112_1733_ = l_Limits_neither(v_00x26_1647_, v_v111_1732_);
v_v113_1734_ = l_Limits_together(v_00x26_1647_, v_v111_1732_);
v_v114_1735_ = l_Limits_neither(v_v112_1733_, v_v113_1734_);
v_v115_1736_ = l_Limits_leftOnly(v_00x27_1648_, v_v112_1733_);
v_v116_1737_ = l_Limits_rightOnly(v_00x27_1648_, v_v112_1733_);
v_v117_1738_ = l_Limits_neither(v_v115_1736_, v_v116_1737_);
v_v118_1739_ = l_Limits_leftOnly(v_00x28_1649_, v_v115_1736_);
v_v119_1740_ = l_Limits_rightOnly(v_00x28_1649_, v_v115_1736_);
v_v120_1741_ = l_Limits_neither(v_v118_1739_, v_v119_1740_);
v_v121_1742_ = l_Limits_together(v_00x28_1649_, v_v115_1736_);
v_v122_1743_ = l_Limits_rightOnly(v_00x29_1650_, v_v121_1742_);
v_v123_1744_ = l_Limits_leftOnly(v_00x29_1650_, v_v121_1742_);
v_v124_1745_ = l_Limits_neither(v_v122_1743_, v_v123_1744_);
v_v125_1746_ = l_Limits_neither(v_x9_1630_, v_v124_1745_);
v_v126_1747_ = l_Limits_rightOnly(v_v120_1741_, v_v125_1746_);
v_v127_1748_ = l_Limits_together(v_v117_1738_, v_v126_1747_);
v_v128_1749_ = l_Limits_rightOnly(v_v114_1735_, v_v127_1748_);
v_v129_1750_ = l_Limits_rightOnly(v_v110_1731_, v_v128_1749_);
v_v130_1751_ = l_Limits_rightOnly(v_v106_1727_, v_v129_1750_);
v_v131_1752_ = l_Limits_together(v_v103_1724_, v_v130_1751_);
v_v132_1753_ = l_Limits_rightOnly(v_v100_1721_, v_v131_1752_);
v_v133_1754_ = l_Limits_rightOnly(v_v97_1718_, v_v132_1753_);
v_v134_1755_ = l_Limits_rightOnly(v_v93_1714_, v_v133_1754_);
v_v135_1756_ = l_Limits_together(v_v90_1711_, v_v134_1755_);
v_v136_1757_ = l_Limits_rightOnly(v_v87_1708_, v_v135_1756_);
v_v137_1758_ = l_Limits_together(v_v84_1705_, v_v136_1757_);
v_v138_1759_ = l_Limits_rightOnly(v_v81_1702_, v_v137_1758_);
v_v139_1760_ = l_Limits_rightOnly(v_v77_1698_, v_v138_1759_);
v_v140_1761_ = l_Limits_together(v_v74_1695_, v_v139_1760_);
v_v141_1762_ = l_Limits_rightOnly(v_v71_1692_, v_v140_1761_);
v_v142_1763_ = l_Limits_rightOnly(v_v68_1689_, v_v141_1762_);
v_v143_1764_ = l_Limits_together(v_v65_1686_, v_v142_1763_);
v_v144_1765_ = l_Limits_rightOnly(v_v62_1683_, v_v143_1764_);
v_v145_1766_ = l_Limits_together(v_x8_1629_, v_v144_1765_);
v_v146_1767_ = l_Limits_together(v_x7_1628_, v_v145_1766_);
v_v147_1768_ = l_Limits_together(v_x6_1627_, v_v146_1767_);
v_v148_1769_ = l_Limits_together(v_x5_1626_, v_v147_1768_);
v_v149_1770_ = l_Limits_together(v_x4_1625_, v_v148_1769_);
v_v150_1771_ = l_Limits_together(v_x3_1624_, v_v149_1770_);
v_v151_1772_ = l_Limits_together(v_x2_1623_, v_v150_1771_);
v_v152_1773_ = l_Limits_together(v_x1_1622_, v_v151_1772_);
v_v153_1774_ = l_Limits_together(v_x0_1621_, v_v152_1773_);
v_v154_1775_ = l_Limits_together(v_00x29_1650_, v_v121_1742_);
v_v155_1776_ = l_Limits_neither(v_v153_1774_, v_v154_1775_);
v_v156_1777_ = l_Limits_neither(v_x1_1622_, v_x2_1623_);
v_v157_1778_ = l_Limits_rightOnly(v_x3_1624_, v_v156_1777_);
v_v158_1779_ = l_Limits_rightOnly(v_x4_1625_, v_v157_1778_);
v_v159_1780_ = l_Limits_rightOnly(v_x5_1626_, v_v158_1779_);
v_v160_1781_ = l_Limits_rightOnly(v_x6_1627_, v_v159_1780_);
v_v161_1782_ = l_Limits_rightOnly(v_x7_1628_, v_v160_1781_);
v_v162_1783_ = l_Limits_rightOnly(v_x8_1629_, v_v161_1782_);
v_v163_1784_ = l_Limits_together(v_v62_1683_, v_v162_1783_);
v_v164_1785_ = l_Limits_rightOnly(v_v65_1686_, v_v163_1784_);
v_v165_1786_ = l_Limits_together(v_v68_1689_, v_v164_1785_);
v_v166_1787_ = l_Limits_together(v_v71_1692_, v_v165_1786_);
v_v167_1788_ = l_Limits_rightOnly(v_v74_1695_, v_v166_1787_);
v_v168_1789_ = l_Limits_together(v_v77_1698_, v_v167_1788_);
v_v169_1790_ = l_Limits_together(v_v81_1702_, v_v168_1789_);
v_v170_1791_ = l_Limits_rightOnly(v_v84_1705_, v_v169_1790_);
v_v171_1792_ = l_Limits_together(v_v87_1708_, v_v170_1791_);
v_v172_1793_ = l_Limits_rightOnly(v_v90_1711_, v_v171_1792_);
v_v173_1794_ = l_Limits_together(v_v93_1714_, v_v172_1793_);
v_v174_1795_ = l_Limits_together(v_v97_1718_, v_v173_1794_);
v_v175_1796_ = l_Limits_together(v_v100_1721_, v_v174_1795_);
v_v176_1797_ = l_Limits_rightOnly(v_v103_1724_, v_v175_1796_);
v_v177_1798_ = l_Limits_together(v_v106_1727_, v_v176_1797_);
v_v178_1799_ = l_Limits_together(v_v110_1731_, v_v177_1798_);
v_v179_1800_ = l_Limits_together(v_v114_1735_, v_v178_1799_);
v_v180_1801_ = l_Limits_rightOnly(v_v117_1738_, v_v179_1800_);
v_v181_1802_ = l_Limits_together(v_v120_1741_, v_v180_1801_);
v_v182_1803_ = l_Limits_together(v_x9_1630_, v_v181_1802_);
v_v183_1804_ = l_Limits_leftOnly(v_v154_1775_, v_v182_1803_);
v_v184_1805_ = l_Limits_either(v_v155_1776_, v_v183_1804_);
v_v185_1806_ = l_Limits_neither(v_00x39_1660_, v_00x40_1661_);
v_v186_1807_ = l_Limits_leftOnly(v_00x41_1662_, v_v185_1806_);
v_v187_1808_ = l_Limits_neither(v_00x42_1663_, v_v186_1807_);
v_v188_1809_ = l_Limits_rightOnly(v_00x43_1664_, v_v187_1808_);
v_v189_1810_ = l_Limits_leftOnly(v_00x44_1665_, v_v188_1809_);
v_v190_1811_ = l_Limits_together(v_00x45_1666_, v_v189_1810_);
v_v191_1812_ = l_Limits_neither(v_00x46_1667_, v_v190_1811_);
v_v192_1813_ = l_Limits_leftOnly(v_00x47_1668_, v_v191_1812_);
v_v193_1814_ = l_Limits_neither(v_00x48_1669_, v_v192_1813_);
v_v194_1815_ = l_Limits_leftOnly(v_00x49_1670_, v_v193_1814_);
v_v195_1816_ = l_Limits_together(v_00x50_1671_, v_v194_1815_);
v_v196_1817_ = l_Limits_neither(v_00x51_1672_, v_v195_1816_);
v_v197_1818_ = l_Limits_rightOnly(v_00x52_1673_, v_v196_1817_);
v_v198_1819_ = l_Limits_leftOnly(v_00x53_1674_, v_v197_1818_);
v_v199_1820_ = l_Limits_together(v_00x54_1675_, v_v198_1819_);
v_v200_1821_ = l_Limits_together(v_00x55_1676_, v_v199_1820_);
v_v201_1822_ = l_Limits_neither(v_00x56_1677_, v_v200_1821_);
v_v202_1823_ = l_Limits_leftOnly(v_00x57_1678_, v_v201_1822_);
v_v203_1824_ = l_Limits_together(v_00x58_1679_, v_v202_1823_);
v_v204_1825_ = l_Limits_together(v_00x59_1680_, v_v203_1824_);
v_v208_1826_ = l_Limits_together(v_00x39_1660_, v_00x40_1661_);
v_v209_1827_ = l_Limits_neither(v_v185_1806_, v_v208_1826_);
v_v210_1828_ = l_Limits_rightOnly(v_00x41_1662_, v_v185_1806_);
v_v211_1829_ = l_Limits_neither(v_v186_1807_, v_v210_1828_);
v_v212_1830_ = l_Limits_together(v_00x42_1663_, v_v186_1807_);
v_v213_1831_ = l_Limits_neither(v_v187_1808_, v_v212_1830_);
v_v214_1832_ = l_Limits_leftOnly(v_00x43_1664_, v_v187_1808_);
v_v215_1833_ = l_Limits_neither(v_v188_1809_, v_v214_1832_);
v_v216_1834_ = l_Limits_rightOnly(v_00x44_1665_, v_v188_1809_);
v_v217_1835_ = l_Limits_neither(v_v189_1810_, v_v216_1834_);
v_v218_1836_ = l_Limits_leftOnly(v_00x45_1666_, v_v189_1810_);
v_v219_1837_ = l_Limits_rightOnly(v_00x45_1666_, v_v189_1810_);
v_v220_1838_ = l_Limits_neither(v_v218_1836_, v_v219_1837_);
v_v221_1839_ = l_Limits_together(v_00x46_1667_, v_v190_1811_);
v_v222_1840_ = l_Limits_neither(v_v191_1812_, v_v221_1839_);
v_v223_1841_ = l_Limits_rightOnly(v_00x47_1668_, v_v191_1812_);
v_v224_1842_ = l_Limits_neither(v_v192_1813_, v_v223_1841_);
v_v225_1843_ = l_Limits_together(v_00x48_1669_, v_v192_1813_);
v_v226_1844_ = l_Limits_neither(v_v193_1814_, v_v225_1843_);
v_v227_1845_ = l_Limits_rightOnly(v_00x49_1670_, v_v193_1814_);
v_v228_1846_ = l_Limits_neither(v_v194_1815_, v_v227_1845_);
v_v229_1847_ = l_Limits_leftOnly(v_00x50_1671_, v_v194_1815_);
v_v230_1848_ = l_Limits_rightOnly(v_00x50_1671_, v_v194_1815_);
v_v231_1849_ = l_Limits_neither(v_v229_1847_, v_v230_1848_);
v_v232_1850_ = l_Limits_together(v_00x51_1672_, v_v195_1816_);
v_v233_1851_ = l_Limits_neither(v_v196_1817_, v_v232_1850_);
v_v234_1852_ = l_Limits_leftOnly(v_00x52_1673_, v_v196_1817_);
v_v235_1853_ = l_Limits_neither(v_v197_1818_, v_v234_1852_);
v_v236_1854_ = l_Limits_rightOnly(v_00x53_1674_, v_v197_1818_);
v_v237_1855_ = l_Limits_neither(v_v198_1819_, v_v236_1854_);
v_v238_1856_ = l_Limits_leftOnly(v_00x54_1675_, v_v198_1819_);
v_v239_1857_ = l_Limits_rightOnly(v_00x54_1675_, v_v198_1819_);
v_v240_1858_ = l_Limits_neither(v_v238_1856_, v_v239_1857_);
v_v241_1859_ = l_Limits_leftOnly(v_00x55_1676_, v_v199_1820_);
v_v242_1860_ = l_Limits_rightOnly(v_00x55_1676_, v_v199_1820_);
v_v243_1861_ = l_Limits_neither(v_v241_1859_, v_v242_1860_);
v_v244_1862_ = l_Limits_together(v_00x56_1677_, v_v200_1821_);
v_v245_1863_ = l_Limits_neither(v_v201_1822_, v_v244_1862_);
v_v246_1864_ = l_Limits_rightOnly(v_00x57_1678_, v_v201_1822_);
v_v247_1865_ = l_Limits_neither(v_v202_1823_, v_v246_1864_);
v_v248_1866_ = l_Limits_leftOnly(v_00x58_1679_, v_v202_1823_);
v_v249_1867_ = l_Limits_rightOnly(v_00x58_1679_, v_v202_1823_);
v_v250_1868_ = l_Limits_neither(v_v248_1866_, v_v249_1867_);
v_v280_1869_ = l_Limits_neither(v_00x31_1652_, v_00x32_1653_);
v_v281_1870_ = l_Limits_rightOnly(v_00x33_1654_, v_v280_1869_);
v_v282_1871_ = l_Limits_rightOnly(v_00x34_1655_, v_v281_1870_);
v_v283_1872_ = l_Limits_rightOnly(v_00x35_1656_, v_v282_1871_);
v_v284_1873_ = l_Limits_rightOnly(v_00x36_1657_, v_v283_1872_);
v_v285_1874_ = l_Limits_rightOnly(v_00x37_1658_, v_v284_1873_);
v_v286_1875_ = l_Limits_rightOnly(v_00x38_1659_, v_v285_1874_);
v_v287_1876_ = l_Limits_together(v_v209_1827_, v_v286_1875_);
v_v288_1877_ = l_Limits_rightOnly(v_v211_1829_, v_v287_1876_);
v_v289_1878_ = l_Limits_together(v_v213_1831_, v_v288_1877_);
v_v290_1879_ = l_Limits_together(v_v215_1833_, v_v289_1878_);
v_v291_1880_ = l_Limits_rightOnly(v_v217_1835_, v_v290_1879_);
v_v292_1881_ = l_Limits_together(v_v220_1838_, v_v291_1880_);
v_v293_1882_ = l_Limits_together(v_v222_1840_, v_v292_1881_);
v_v294_1883_ = l_Limits_rightOnly(v_v224_1842_, v_v293_1882_);
v_v295_1884_ = l_Limits_together(v_v226_1844_, v_v294_1883_);
v_v296_1885_ = l_Limits_rightOnly(v_v228_1846_, v_v295_1884_);
v_v297_1886_ = l_Limits_together(v_v231_1849_, v_v296_1885_);
v_v298_1887_ = l_Limits_together(v_v233_1851_, v_v297_1886_);
v_v299_1888_ = l_Limits_together(v_v235_1853_, v_v298_1887_);
v_v300_1889_ = l_Limits_rightOnly(v_v237_1855_, v_v299_1888_);
v_v301_1890_ = l_Limits_together(v_v240_1858_, v_v300_1889_);
v_v302_1891_ = l_Limits_together(v_v243_1861_, v_v301_1890_);
v_v303_1892_ = l_Limits_together(v_v245_1863_, v_v302_1891_);
v_v304_1893_ = l_Limits_rightOnly(v_v247_1865_, v_v303_1892_);
v_v305_1894_ = l_Limits_together(v_v250_1868_, v_v304_1893_);
v_v306_1895_ = l_Limits_together(v_00x39_1660_, v_v305_1894_);
v_v307_1896_ = l_Limits_leftOnly(v_v204_1825_, v_v306_1895_);
v_v313_1897_ = l_Limits_together(v_x0_1621_, v_v204_1825_);
v_v314_1898_ = l_Limits_together(v_00x30_1651_, v_v313_1897_);
v_v315_1899_ = l_Limits_neither(v_v307_1896_, v_v314_1898_);
v_v316_1900_ = l_Limits_neither(v_v184_1805_, v_v315_1899_);
return v_v316_1900_;
}
}
static inline uint8_t l_Limits_majority(uint8_t v_a_2703_, uint8_t v_b_2704_, uint8_t v_c_2705_){
_start:
{
if (v_a_2703_ == 0)
{
goto v___jp_2706_;
}
else
{
if (v_b_2704_ == 0)
{
goto v___jp_2706_;
}
else
{
return v_b_2704_;
}
}
v___jp_2706_:
{
if (v_a_2703_ == 0)
{
if (v_b_2704_ == 0)
{
return v_b_2704_;
}
else
{
return v_c_2705_;
}
}
else
{
return v_c_2705_;
}
}
}
}
static inline uint8_t l_Limits_differs(uint8_t v_a_47_, uint8_t v_b_48_){
_start:
{
if (v_a_47_ == 0)
{
return v_b_48_;
}
else
{
if (v_b_48_ == 0)
{
return v_a_47_;
}
else
{
uint8_t v___x_49_; 
v___x_49_ = 0;
return v___x_49_;
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
