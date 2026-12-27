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
static inline uint8_t l_Decoder_sense(uint64_t v_x_197_);
static inline uint8_t l_Decoder_agree(uint8_t v_x_138_, uint8_t v_y_139_);
static inline uint8_t l_Decoder_pick(uint8_t v_a_147_, uint8_t v_b_148_, uint8_t v_r_149_, uint8_t v_s_150_, uint8_t v_t_151_, uint8_t v_u_152_);
static inline uint8_t l_Decoder_byWeight(uint8_t v_a_167_, uint8_t v_b_168_, uint8_t v_c_169_, uint8_t v_r_170_, uint8_t v_s_171_, uint8_t v_t_172_, uint8_t v_u_173_);
static inline uint8_t l_Decoder_cell(uint8_t v_a_213_, uint8_t v_b_214_, uint8_t v_c_215_, uint8_t v_w_216_);
static uint8_t l_Decoder_routed(uint8_t v_i_271_, uint8_t v_j_272_, uint8_t v_k_273_, uint8_t v_l_274_, uint8_t v_m_275_, uint8_t v_n_276_, uint8_t v_a_277_, uint8_t v_b_278_, uint8_t v_c_279_, uint8_t v_d_280_, uint8_t v_e_281_, uint8_t v_f_282_);
static inline uint8_t l_Decoder_implementation(uint8_t v_a_541_, uint8_t v_b_542_, uint8_t v_c_543_, uint8_t v_d_544_, uint8_t v_e_545_, uint8_t v_f_546_, uint8_t v_g_547_, uint8_t v_h_548_, uint8_t v_i_549_, uint8_t v_j_550_, uint8_t v_k_551_, uint8_t v_l_552_, uint8_t v_m_553_, uint8_t v_n_554_, uint8_t v_o_555_, uint8_t v_p_556_);
static inline uint64_t l_Decoder_drive(uint8_t v_x_206_);
static inline uint64_t l_Decoder_query(uint64_t v_a_596_, uint64_t v_b_597_, uint64_t v_c_598_, uint64_t v_d_599_, uint64_t v_e_600_, uint64_t v_f_601_, uint64_t v_g_602_, uint64_t v_h_603_, uint64_t v_i_604_, uint64_t v_j_605_, uint64_t v_k_606_, uint64_t v_l_607_, uint64_t v_m_608_, uint64_t v_n_609_, uint64_t v_o_610_, uint64_t v_p_611_);
static inline uint8_t l_Decoder_sense(uint64_t v_x_197_){
_start:
{
uint64_t v___x_198_; uint8_t v___x_199_; 
v___x_198_ = 1ULL;
v___x_199_ = lean_uint64_dec_lt(v_x_197_, v___x_198_);
if (v___x_199_ == 0)
{
uint8_t v___x_200_; 
v___x_200_ = 1;
return v___x_200_;
}
else
{
uint8_t v___x_201_; 
v___x_201_ = 0;
return v___x_201_;
}
}
}
static inline uint8_t l_Decoder_agree(uint8_t v_x_138_, uint8_t v_y_139_){
_start:
{
if (v_y_139_ == 0)
{
if (v_x_138_ == 0)
{
uint8_t v___x_140_; 
v___x_140_ = 1;
return v___x_140_;
}
else
{
return v_y_139_;
}
}
else
{
return v_x_138_;
}
}
}
static inline uint8_t l_Decoder_pick(uint8_t v_a_147_, uint8_t v_b_148_, uint8_t v_r_149_, uint8_t v_s_150_, uint8_t v_t_151_, uint8_t v_u_152_){
_start:
{
if (v_b_148_ == 0)
{
if (v_a_147_ == 0)
{
return v_r_149_;
}
else
{
return v_s_150_;
}
}
else
{
if (v_a_147_ == 0)
{
return v_t_151_;
}
else
{
return v_u_152_;
}
}
}
}
static inline uint8_t l_Decoder_byWeight(uint8_t v_a_167_, uint8_t v_b_168_, uint8_t v_c_169_, uint8_t v_r_170_, uint8_t v_s_171_, uint8_t v_t_172_, uint8_t v_u_173_){
_start:
{
uint8_t v___x_174_; uint8_t v___x_175_; 
v___x_174_ = l_Decoder_agree(v_a_167_, v_b_168_);
v___x_175_ = l_Decoder_agree(v___x_174_, v_c_169_);
if (v_a_167_ == 0)
{
goto v___jp_176_;
}
else
{
if (v_b_168_ == 0)
{
goto v___jp_176_;
}
else
{
uint8_t v___x_180_; 
v___x_180_ = l_Decoder_pick(v___x_175_, v_b_168_, v_r_170_, v_s_171_, v_t_172_, v_u_173_);
return v___x_180_;
}
}
v___jp_176_:
{
if (v_a_167_ == 0)
{
if (v_b_168_ == 0)
{
uint8_t v___x_177_; 
v___x_177_ = l_Decoder_pick(v___x_175_, v_b_168_, v_r_170_, v_s_171_, v_t_172_, v_u_173_);
return v___x_177_;
}
else
{
uint8_t v___x_178_; 
v___x_178_ = l_Decoder_pick(v___x_175_, v_c_169_, v_r_170_, v_s_171_, v_t_172_, v_u_173_);
return v___x_178_;
}
}
else
{
uint8_t v___x_179_; 
v___x_179_ = l_Decoder_pick(v___x_175_, v_c_169_, v_r_170_, v_s_171_, v_t_172_, v_u_173_);
return v___x_179_;
}
}
}
}
static inline uint8_t l_Decoder_cell(uint8_t v_a_213_, uint8_t v_b_214_, uint8_t v_c_215_, uint8_t v_w_216_){
_start:
{
if (v_a_213_ == 0)
{
return v_a_213_;
}
else
{
if (v_b_214_ == 0)
{
return v_b_214_;
}
else
{
if (v_c_215_ == 0)
{
return v_c_215_;
}
else
{
return v_w_216_;
}
}
}
}
}
static uint8_t l_Decoder_routed(uint8_t v_i_271_, uint8_t v_j_272_, uint8_t v_k_273_, uint8_t v_l_274_, uint8_t v_m_275_, uint8_t v_n_276_, uint8_t v_a_277_, uint8_t v_b_278_, uint8_t v_c_279_, uint8_t v_d_280_, uint8_t v_e_281_, uint8_t v_f_282_){
_start:
{
uint8_t v___x_283_; uint8_t v___x_284_; uint8_t v_u0_285_; uint8_t v_u1_286_; uint8_t v_u2_287_; uint8_t v_u3_288_; uint8_t v_w0_289_; uint8_t v_w1_290_; uint8_t v_w2_291_; uint8_t v_w3_292_; uint8_t v___y_294_; uint8_t v___y_295_; uint8_t v___y_296_; uint8_t v___y_297_; uint8_t v___y_298_; uint8_t v___y_299_; uint8_t v___y_300_; uint8_t v___y_301_; uint8_t v___y_302_; uint8_t v___y_303_; uint8_t v___y_304_; uint8_t v___y_374_; uint8_t v___y_375_; uint8_t v___y_376_; uint8_t v___y_377_; uint8_t v___y_378_; uint8_t v___y_379_; uint8_t v___y_380_; uint8_t v___y_381_; uint8_t v___y_382_; uint8_t v___y_385_; uint8_t v___y_386_; uint8_t v___y_387_; uint8_t v___y_388_; uint8_t v___y_389_; uint8_t v___y_390_; uint8_t v___y_391_; uint8_t v___y_392_; uint8_t v___y_393_; uint8_t v___y_398_; uint8_t v___y_399_; uint8_t v___y_400_; uint8_t v___y_415_; uint8_t v___y_416_; uint8_t v___y_418_; 
v___x_283_ = 1;
v___x_284_ = 0;
v_u0_285_ = l_Decoder_byWeight(v_a_277_, v_b_278_, v_c_279_, v___x_283_, v___x_284_, v___x_284_, v___x_284_);
v_u1_286_ = l_Decoder_byWeight(v_a_277_, v_b_278_, v_c_279_, v___x_284_, v___x_283_, v___x_284_, v___x_284_);
v_u2_287_ = l_Decoder_byWeight(v_a_277_, v_b_278_, v_c_279_, v___x_284_, v___x_284_, v___x_283_, v___x_284_);
v_u3_288_ = l_Decoder_byWeight(v_a_277_, v_b_278_, v_c_279_, v___x_284_, v___x_284_, v___x_284_, v___x_283_);
v_w0_289_ = l_Decoder_byWeight(v_d_280_, v_e_281_, v_f_282_, v_u0_285_, v_u3_288_, v_u2_287_, v_u1_286_);
v_w1_290_ = l_Decoder_byWeight(v_d_280_, v_e_281_, v_f_282_, v_u1_286_, v_u0_285_, v_u3_288_, v_u2_287_);
v_w2_291_ = l_Decoder_byWeight(v_d_280_, v_e_281_, v_f_282_, v_u2_287_, v_u1_286_, v_u0_285_, v_u3_288_);
v_w3_292_ = l_Decoder_byWeight(v_d_280_, v_e_281_, v_f_282_, v_u3_288_, v_u2_287_, v_u1_286_, v_u0_285_);
if (v_d_280_ == 0)
{
v___y_418_ = v___x_283_;
goto v___jp_417_;
}
else
{
v___y_418_ = v___x_284_;
goto v___jp_417_;
}
v___jp_293_:
{
uint8_t v___x_305_; uint8_t v___x_306_; uint8_t v___x_307_; uint8_t v___x_308_; uint8_t v___x_309_; uint8_t v___x_310_; uint8_t v___x_311_; uint8_t v___x_312_; uint8_t v___x_313_; uint8_t v___x_314_; uint8_t v___x_315_; uint8_t v___x_316_; uint8_t v___x_317_; uint8_t v___x_318_; uint8_t v___x_319_; uint8_t v___x_320_; uint8_t v___x_321_; uint8_t v___x_322_; uint8_t v___x_323_; uint8_t v___x_324_; uint8_t v___x_325_; uint8_t v___x_326_; uint8_t v___x_327_; uint8_t v___x_328_; uint8_t v___x_329_; uint8_t v___x_330_; uint8_t v___x_331_; uint8_t v___x_332_; uint8_t v___x_333_; uint8_t v___x_334_; uint8_t v___x_335_; uint8_t v___x_336_; uint8_t v___x_337_; uint8_t v___x_338_; uint8_t v___x_339_; uint8_t v___x_340_; uint8_t v___x_341_; uint8_t v___x_342_; uint8_t v___x_343_; uint8_t v___x_344_; uint8_t v___x_345_; uint8_t v___x_346_; uint8_t v___x_347_; uint8_t v___x_348_; uint8_t v___x_349_; uint8_t v___x_350_; uint8_t v___x_351_; uint8_t v___x_352_; uint8_t v___x_353_; uint8_t v___x_354_; uint8_t v___x_355_; uint8_t v___x_356_; uint8_t v___x_357_; uint8_t v___x_358_; uint8_t v___x_359_; uint8_t v___x_360_; uint8_t v___x_361_; uint8_t v___x_362_; uint8_t v___x_363_; uint8_t v___x_364_; uint8_t v___x_365_; uint8_t v___x_366_; uint8_t v___x_367_; uint8_t v___x_368_; uint8_t v___x_369_; uint8_t v___x_370_; uint8_t v___x_371_; uint8_t v___x_372_; 
v___x_305_ = l_Decoder_cell(v___y_304_, v___y_303_, v___y_302_, v_w3_292_);
v___x_306_ = l_Decoder_cell(v_d_280_, v___y_303_, v___y_302_, v_w0_289_);
v___x_307_ = l_Decoder_pick(v_i_271_, v_j_272_, v___y_296_, v___y_298_, v___x_305_, v___x_306_);
v___x_308_ = l_Decoder_pick(v_k_273_, v_l_274_, v___y_301_, v___y_299_, v___y_297_, v___x_307_);
v___x_309_ = l_Decoder_cell(v___y_300_, v_e_281_, v___y_302_, v_w1_290_);
v___x_310_ = l_Decoder_cell(v_a_277_, v_e_281_, v___y_302_, v_w2_291_);
v___x_311_ = l_Decoder_cell(v_b_278_, v_e_281_, v___y_302_, v_w2_291_);
v___x_312_ = l_Decoder_cell(v___y_295_, v___y_300_, v___y_302_, v_w3_292_);
v___x_313_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_309_, v___x_310_, v___x_311_, v___x_312_);
v___x_314_ = l_Decoder_cell(v_c_279_, v_e_281_, v___y_302_, v_w2_291_);
v___x_315_ = l_Decoder_cell(v___y_294_, v___y_300_, v___y_302_, v_w3_292_);
v___x_316_ = l_Decoder_cell(v___y_304_, v___y_300_, v___y_302_, v_w3_292_);
v___x_317_ = l_Decoder_cell(v___y_300_, v_e_281_, v___y_302_, v_w0_289_);
v___x_318_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_314_, v___x_315_, v___x_316_, v___x_317_);
v___x_319_ = l_Decoder_cell(v_d_280_, v_e_281_, v___y_302_, v_w2_291_);
v___x_320_ = l_Decoder_cell(v___y_294_, v___y_295_, v___y_302_, v_w3_292_);
v___x_321_ = l_Decoder_cell(v___y_304_, v___y_295_, v___y_302_, v_w3_292_);
v___x_322_ = l_Decoder_cell(v___y_295_, v_e_281_, v___y_302_, v_w0_289_);
v___x_323_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_319_, v___x_320_, v___x_321_, v___x_322_);
v___x_324_ = l_Decoder_cell(v___y_304_, v___y_294_, v___y_302_, v_w3_292_);
v___x_325_ = l_Decoder_cell(v___y_294_, v_e_281_, v___y_302_, v_w0_289_);
v___x_326_ = l_Decoder_cell(v___y_304_, v_e_281_, v___y_302_, v_w0_289_);
v___x_327_ = l_Decoder_cell(v_d_280_, v_e_281_, v___y_302_, v_w1_290_);
v___x_328_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_324_, v___x_325_, v___x_326_, v___x_327_);
v___x_329_ = l_Decoder_pick(v_k_273_, v_l_274_, v___x_313_, v___x_318_, v___x_323_, v___x_328_);
v___x_330_ = l_Decoder_cell(v___y_300_, v___y_303_, v_f_282_, v_w1_290_);
v___x_331_ = l_Decoder_cell(v_a_277_, v___y_303_, v_f_282_, v_w2_291_);
v___x_332_ = l_Decoder_cell(v_b_278_, v___y_303_, v_f_282_, v_w2_291_);
v___x_333_ = l_Decoder_cell(v___y_295_, v___y_300_, v___y_303_, v_w3_292_);
v___x_334_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_330_, v___x_331_, v___x_332_, v___x_333_);
v___x_335_ = l_Decoder_cell(v_c_279_, v___y_303_, v_f_282_, v_w2_291_);
v___x_336_ = l_Decoder_cell(v___y_294_, v___y_300_, v___y_303_, v_w3_292_);
v___x_337_ = l_Decoder_cell(v___y_304_, v___y_300_, v___y_303_, v_w3_292_);
v___x_338_ = l_Decoder_cell(v___y_300_, v___y_303_, v_f_282_, v_w0_289_);
v___x_339_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_335_, v___x_336_, v___x_337_, v___x_338_);
v___x_340_ = l_Decoder_cell(v_d_280_, v___y_303_, v_f_282_, v_w2_291_);
v___x_341_ = l_Decoder_cell(v___y_294_, v___y_295_, v___y_303_, v_w3_292_);
v___x_342_ = l_Decoder_cell(v___y_304_, v___y_295_, v___y_303_, v_w3_292_);
v___x_343_ = l_Decoder_cell(v___y_295_, v___y_303_, v_f_282_, v_w0_289_);
v___x_344_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_340_, v___x_341_, v___x_342_, v___x_343_);
v___x_345_ = l_Decoder_cell(v___y_304_, v___y_294_, v___y_303_, v_w3_292_);
v___x_346_ = l_Decoder_cell(v___y_294_, v___y_303_, v_f_282_, v_w0_289_);
v___x_347_ = l_Decoder_cell(v___y_304_, v___y_303_, v_f_282_, v_w0_289_);
v___x_348_ = l_Decoder_cell(v_d_280_, v___y_303_, v_f_282_, v_w1_290_);
v___x_349_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_345_, v___x_346_, v___x_347_, v___x_348_);
v___x_350_ = l_Decoder_pick(v_k_273_, v_l_274_, v___x_334_, v___x_339_, v___x_344_, v___x_349_);
v___x_351_ = l_Decoder_cell(v___y_300_, v_e_281_, v_f_282_, v_w2_291_);
v___x_352_ = l_Decoder_cell(v___y_294_, v___y_295_, v___y_300_, v_w3_292_);
v___x_353_ = l_Decoder_cell(v___y_304_, v___y_295_, v___y_300_, v_w3_292_);
v___x_354_ = l_Decoder_cell(v___y_295_, v___y_300_, v_f_282_, v_w0_289_);
v___x_355_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_351_, v___x_352_, v___x_353_, v___x_354_);
v___x_356_ = l_Decoder_cell(v___y_304_, v___y_294_, v___y_300_, v_w3_292_);
v___x_357_ = l_Decoder_cell(v___y_294_, v___y_300_, v_f_282_, v_w0_289_);
v___x_358_ = l_Decoder_cell(v___y_304_, v___y_300_, v_f_282_, v_w0_289_);
v___x_359_ = l_Decoder_cell(v___y_300_, v_e_281_, v_f_282_, v_w1_290_);
v___x_360_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_356_, v___x_357_, v___x_358_, v___x_359_);
v___x_361_ = l_Decoder_cell(v___y_304_, v___y_294_, v___y_295_, v_w3_292_);
v___x_362_ = l_Decoder_cell(v___y_294_, v___y_295_, v_f_282_, v_w0_289_);
v___x_363_ = l_Decoder_cell(v___y_304_, v___y_295_, v_f_282_, v_w0_289_);
v___x_364_ = l_Decoder_cell(v___y_295_, v_e_281_, v_f_282_, v_w1_290_);
v___x_365_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_361_, v___x_362_, v___x_363_, v___x_364_);
v___x_366_ = l_Decoder_cell(v___y_304_, v___y_294_, v_f_282_, v_w0_289_);
v___x_367_ = l_Decoder_cell(v___y_294_, v_e_281_, v_f_282_, v_w1_290_);
v___x_368_ = l_Decoder_cell(v___y_304_, v_e_281_, v_f_282_, v_w1_290_);
v___x_369_ = l_Decoder_cell(v_d_280_, v_e_281_, v_f_282_, v_w2_291_);
v___x_370_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_366_, v___x_367_, v___x_368_, v___x_369_);
v___x_371_ = l_Decoder_pick(v_k_273_, v_l_274_, v___x_355_, v___x_360_, v___x_365_, v___x_370_);
v___x_372_ = l_Decoder_pick(v_m_275_, v_n_276_, v___x_308_, v___x_329_, v___x_350_, v___x_371_);
return v___x_372_;
}
v___jp_373_:
{
uint8_t v___x_383_; 
v___x_383_ = l_Decoder_cell(v___y_382_, v___y_381_, v___y_380_, v_w3_292_);
if (v_a_277_ == 0)
{
v___y_294_ = v___y_382_;
v___y_295_ = v___y_374_;
v___y_296_ = v___y_375_;
v___y_297_ = v___y_376_;
v___y_298_ = v___x_383_;
v___y_299_ = v___y_377_;
v___y_300_ = v___y_378_;
v___y_301_ = v___y_379_;
v___y_302_ = v___y_380_;
v___y_303_ = v___y_381_;
v___y_304_ = v___x_283_;
goto v___jp_293_;
}
else
{
v___y_294_ = v___y_382_;
v___y_295_ = v___y_374_;
v___y_296_ = v___y_375_;
v___y_297_ = v___y_376_;
v___y_298_ = v___x_383_;
v___y_299_ = v___y_377_;
v___y_300_ = v___y_378_;
v___y_301_ = v___y_379_;
v___y_302_ = v___y_380_;
v___y_303_ = v___y_381_;
v___y_304_ = v___x_284_;
goto v___jp_293_;
}
}
v___jp_384_:
{
uint8_t v___x_394_; uint8_t v___x_395_; uint8_t v___x_396_; 
v___x_394_ = l_Decoder_cell(v___y_393_, v___y_392_, v___y_390_, v_w3_292_);
v___x_395_ = l_Decoder_pick(v_i_271_, v_j_272_, v___y_387_, v___y_385_, v___y_391_, v___x_394_);
v___x_396_ = l_Decoder_cell(v_c_279_, v_d_280_, v___y_390_, v_w2_291_);
if (v_b_278_ == 0)
{
v___y_374_ = v___y_393_;
v___y_375_ = v___x_396_;
v___y_376_ = v___x_395_;
v___y_377_ = v___y_386_;
v___y_378_ = v___y_388_;
v___y_379_ = v___y_389_;
v___y_380_ = v___y_390_;
v___y_381_ = v___y_392_;
v___y_382_ = v___x_283_;
goto v___jp_373_;
}
else
{
v___y_374_ = v___y_393_;
v___y_375_ = v___x_396_;
v___y_376_ = v___x_395_;
v___y_377_ = v___y_386_;
v___y_378_ = v___y_388_;
v___y_379_ = v___y_389_;
v___y_380_ = v___y_390_;
v___y_381_ = v___y_392_;
v___y_382_ = v___x_284_;
goto v___jp_373_;
}
}
v___jp_397_:
{
uint8_t v___x_401_; uint8_t v___x_402_; uint8_t v___x_403_; uint8_t v___x_404_; uint8_t v___x_405_; uint8_t v___x_406_; uint8_t v___x_407_; uint8_t v___x_408_; uint8_t v___x_409_; uint8_t v___x_410_; uint8_t v___x_411_; uint8_t v___x_412_; uint8_t v___x_413_; 
v___x_401_ = l_Decoder_cell(v___y_398_, v___y_399_, v___y_400_, v_w0_289_);
v___x_402_ = l_Decoder_cell(v_a_277_, v___y_399_, v___y_400_, v_w1_290_);
v___x_403_ = l_Decoder_cell(v_b_278_, v___y_399_, v___y_400_, v_w1_290_);
v___x_404_ = l_Decoder_cell(v_a_277_, v_b_278_, v___y_400_, v_w2_291_);
v___x_405_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_401_, v___x_402_, v___x_403_, v___x_404_);
v___x_406_ = l_Decoder_cell(v_c_279_, v___y_399_, v___y_400_, v_w1_290_);
v___x_407_ = l_Decoder_cell(v_a_277_, v_c_279_, v___y_400_, v_w2_291_);
v___x_408_ = l_Decoder_cell(v_b_278_, v_c_279_, v___y_400_, v_w2_291_);
v___x_409_ = l_Decoder_cell(v___y_398_, v___y_399_, v___y_400_, v_w3_292_);
v___x_410_ = l_Decoder_pick(v_i_271_, v_j_272_, v___x_406_, v___x_407_, v___x_408_, v___x_409_);
v___x_411_ = l_Decoder_cell(v_d_280_, v___y_399_, v___y_400_, v_w1_290_);
v___x_412_ = l_Decoder_cell(v_a_277_, v_d_280_, v___y_400_, v_w2_291_);
v___x_413_ = l_Decoder_cell(v_b_278_, v_d_280_, v___y_400_, v_w2_291_);
if (v_c_279_ == 0)
{
v___y_385_ = v___x_412_;
v___y_386_ = v___x_410_;
v___y_387_ = v___x_411_;
v___y_388_ = v___y_398_;
v___y_389_ = v___x_405_;
v___y_390_ = v___y_400_;
v___y_391_ = v___x_413_;
v___y_392_ = v___y_399_;
v___y_393_ = v___x_283_;
goto v___jp_384_;
}
else
{
v___y_385_ = v___x_412_;
v___y_386_ = v___x_410_;
v___y_387_ = v___x_411_;
v___y_388_ = v___y_398_;
v___y_389_ = v___x_405_;
v___y_390_ = v___y_400_;
v___y_391_ = v___x_413_;
v___y_392_ = v___y_399_;
v___y_393_ = v___x_284_;
goto v___jp_384_;
}
}
v___jp_414_:
{
if (v_f_282_ == 0)
{
v___y_398_ = v___y_415_;
v___y_399_ = v___y_416_;
v___y_400_ = v___x_283_;
goto v___jp_397_;
}
else
{
v___y_398_ = v___y_415_;
v___y_399_ = v___y_416_;
v___y_400_ = v___x_284_;
goto v___jp_397_;
}
}
v___jp_417_:
{
if (v_e_281_ == 0)
{
v___y_415_ = v___y_418_;
v___y_416_ = v___x_283_;
goto v___jp_414_;
}
else
{
v___y_415_ = v___y_418_;
v___y_416_ = v___x_284_;
goto v___jp_414_;
}
}
}
}
static inline uint8_t l_Decoder_implementation(uint8_t v_a_541_, uint8_t v_b_542_, uint8_t v_c_543_, uint8_t v_d_544_, uint8_t v_e_545_, uint8_t v_f_546_, uint8_t v_g_547_, uint8_t v_h_548_, uint8_t v_i_549_, uint8_t v_j_550_, uint8_t v_k_551_, uint8_t v_l_552_, uint8_t v_m_553_, uint8_t v_n_554_, uint8_t v_o_555_, uint8_t v_p_556_){
_start:
{
uint8_t v___x_557_; 
v___x_557_ = l_Decoder_routed(v_i_549_, v_j_550_, v_k_551_, v_l_552_, v_m_553_, v_n_554_, v_a_541_, v_b_542_, v_c_543_, v_d_544_, v_e_545_, v_f_546_);
if (v___x_557_ == 0)
{
return v___x_557_;
}
else
{
uint8_t v___x_558_; 
v___x_558_ = l_Decoder_agree(v_g_547_, v_o_555_);
if (v___x_558_ == 0)
{
return v___x_558_;
}
else
{
if (v_p_556_ == 0)
{
uint8_t v___x_559_; 
v___x_559_ = l_Decoder_agree(v_h_548_, v___x_558_);
return v___x_559_;
}
else
{
uint8_t v___x_560_; uint8_t v___x_561_; 
v___x_560_ = 0;
v___x_561_ = l_Decoder_agree(v_h_548_, v___x_560_);
return v___x_561_;
}
}
}
}
}
static inline uint64_t l_Decoder_drive(uint8_t v_x_206_){
_start:
{
if (v_x_206_ == 0)
{
uint64_t v___x_207_; 
v___x_207_ = 0ULL;
return v___x_207_;
}
else
{
uint64_t v___x_208_; 
v___x_208_ = 1ULL;
return v___x_208_;
}
}
}
static inline uint64_t l_Decoder_query(uint64_t v_a_596_, uint64_t v_b_597_, uint64_t v_c_598_, uint64_t v_d_599_, uint64_t v_e_600_, uint64_t v_f_601_, uint64_t v_g_602_, uint64_t v_h_603_, uint64_t v_i_604_, uint64_t v_j_605_, uint64_t v_k_606_, uint64_t v_l_607_, uint64_t v_m_608_, uint64_t v_n_609_, uint64_t v_o_610_, uint64_t v_p_611_){
_start:
{
uint8_t v___x_612_; uint8_t v___x_613_; uint8_t v___x_614_; uint8_t v___x_615_; uint8_t v___x_616_; uint8_t v___x_617_; uint8_t v___x_618_; uint8_t v___x_619_; uint8_t v___x_620_; uint8_t v___x_621_; uint8_t v___x_622_; uint8_t v___x_623_; uint8_t v___x_624_; uint8_t v___x_625_; uint8_t v___x_626_; uint8_t v___x_627_; uint8_t v___x_628_; uint64_t v___x_629_; 
v___x_612_ = l_Decoder_sense(v_a_596_);
v___x_613_ = l_Decoder_sense(v_b_597_);
v___x_614_ = l_Decoder_sense(v_c_598_);
v___x_615_ = l_Decoder_sense(v_d_599_);
v___x_616_ = l_Decoder_sense(v_e_600_);
v___x_617_ = l_Decoder_sense(v_f_601_);
v___x_618_ = l_Decoder_sense(v_g_602_);
v___x_619_ = l_Decoder_sense(v_h_603_);
v___x_620_ = l_Decoder_sense(v_i_604_);
v___x_621_ = l_Decoder_sense(v_j_605_);
v___x_622_ = l_Decoder_sense(v_k_606_);
v___x_623_ = l_Decoder_sense(v_l_607_);
v___x_624_ = l_Decoder_sense(v_m_608_);
v___x_625_ = l_Decoder_sense(v_n_609_);
v___x_626_ = l_Decoder_sense(v_o_610_);
v___x_627_ = l_Decoder_sense(v_p_611_);
v___x_628_ = l_Decoder_implementation(v___x_612_, v___x_613_, v___x_614_, v___x_615_, v___x_616_, v___x_617_, v___x_618_, v___x_619_, v___x_620_, v___x_621_, v___x_622_, v___x_623_, v___x_624_, v___x_625_, v___x_626_, v___x_627_);
v___x_629_ = l_Decoder_drive(v___x_628_);
return v___x_629_;
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
