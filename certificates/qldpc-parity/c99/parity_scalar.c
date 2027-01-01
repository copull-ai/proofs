/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2027 Natsuki Yamaguchi, Copull | https://copull.ai */
/* https://github.com/copull-ai/proofs */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
/* Unmodified eighteen-function distinguished-site and parity accounting word kernel emitted by Lean 4.36.0 for Parity. */
#include <stdint.h>
#define COPULL_Q_l_QldpcCongruentProof_flag
#define COPULL_Q_l_QldpcCongruentProof_bit
#define COPULL_Q_l_CopullParity_rareSite
#define COPULL_Q_l_CopullParity_countStep
#define COPULL_Q_l_QldpcCongruentProof_toggle
#define COPULL_Q_l_CopullParity_one
#define COPULL_Q_l_CopullParity_two
#define COPULL_Q_l_CopullParity_readEvent
#define COPULL_Q_l_CopullParity_rawStep
#define COPULL_Q_l_CopullParity_mark
#define COPULL_Q_l_CopullParity_fitsWord
#define COPULL_Q_l_CopullParity_outsideWord
#define COPULL_Q_l_CopullParity_shapeWord
#define COPULL_Q_l_CopullParity_capacityWord
#define COPULL_Q_l_CopullParity_insideWord
#define COPULL_Q_l_CopullParity_groupWord
#define COPULL_Q_l_CopullParity_rejectWord
#define COPULL_Q_l_CopullParity_nextFailure

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
COPULL_Q_l_QldpcCongruentProof_flag uint8_t l_QldpcCongruentProof_flag(uint64_t);
COPULL_Q_l_QldpcCongruentProof_bit uint64_t l_QldpcCongruentProof_bit(uint8_t);
COPULL_Q_l_CopullParity_rareSite uint64_t l_CopullParity_rareSite(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_countStep uint64_t l_CopullParity_countStep(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_toggle uint8_t l_QldpcCongruentProof_toggle(uint8_t, uint8_t);
COPULL_Q_l_CopullParity_one uint8_t l_CopullParity_one(uint64_t);
COPULL_Q_l_CopullParity_two uint8_t l_CopullParity_two(uint64_t);
COPULL_Q_l_CopullParity_readEvent uint64_t l_CopullParity_readEvent(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_rawStep uint64_t l_CopullParity_rawStep(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_mark uint64_t l_CopullParity_mark(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_fitsWord uint8_t l_CopullParity_fitsWord(uint64_t, uint64_t);
COPULL_Q_l_CopullParity_outsideWord uint8_t l_CopullParity_outsideWord(uint64_t, uint64_t);
COPULL_Q_l_CopullParity_shapeWord uint8_t l_CopullParity_shapeWord(uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_capacityWord uint8_t l_CopullParity_capacityWord(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_insideWord uint8_t l_CopullParity_insideWord(uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_groupWord uint8_t l_CopullParity_groupWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_rejectWord uint64_t l_CopullParity_rejectWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_CopullParity_nextFailure uint64_t l_CopullParity_nextFailure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
COPULL_Q_l_QldpcCongruentProof_flag uint8_t l_QldpcCongruentProof_flag(uint64_t v_x_47_){
_start:
{
uint64_t v___x_48_; uint8_t v___x_49_; 
v___x_48_ = 1ULL;
v___x_49_ = lean_uint64_dec_lt(v_x_47_, v___x_48_);
if (v___x_49_ == 0)
{
uint8_t v___x_50_; 
v___x_50_ = 1;
return v___x_50_;
}
else
{
uint8_t v___x_51_; 
v___x_51_ = 0;
return v___x_51_;
}
}
}
COPULL_Q_l_QldpcCongruentProof_bit uint64_t l_QldpcCongruentProof_bit(uint8_t v_a_40_){
_start:
{
if (v_a_40_ == 0)
{
uint64_t v___x_41_; 
v___x_41_ = 0ULL;
return v___x_41_;
}
else
{
uint64_t v___x_42_; 
v___x_42_ = 1ULL;
return v___x_42_;
}
}
}
COPULL_Q_l_CopullParity_rareSite uint64_t l_CopullParity_rareSite(uint64_t v_place_117_, uint64_t v_one_118_, uint64_t v_listed_119_, uint64_t v_space_120_){
_start:
{
uint8_t v___x_121_; 
v___x_121_ = l_QldpcCongruentProof_flag(v_place_117_);
if (v___x_121_ == 0)
{
uint64_t v___x_122_; 
v___x_122_ = l_QldpcCongruentProof_bit(v___x_121_);
return v___x_122_;
}
else
{
uint8_t v___x_123_; 
v___x_123_ = l_QldpcCongruentProof_flag(v_one_118_);
if (v___x_123_ == 0)
{
uint64_t v___x_124_; 
v___x_124_ = l_QldpcCongruentProof_bit(v___x_123_);
return v___x_124_;
}
else
{
uint8_t v___x_125_; 
v___x_125_ = l_QldpcCongruentProof_flag(v_listed_119_);
if (v___x_125_ == 0)
{
uint64_t v___x_126_; 
v___x_126_ = l_QldpcCongruentProof_bit(v___x_125_);
return v___x_126_;
}
else
{
uint8_t v___x_127_; uint64_t v___x_128_; 
v___x_127_ = l_QldpcCongruentProof_flag(v_space_120_);
v___x_128_ = l_QldpcCongruentProof_bit(v___x_127_);
return v___x_128_;
}
}
}
}
}
COPULL_Q_l_CopullParity_countStep uint64_t l_CopullParity_countStep(uint64_t v_s_170_, uint64_t v_p_171_, uint64_t v_h_172_, uint64_t v_f_173_, uint64_t v_r_174_){
_start:
{
uint64_t v___x_175_; uint64_t v___x_176_; 
v___x_175_ = l_CopullParity_rareSite(v_p_171_, v_h_172_, v_f_173_, v_r_174_);
v___x_176_ = lean_uint64_add(v_s_170_, v___x_175_);
return v___x_176_;
}
}
COPULL_Q_l_QldpcCongruentProof_toggle uint8_t l_QldpcCongruentProof_toggle(uint8_t v_a_31_, uint8_t v_b_32_){
_start:
{
if (v_a_31_ == 0)
{
return v_b_32_;
}
else
{
if (v_b_32_ == 0)
{
return v_a_31_;
}
else
{
uint8_t v___x_33_; 
v___x_33_ = 0;
return v___x_33_;
}
}
}
}
COPULL_Q_l_CopullParity_one uint8_t l_CopullParity_one(uint64_t v_x_302_){
_start:
{
uint64_t v___x_303_; uint8_t v___x_304_; uint64_t v___x_305_; uint8_t v___x_306_; uint8_t v___x_307_; 
v___x_303_ = 1ULL;
v___x_304_ = lean_uint64_dec_lt(v_x_302_, v___x_303_);
v___x_305_ = 2ULL;
v___x_306_ = lean_uint64_dec_lt(v_x_302_, v___x_305_);
v___x_307_ = l_QldpcCongruentProof_toggle(v___x_304_, v___x_306_);
return v___x_307_;
}
}
COPULL_Q_l_CopullParity_two uint8_t l_CopullParity_two(uint64_t v_x_312_){
_start:
{
uint64_t v___x_313_; uint8_t v___x_314_; uint64_t v___x_315_; uint8_t v___x_316_; uint8_t v___x_317_; 
v___x_313_ = 2ULL;
v___x_314_ = lean_uint64_dec_lt(v_x_312_, v___x_313_);
v___x_315_ = 3ULL;
v___x_316_ = lean_uint64_dec_lt(v_x_312_, v___x_315_);
v___x_317_ = l_QldpcCongruentProof_toggle(v___x_314_, v___x_316_);
return v___x_317_;
}
}
COPULL_Q_l_CopullParity_readEvent uint64_t l_CopullParity_readEvent(uint64_t v_p_340_, uint64_t v_h_341_, uint64_t v_f_342_, uint64_t v_r_343_){
_start:
{
uint8_t v___x_344_; uint64_t v___x_345_; uint8_t v___x_346_; uint64_t v___x_347_; uint8_t v___x_348_; uint64_t v___x_349_; uint64_t v___x_350_; 
v___x_344_ = l_CopullParity_one(v_h_341_);
v___x_345_ = l_QldpcCongruentProof_bit(v___x_344_);
v___x_346_ = l_CopullParity_one(v_f_342_);
v___x_347_ = l_QldpcCongruentProof_bit(v___x_346_);
v___x_348_ = l_CopullParity_two(v_r_343_);
v___x_349_ = l_QldpcCongruentProof_bit(v___x_348_);
v___x_350_ = l_CopullParity_rareSite(v_p_340_, v___x_345_, v___x_347_, v___x_349_);
return v___x_350_;
}
}
COPULL_Q_l_CopullParity_rawStep uint64_t l_CopullParity_rawStep(uint64_t v_s_361_, uint64_t v_p_362_, uint64_t v_h_363_, uint64_t v_f_364_, uint64_t v_r_365_){
_start:
{
uint64_t v___x_366_; uint64_t v___x_367_; 
v___x_366_ = l_CopullParity_readEvent(v_p_362_, v_h_363_, v_f_364_, v_r_365_);
v___x_367_ = lean_uint64_add(v_s_361_, v___x_366_);
return v___x_367_;
}
}
COPULL_Q_l_CopullParity_mark uint64_t l_CopullParity_mark(uint64_t v_prior_423_, uint64_t v_charge_424_, uint64_t v_reserve_425_){
_start:
{
uint8_t v___x_426_; 
v___x_426_ = lean_uint64_dec_lt(v_reserve_425_, v_charge_424_);
if (v___x_426_ == 0)
{
return v_prior_423_;
}
else
{
uint64_t v___x_427_; 
v___x_427_ = 1ULL;
return v___x_427_;
}
}
}
COPULL_Q_l_CopullParity_fitsWord uint8_t l_CopullParity_fitsWord(uint64_t v_x_486_, uint64_t v_y_487_){
_start:
{
uint8_t v___x_488_; 
v___x_488_ = lean_uint64_dec_lt(v_y_487_, v_x_486_);
if (v___x_488_ == 0)
{
uint8_t v___x_489_; 
v___x_489_ = 1;
return v___x_489_;
}
else
{
uint8_t v___x_490_; 
v___x_490_ = 0;
return v___x_490_;
}
}
}
COPULL_Q_l_CopullParity_outsideWord uint8_t l_CopullParity_outsideWord(uint64_t v_f_553_, uint64_t v_v_554_){
_start:
{
uint64_t v___x_555_; uint8_t v___x_556_; 
v___x_555_ = 1ULL;
v___x_556_ = lean_uint64_dec_lt(v_f_553_, v___x_555_);
if (v___x_556_ == 0)
{
uint64_t v___x_557_; uint8_t v___x_558_; 
v___x_557_ = 0ULL;
v___x_558_ = l_CopullParity_fitsWord(v_v_554_, v___x_557_);
return v___x_558_;
}
else
{
uint64_t v___x_559_; uint8_t v___x_560_; 
v___x_559_ = 3ULL;
v___x_560_ = l_CopullParity_fitsWord(v_v_554_, v___x_559_);
return v___x_560_;
}
}
}
COPULL_Q_l_CopullParity_shapeWord uint8_t l_CopullParity_shapeWord(uint64_t v_h_497_, uint64_t v_f_498_, uint64_t v_r_499_){
_start:
{
uint64_t v___x_500_; uint8_t v___x_501_; 
v___x_500_ = 1ULL;
v___x_501_ = l_CopullParity_fitsWord(v___x_500_, v_h_497_);
if (v___x_501_ == 0)
{
return v___x_501_;
}
else
{
uint8_t v___x_502_; 
v___x_502_ = l_CopullParity_fitsWord(v_f_498_, v_h_497_);
if (v___x_502_ == 0)
{
return v___x_502_;
}
else
{
uint64_t v___x_503_; uint8_t v___x_504_; 
v___x_503_ = 3ULL;
v___x_504_ = l_CopullParity_fitsWord(v_h_497_, v___x_503_);
if (v___x_504_ == 0)
{
return v___x_504_;
}
else
{
uint8_t v___x_505_; 
v___x_505_ = l_CopullParity_fitsWord(v_r_499_, v___x_503_);
if (v___x_505_ == 0)
{
return v___x_505_;
}
else
{
uint64_t v___x_506_; uint8_t v___x_507_; 
v___x_506_ = lean_uint64_add(v_h_497_, v_r_499_);
v___x_507_ = l_CopullParity_fitsWord(v___x_506_, v___x_503_);
return v___x_507_;
}
}
}
}
}
}
COPULL_Q_l_CopullParity_capacityWord uint8_t l_CopullParity_capacityWord(uint64_t v_h_516_, uint64_t v_f_517_, uint64_t v_r_518_, uint64_t v_v_519_){
_start:
{
uint64_t v___x_520_; uint8_t v___x_521_; 
v___x_520_ = 12ULL;
v___x_521_ = l_CopullParity_fitsWord(v_v_519_, v___x_520_);
if (v___x_521_ == 0)
{
return v___x_521_;
}
else
{
uint64_t v___x_522_; uint64_t v___x_523_; uint64_t v___x_524_; uint64_t v___x_525_; uint8_t v___x_526_; 
v___x_522_ = lean_uint64_add(v_v_519_, v_f_517_);
v___x_523_ = 3ULL;
v___x_524_ = lean_uint64_mul(v___x_523_, v_r_518_);
v___x_525_ = lean_uint64_add(v___x_524_, v_h_516_);
v___x_526_ = l_CopullParity_fitsWord(v___x_522_, v___x_525_);
return v___x_526_;
}
}
}
COPULL_Q_l_CopullParity_insideWord uint8_t l_CopullParity_insideWord(uint64_t v_h_537_, uint64_t v_f_538_, uint64_t v_r_539_, uint64_t v_v_540_){
_start:
{
uint8_t v___x_541_; 
v___x_541_ = l_CopullParity_shapeWord(v_h_537_, v_f_538_, v_r_539_);
if (v___x_541_ == 0)
{
return v___x_541_;
}
else
{
uint8_t v___x_542_; 
v___x_542_ = l_CopullParity_capacityWord(v_h_537_, v_f_538_, v_r_539_, v_v_540_);
return v___x_542_;
}
}
}
COPULL_Q_l_CopullParity_groupWord uint8_t l_CopullParity_groupWord(uint64_t v_p_567_, uint64_t v_h_568_, uint64_t v_f_569_, uint64_t v_r_570_, uint64_t v_v_571_){
_start:
{
uint8_t v___x_572_; 
v___x_572_ = l_QldpcCongruentProof_flag(v_p_567_);
if (v___x_572_ == 0)
{
uint8_t v___x_573_; 
v___x_573_ = l_CopullParity_outsideWord(v_f_569_, v_v_571_);
return v___x_573_;
}
else
{
uint8_t v___x_574_; 
v___x_574_ = l_CopullParity_insideWord(v_h_568_, v_f_569_, v_r_570_, v_v_571_);
return v___x_574_;
}
}
}
COPULL_Q_l_CopullParity_rejectWord uint64_t l_CopullParity_rejectWord(uint64_t v_p_587_, uint64_t v_h_588_, uint64_t v_f_589_, uint64_t v_r_590_, uint64_t v_v_591_){
_start:
{
uint8_t v___x_592_; 
v___x_592_ = l_CopullParity_groupWord(v_p_587_, v_h_588_, v_f_589_, v_r_590_, v_v_591_);
if (v___x_592_ == 0)
{
uint64_t v___x_593_; 
v___x_593_ = 1ULL;
return v___x_593_;
}
else
{
uint64_t v___x_594_; 
v___x_594_ = 0ULL;
return v___x_594_;
}
}
}
COPULL_Q_l_CopullParity_nextFailure uint64_t l_CopullParity_nextFailure(uint64_t v_s_607_, uint64_t v_p_608_, uint64_t v_h_609_, uint64_t v_f_610_, uint64_t v_r_611_, uint64_t v_v_612_){
_start:
{
uint64_t v___x_613_; uint64_t v___x_614_; uint64_t v___x_615_; 
v___x_613_ = l_CopullParity_rejectWord(v_p_608_, v_h_609_, v_f_610_, v_r_611_, v_v_612_);
v___x_614_ = 0ULL;
v___x_615_ = l_CopullParity_mark(v_s_607_, v___x_613_, v___x_614_);
return v___x_615_;
}
}
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
