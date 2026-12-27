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
static inline uint8_t l_SquarePatch_sense(uint64_t v_x_307_);
static inline uint8_t l_SquarePatch_agree(uint8_t v_x_298_, uint8_t v_y_299_);
static inline uint8_t l_SquarePatch_new0(uint8_t v_a_705_, uint8_t v_b_706_, uint8_t v_c_707_, uint8_t v_d_708_, uint8_t v_e_709_, uint8_t v_h_710_, uint8_t v_k_711_);
static inline uint8_t l_SquarePatch_new1(uint8_t v_a_738_, uint8_t v_b_739_, uint8_t v_c_740_, uint8_t v_d_741_, uint8_t v_e_742_, uint8_t v_h_743_, uint8_t v_k_744_);
static inline uint8_t l_SquarePatch_new2(uint8_t v_a_769_, uint8_t v_b_770_, uint8_t v_c_771_, uint8_t v_d_772_, uint8_t v_e_773_, uint8_t v_h_774_);
static inline uint8_t l_SquarePatch_new3(uint8_t v_a_795_, uint8_t v_b_796_, uint8_t v_c_797_, uint8_t v_d_798_, uint8_t v_e_799_, uint8_t v_h_800_, uint8_t v_k_801_);
static inline uint8_t l_SquarePatch_new4(uint8_t v_a_829_, uint8_t v_b_830_, uint8_t v_c_831_, uint8_t v_d_832_);
static inline uint8_t l_SquarePatch_new5(uint8_t v_a_848_, uint8_t v_b_849_, uint8_t v_c_850_, uint8_t v_d_851_, uint8_t v_e_852_);
static inline uint8_t l_SquarePatch_new6(uint8_t v_a_873_, uint8_t v_b_874_, uint8_t v_c_875_, uint8_t v_d_876_, uint8_t v_e_877_, uint8_t v_h_878_, uint8_t v_k_879_);
static inline uint8_t l_SquarePatch_new(uint8_t v_u_907_, uint8_t v_v_908_, uint8_t v_w_909_, uint8_t v_a_910_, uint8_t v_b_911_, uint8_t v_c_912_, uint8_t v_d_913_, uint8_t v_e_914_, uint8_t v_h_915_, uint8_t v_k_916_);
static inline uint64_t l_SquarePatch_drive(uint8_t v_b_316_);
static inline uint64_t l_SquarePatch_query(uint64_t v_u_947_, uint64_t v_v_948_, uint64_t v_w_949_, uint64_t v_a_950_, uint64_t v_b_951_, uint64_t v_c_952_, uint64_t v_d_953_, uint64_t v_e_954_, uint64_t v_h_955_, uint64_t v_k_956_);
static inline uint8_t l_SquarePatch_old0(uint8_t v_a_450_, uint8_t v_b_451_, uint8_t v_c_452_, uint8_t v_d_453_, uint8_t v_e_454_, uint8_t v_h_455_, uint8_t v_k_456_);
static inline uint8_t l_SquarePatch_old1(uint8_t v_a_486_, uint8_t v_b_487_, uint8_t v_c_488_, uint8_t v_d_489_, uint8_t v_e_490_, uint8_t v_h_491_, uint8_t v_k_492_);
static inline uint8_t l_SquarePatch_old2(uint8_t v_a_520_, uint8_t v_b_521_, uint8_t v_c_522_, uint8_t v_d_523_, uint8_t v_e_524_, uint8_t v_h_525_);
static inline uint8_t l_SquarePatch_old3(uint8_t v_a_549_, uint8_t v_b_550_, uint8_t v_c_551_, uint8_t v_d_552_, uint8_t v_e_553_, uint8_t v_h_554_, uint8_t v_k_555_);
static inline uint8_t l_SquarePatch_old4(uint8_t v_a_583_, uint8_t v_b_584_, uint8_t v_c_585_, uint8_t v_d_586_);
static inline uint8_t l_SquarePatch_old5(uint8_t v_a_605_, uint8_t v_b_606_, uint8_t v_c_607_, uint8_t v_d_608_, uint8_t v_e_609_);
static inline uint8_t l_SquarePatch_old6(uint8_t v_a_631_, uint8_t v_b_632_, uint8_t v_c_633_, uint8_t v_d_634_, uint8_t v_e_635_, uint8_t v_h_636_, uint8_t v_k_637_);
static inline uint8_t l_SquarePatch_old(uint8_t v_u_665_, uint8_t v_v_666_, uint8_t v_w_667_, uint8_t v_a_668_, uint8_t v_b_669_, uint8_t v_c_670_, uint8_t v_d_671_, uint8_t v_e_672_, uint8_t v_h_673_, uint8_t v_k_674_);
static inline uint8_t l_SquarePatch_sense(uint64_t v_x_307_){
_start:
{
uint64_t v___x_308_; uint8_t v___x_309_; 
v___x_308_ = 1ULL;
v___x_309_ = lean_uint64_dec_lt(v_x_307_, v___x_308_);
if (v___x_309_ == 0)
{
uint8_t v___x_310_; 
v___x_310_ = 1;
return v___x_310_;
}
else
{
uint8_t v___x_311_; 
v___x_311_ = 0;
return v___x_311_;
}
}
}
static inline uint8_t l_SquarePatch_agree(uint8_t v_x_298_, uint8_t v_y_299_){
_start:
{
if (v_x_298_ == 0)
{
if (v_y_299_ == 0)
{
uint8_t v___x_300_; 
v___x_300_ = 1;
return v___x_300_;
}
else
{
return v_x_298_;
}
}
else
{
return v_y_299_;
}
}
}
static inline uint8_t l_SquarePatch_new0(uint8_t v_a_705_, uint8_t v_b_706_, uint8_t v_c_707_, uint8_t v_d_708_, uint8_t v_e_709_, uint8_t v_h_710_, uint8_t v_k_711_){
_start:
{
uint8_t v___y_713_; uint8_t v___y_716_; uint8_t v___y_719_; 
if (v_d_708_ == 0)
{
if (v_e_709_ == 0)
{
if (v_b_706_ == 0)
{
v___y_716_ = v_k_711_;
goto v___jp_715_;
}
else
{
v___y_716_ = v_b_706_;
goto v___jp_715_;
}
}
else
{
if (v_b_706_ == 0)
{
v___y_719_ = v_b_706_;
goto v___jp_718_;
}
else
{
v___y_719_ = v_k_711_;
goto v___jp_718_;
}
}
}
else
{
if (v_b_706_ == 0)
{
if (v_k_711_ == 0)
{
v___y_713_ = v_e_709_;
goto v___jp_712_;
}
else
{
v___y_713_ = v_b_706_;
goto v___jp_712_;
}
}
else
{
if (v_e_709_ == 0)
{
v___y_713_ = v_k_711_;
goto v___jp_712_;
}
else
{
uint8_t v___x_721_; 
v___x_721_ = 0;
v___y_713_ = v___x_721_;
goto v___jp_712_;
}
}
}
v___jp_712_:
{
uint8_t v_t0_714_; 
v_t0_714_ = l_SquarePatch_agree(v_h_710_, v___y_713_);
if (v_t0_714_ == 0)
{
if (v_h_710_ == 0)
{
if (v_e_709_ == 0)
{
if (v_a_705_ == 0)
{
return v_k_711_;
}
else
{
return v_a_705_;
}
}
else
{
if (v_a_705_ == 0)
{
return v_a_705_;
}
else
{
return v_k_711_;
}
}
}
else
{
if (v_c_707_ == 0)
{
return v_h_710_;
}
else
{
return v_t0_714_;
}
}
}
else
{
if (v_h_710_ == 0)
{
return v_c_707_;
}
else
{
if (v_e_709_ == 0)
{
if (v_a_705_ == 0)
{
return v_k_711_;
}
else
{
return v_a_705_;
}
}
else
{
if (v_a_705_ == 0)
{
return v_a_705_;
}
else
{
return v_k_711_;
}
}
}
}
}
v___jp_715_:
{
uint8_t v___x_717_; 
v___x_717_ = l_SquarePatch_agree(v_a_705_, v___y_716_);
v___y_713_ = v___x_717_;
goto v___jp_712_;
}
v___jp_718_:
{
uint8_t v___x_720_; 
v___x_720_ = l_SquarePatch_agree(v_a_705_, v___y_719_);
v___y_713_ = v___x_720_;
goto v___jp_712_;
}
}
}
static inline uint8_t l_SquarePatch_new1(uint8_t v_a_738_, uint8_t v_b_739_, uint8_t v_c_740_, uint8_t v_d_741_, uint8_t v_e_742_, uint8_t v_h_743_, uint8_t v_k_744_){
_start:
{
uint8_t v___y_746_; uint8_t v___y_750_; 
if (v_h_743_ == 0)
{
if (v_b_739_ == 0)
{
v___y_750_ = v_c_740_;
goto v___jp_749_;
}
else
{
v___y_750_ = v_b_739_;
goto v___jp_749_;
}
}
else
{
if (v_b_739_ == 0)
{
v___y_750_ = v_b_739_;
goto v___jp_749_;
}
else
{
v___y_750_ = v_c_740_;
goto v___jp_749_;
}
}
v___jp_745_:
{
uint8_t v___x_747_; uint8_t v___x_748_; 
v___x_747_ = l_SquarePatch_agree(v_k_744_, v___y_746_);
v___x_748_ = l_SquarePatch_agree(v_a_738_, v___x_747_);
return v___x_748_;
}
v___jp_749_:
{
uint8_t v___x_751_; uint8_t v_t0_752_; 
v___x_751_ = l_SquarePatch_agree(v_e_742_, v___y_750_);
v_t0_752_ = l_SquarePatch_agree(v_d_741_, v___x_751_);
if (v_t0_752_ == 0)
{
if (v_d_741_ == 0)
{
v___y_746_ = v_e_742_;
goto v___jp_745_;
}
else
{
v___y_746_ = v_d_741_;
goto v___jp_745_;
}
}
else
{
if (v_d_741_ == 0)
{
v___y_746_ = v_d_741_;
goto v___jp_745_;
}
else
{
v___y_746_ = v_e_742_;
goto v___jp_745_;
}
}
}
}
}
static inline uint8_t l_SquarePatch_new2(uint8_t v_a_769_, uint8_t v_b_770_, uint8_t v_c_771_, uint8_t v_d_772_, uint8_t v_e_773_, uint8_t v_h_774_){
_start:
{
uint8_t v___y_776_; 
if (v_d_772_ == 0)
{
uint8_t v___x_779_; 
v___x_779_ = l_SquarePatch_agree(v_a_769_, v_b_770_);
if (v___x_779_ == 0)
{
uint8_t v___x_780_; 
v___x_780_ = 1;
v___y_776_ = v___x_780_;
goto v___jp_775_;
}
else
{
v___y_776_ = v_d_772_;
goto v___jp_775_;
}
}
else
{
v___y_776_ = v_c_771_;
goto v___jp_775_;
}
v___jp_775_:
{
uint8_t v___x_777_; uint8_t v___x_778_; 
v___x_777_ = l_SquarePatch_agree(v_h_774_, v___y_776_);
v___x_778_ = l_SquarePatch_agree(v_e_773_, v___x_777_);
return v___x_778_;
}
}
}
static inline uint8_t l_SquarePatch_new3(uint8_t v_a_795_, uint8_t v_b_796_, uint8_t v_c_797_, uint8_t v_d_798_, uint8_t v_e_799_, uint8_t v_h_800_, uint8_t v_k_801_){
_start:
{
uint8_t v___y_803_; uint8_t v___y_808_; 
if (v_d_798_ == 0)
{
uint8_t v___x_811_; 
v___x_811_ = l_SquarePatch_agree(v_a_795_, v_b_796_);
if (v___x_811_ == 0)
{
uint8_t v___x_812_; 
v___x_812_ = 1;
v___y_808_ = v___x_812_;
goto v___jp_807_;
}
else
{
v___y_808_ = v_d_798_;
goto v___jp_807_;
}
}
else
{
v___y_808_ = v_c_797_;
goto v___jp_807_;
}
v___jp_802_:
{
uint8_t v___x_804_; 
v___x_804_ = l_SquarePatch_agree(v_k_801_, v___y_803_);
if (v___x_804_ == 0)
{
uint8_t v___x_805_; 
v___x_805_ = 1;
return v___x_805_;
}
else
{
uint8_t v___x_806_; 
v___x_806_ = 0;
return v___x_806_;
}
}
v___jp_807_:
{
uint8_t v___x_809_; uint8_t v_t0_810_; 
v___x_809_ = l_SquarePatch_agree(v_h_800_, v___y_808_);
v_t0_810_ = l_SquarePatch_agree(v_e_799_, v___x_809_);
if (v_t0_810_ == 0)
{
if (v_e_799_ == 0)
{
v___y_803_ = v_h_800_;
goto v___jp_802_;
}
else
{
v___y_803_ = v_e_799_;
goto v___jp_802_;
}
}
else
{
if (v_e_799_ == 0)
{
v___y_803_ = v_e_799_;
goto v___jp_802_;
}
else
{
v___y_803_ = v_h_800_;
goto v___jp_802_;
}
}
}
}
}
static inline uint8_t l_SquarePatch_new4(uint8_t v_a_829_, uint8_t v_b_830_, uint8_t v_c_831_, uint8_t v_d_832_){
_start:
{
uint8_t v___y_834_; 
if (v_a_829_ == 0)
{
v___y_834_ = v_c_831_;
goto v___jp_833_;
}
else
{
uint8_t v___x_837_; 
v___x_837_ = 0;
v___y_834_ = v___x_837_;
goto v___jp_833_;
}
v___jp_833_:
{
uint8_t v___x_835_; uint8_t v___x_836_; 
v___x_835_ = l_SquarePatch_agree(v_d_832_, v___y_834_);
v___x_836_ = l_SquarePatch_agree(v_b_830_, v___x_835_);
return v___x_836_;
}
}
}
static inline uint8_t l_SquarePatch_new5(uint8_t v_a_848_, uint8_t v_b_849_, uint8_t v_c_850_, uint8_t v_d_851_, uint8_t v_e_852_){
_start:
{
uint8_t v___y_854_; 
if (v_a_848_ == 0)
{
v___y_854_ = v_c_850_;
goto v___jp_853_;
}
else
{
uint8_t v___x_860_; 
v___x_860_ = 0;
v___y_854_ = v___x_860_;
goto v___jp_853_;
}
v___jp_853_:
{
uint8_t v___x_855_; uint8_t v_t0_856_; 
v___x_855_ = l_SquarePatch_agree(v_d_851_, v___y_854_);
v_t0_856_ = l_SquarePatch_agree(v_b_849_, v___x_855_);
if (v_t0_856_ == 0)
{
uint8_t v___x_857_; uint8_t v___x_858_; 
v___x_857_ = l_SquarePatch_agree(v_b_849_, v_d_851_);
v___x_858_ = l_SquarePatch_agree(v_e_852_, v___x_857_);
return v___x_858_;
}
else
{
uint8_t v___x_859_; 
v___x_859_ = l_SquarePatch_agree(v_e_852_, v_t0_856_);
return v___x_859_;
}
}
}
}
static inline uint8_t l_SquarePatch_new6(uint8_t v_a_873_, uint8_t v_b_874_, uint8_t v_c_875_, uint8_t v_d_876_, uint8_t v_e_877_, uint8_t v_h_878_, uint8_t v_k_879_){
_start:
{
uint8_t v___y_881_; 
if (v_a_873_ == 0)
{
v___y_881_ = v_c_875_;
goto v___jp_880_;
}
else
{
uint8_t v___x_890_; 
v___x_890_ = 0;
v___y_881_ = v___x_890_;
goto v___jp_880_;
}
v___jp_880_:
{
if (v_c_875_ == 0)
{
uint8_t v___x_882_; uint8_t v___x_883_; 
v___x_882_ = 1;
v___x_883_ = l_SquarePatch_agree(v_k_879_, v___x_882_);
return v___x_883_;
}
else
{
if (v_e_877_ == 0)
{
uint8_t v___x_884_; 
v___x_884_ = l_SquarePatch_agree(v_k_879_, v_c_875_);
return v___x_884_;
}
else
{
if (v_h_878_ == 0)
{
uint8_t v___x_885_; 
v___x_885_ = l_SquarePatch_agree(v_k_879_, v_e_877_);
return v___x_885_;
}
else
{
if (v_a_873_ == 0)
{
uint8_t v___x_886_; uint8_t v_t0_887_; uint8_t v___x_888_; 
v___x_886_ = l_SquarePatch_agree(v_d_876_, v___y_881_);
v_t0_887_ = l_SquarePatch_agree(v_b_874_, v___x_886_);
v___x_888_ = l_SquarePatch_agree(v_k_879_, v_t0_887_);
return v___x_888_;
}
else
{
uint8_t v___x_889_; 
v___x_889_ = l_SquarePatch_agree(v_k_879_, v_a_873_);
return v___x_889_;
}
}
}
}
}
}
}
static inline uint8_t l_SquarePatch_new(uint8_t v_u_907_, uint8_t v_v_908_, uint8_t v_w_909_, uint8_t v_a_910_, uint8_t v_b_911_, uint8_t v_c_912_, uint8_t v_d_913_, uint8_t v_e_914_, uint8_t v_h_915_, uint8_t v_k_916_){
_start:
{
if (v_w_909_ == 0)
{
if (v_v_908_ == 0)
{
if (v_u_907_ == 0)
{
uint8_t v___x_917_; 
v___x_917_ = l_SquarePatch_new0(v_a_910_, v_b_911_, v_c_912_, v_d_913_, v_e_914_, v_h_915_, v_k_916_);
return v___x_917_;
}
else
{
uint8_t v___x_918_; 
v___x_918_ = l_SquarePatch_new1(v_a_910_, v_b_911_, v_c_912_, v_d_913_, v_e_914_, v_h_915_, v_k_916_);
return v___x_918_;
}
}
else
{
if (v_u_907_ == 0)
{
uint8_t v___x_919_; 
v___x_919_ = l_SquarePatch_new2(v_a_910_, v_b_911_, v_c_912_, v_d_913_, v_e_914_, v_h_915_);
return v___x_919_;
}
else
{
uint8_t v___x_920_; 
v___x_920_ = l_SquarePatch_new3(v_a_910_, v_b_911_, v_c_912_, v_d_913_, v_e_914_, v_h_915_, v_k_916_);
return v___x_920_;
}
}
}
else
{
if (v_v_908_ == 0)
{
if (v_u_907_ == 0)
{
uint8_t v___x_921_; 
v___x_921_ = l_SquarePatch_new4(v_a_910_, v_b_911_, v_c_912_, v_d_913_);
return v___x_921_;
}
else
{
uint8_t v___x_922_; 
v___x_922_ = l_SquarePatch_new5(v_a_910_, v_b_911_, v_c_912_, v_d_913_, v_e_914_);
return v___x_922_;
}
}
else
{
if (v_u_907_ == 0)
{
uint8_t v___x_923_; 
v___x_923_ = l_SquarePatch_new6(v_a_910_, v_b_911_, v_c_912_, v_d_913_, v_e_914_, v_h_915_, v_k_916_);
return v___x_923_;
}
else
{
uint8_t v___x_924_; 
v___x_924_ = 0;
return v___x_924_;
}
}
}
}
}
static inline uint64_t l_SquarePatch_drive(uint8_t v_b_316_){
_start:
{
if (v_b_316_ == 0)
{
uint64_t v___x_317_; 
v___x_317_ = 0ULL;
return v___x_317_;
}
else
{
uint64_t v___x_318_; 
v___x_318_ = 1ULL;
return v___x_318_;
}
}
}
static inline uint64_t l_SquarePatch_query(uint64_t v_u_947_, uint64_t v_v_948_, uint64_t v_w_949_, uint64_t v_a_950_, uint64_t v_b_951_, uint64_t v_c_952_, uint64_t v_d_953_, uint64_t v_e_954_, uint64_t v_h_955_, uint64_t v_k_956_){
_start:
{
uint8_t v___x_957_; uint8_t v___x_958_; uint8_t v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; uint8_t v___x_962_; uint8_t v___x_963_; uint8_t v___x_964_; uint8_t v___x_965_; uint8_t v___x_966_; uint8_t v___x_967_; uint64_t v___x_968_; 
v___x_957_ = l_SquarePatch_sense(v_u_947_);
v___x_958_ = l_SquarePatch_sense(v_v_948_);
v___x_959_ = l_SquarePatch_sense(v_w_949_);
v___x_960_ = l_SquarePatch_sense(v_a_950_);
v___x_961_ = l_SquarePatch_sense(v_b_951_);
v___x_962_ = l_SquarePatch_sense(v_c_952_);
v___x_963_ = l_SquarePatch_sense(v_d_953_);
v___x_964_ = l_SquarePatch_sense(v_e_954_);
v___x_965_ = l_SquarePatch_sense(v_h_955_);
v___x_966_ = l_SquarePatch_sense(v_k_956_);
v___x_967_ = l_SquarePatch_new(v___x_957_, v___x_958_, v___x_959_, v___x_960_, v___x_961_, v___x_962_, v___x_963_, v___x_964_, v___x_965_, v___x_966_);
v___x_968_ = l_SquarePatch_drive(v___x_967_);
return v___x_968_;
}
}
static inline uint8_t l_SquarePatch_old0(uint8_t v_a_450_, uint8_t v_b_451_, uint8_t v_c_452_, uint8_t v_d_453_, uint8_t v_e_454_, uint8_t v_h_455_, uint8_t v_k_456_){
_start:
{
uint8_t v___y_458_; uint8_t v___y_464_; uint8_t v___y_467_; 
if (v_d_453_ == 0)
{
if (v_e_454_ == 0)
{
if (v_b_451_ == 0)
{
v___y_464_ = v_k_456_;
goto v___jp_463_;
}
else
{
v___y_464_ = v_b_451_;
goto v___jp_463_;
}
}
else
{
if (v_b_451_ == 0)
{
v___y_467_ = v_b_451_;
goto v___jp_466_;
}
else
{
v___y_467_ = v_k_456_;
goto v___jp_466_;
}
}
}
else
{
if (v_b_451_ == 0)
{
if (v_k_456_ == 0)
{
v___y_458_ = v_e_454_;
goto v___jp_457_;
}
else
{
v___y_458_ = v_b_451_;
goto v___jp_457_;
}
}
else
{
if (v_e_454_ == 0)
{
v___y_458_ = v_k_456_;
goto v___jp_457_;
}
else
{
uint8_t v___x_469_; 
v___x_469_ = 0;
v___y_458_ = v___x_469_;
goto v___jp_457_;
}
}
}
v___jp_457_:
{
uint8_t v_t0_459_; uint8_t v___x_460_; 
v_t0_459_ = l_SquarePatch_agree(v_h_455_, v___y_458_);
v___x_460_ = l_SquarePatch_agree(v_c_452_, v_t0_459_);
if (v___x_460_ == 0)
{
if (v_e_454_ == 0)
{
if (v_c_452_ == 0)
{
if (v_h_455_ == 0)
{
return v_h_455_;
}
else
{
if (v_b_451_ == 0)
{
return v_k_456_;
}
else
{
return v_b_451_;
}
}
}
else
{
if (v_h_455_ == 0)
{
if (v_b_451_ == 0)
{
return v_k_456_;
}
else
{
return v_b_451_;
}
}
else
{
return v_e_454_;
}
}
}
else
{
if (v_b_451_ == 0)
{
return v_b_451_;
}
else
{
if (v_k_456_ == 0)
{
return v_k_456_;
}
else
{
uint8_t v___x_461_; 
v___x_461_ = l_SquarePatch_agree(v_c_452_, v_h_455_);
if (v___x_461_ == 0)
{
return v_k_456_;
}
else
{
return v___x_460_;
}
}
}
}
}
else
{
if (v_e_454_ == 0)
{
if (v_b_451_ == 0)
{
if (v_k_456_ == 0)
{
uint8_t v___x_462_; 
v___x_462_ = l_SquarePatch_agree(v_c_452_, v_h_455_);
if (v___x_462_ == 0)
{
return v___x_460_;
}
else
{
return v_k_456_;
}
}
else
{
return v_k_456_;
}
}
else
{
return v_b_451_;
}
}
else
{
if (v_c_452_ == 0)
{
if (v_h_455_ == 0)
{
if (v_b_451_ == 0)
{
return v_b_451_;
}
else
{
return v_k_456_;
}
}
else
{
return v_h_455_;
}
}
else
{
if (v_h_455_ == 0)
{
return v_c_452_;
}
else
{
if (v_b_451_ == 0)
{
return v_b_451_;
}
else
{
return v_k_456_;
}
}
}
}
}
}
v___jp_463_:
{
uint8_t v___x_465_; 
v___x_465_ = l_SquarePatch_agree(v_a_450_, v___y_464_);
v___y_458_ = v___x_465_;
goto v___jp_457_;
}
v___jp_466_:
{
uint8_t v___x_468_; 
v___x_468_ = l_SquarePatch_agree(v_a_450_, v___y_467_);
v___y_458_ = v___x_468_;
goto v___jp_457_;
}
}
}
static inline uint8_t l_SquarePatch_old1(uint8_t v_a_486_, uint8_t v_b_487_, uint8_t v_c_488_, uint8_t v_d_489_, uint8_t v_e_490_, uint8_t v_h_491_, uint8_t v_k_492_){
_start:
{
uint8_t v___y_494_; uint8_t v___y_495_; uint8_t v___y_500_; uint8_t v___x_501_; 
v___x_501_ = l_SquarePatch_agree(v_a_486_, v_k_492_);
if (v___x_501_ == 0)
{
uint8_t v___x_502_; 
v___x_502_ = 1;
v___y_500_ = v___x_502_;
goto v___jp_499_;
}
else
{
uint8_t v___x_503_; 
v___x_503_ = 0;
v___y_500_ = v___x_503_;
goto v___jp_499_;
}
v___jp_493_:
{
uint8_t v___x_496_; 
v___x_496_ = l_SquarePatch_agree(v___y_494_, v___y_495_);
if (v___x_496_ == 0)
{
uint8_t v___x_497_; 
v___x_497_ = 1;
return v___x_497_;
}
else
{
uint8_t v___x_498_; 
v___x_498_ = 0;
return v___x_498_;
}
}
v___jp_499_:
{
if (v_d_489_ == 0)
{
if (v_e_490_ == 0)
{
v___y_494_ = v___y_500_;
v___y_495_ = v_e_490_;
goto v___jp_493_;
}
else
{
if (v_h_491_ == 0)
{
if (v_b_487_ == 0)
{
v___y_494_ = v___y_500_;
v___y_495_ = v_c_488_;
goto v___jp_493_;
}
else
{
v___y_494_ = v___y_500_;
v___y_495_ = v_b_487_;
goto v___jp_493_;
}
}
else
{
if (v_b_487_ == 0)
{
v___y_494_ = v___y_500_;
v___y_495_ = v_b_487_;
goto v___jp_493_;
}
else
{
v___y_494_ = v___y_500_;
v___y_495_ = v_c_488_;
goto v___jp_493_;
}
}
}
}
else
{
if (v_e_490_ == 0)
{
if (v_h_491_ == 0)
{
if (v_b_487_ == 0)
{
v___y_494_ = v___y_500_;
v___y_495_ = v_c_488_;
goto v___jp_493_;
}
else
{
v___y_494_ = v___y_500_;
v___y_495_ = v_b_487_;
goto v___jp_493_;
}
}
else
{
if (v_b_487_ == 0)
{
v___y_494_ = v___y_500_;
v___y_495_ = v_b_487_;
goto v___jp_493_;
}
else
{
v___y_494_ = v___y_500_;
v___y_495_ = v_c_488_;
goto v___jp_493_;
}
}
}
else
{
v___y_494_ = v___y_500_;
v___y_495_ = v_e_490_;
goto v___jp_493_;
}
}
}
}
}
static inline uint8_t l_SquarePatch_old2(uint8_t v_a_520_, uint8_t v_b_521_, uint8_t v_c_522_, uint8_t v_d_523_, uint8_t v_e_524_, uint8_t v_h_525_){
_start:
{
uint8_t v___y_527_; uint8_t v___y_531_; uint8_t v___x_532_; 
v___x_532_ = l_SquarePatch_agree(v_a_520_, v_b_521_);
if (v___x_532_ == 0)
{
uint8_t v___x_533_; 
v___x_533_ = 1;
v___y_531_ = v___x_533_;
goto v___jp_530_;
}
else
{
uint8_t v___x_534_; 
v___x_534_ = 0;
v___y_531_ = v___x_534_;
goto v___jp_530_;
}
v___jp_526_:
{
uint8_t v___x_528_; uint8_t v___x_529_; 
v___x_528_ = l_SquarePatch_agree(v_h_525_, v___y_527_);
v___x_529_ = l_SquarePatch_agree(v_e_524_, v___x_528_);
return v___x_529_;
}
v___jp_530_:
{
if (v_d_523_ == 0)
{
v___y_527_ = v___y_531_;
goto v___jp_526_;
}
else
{
v___y_527_ = v_c_522_;
goto v___jp_526_;
}
}
}
}
static inline uint8_t l_SquarePatch_old3(uint8_t v_a_549_, uint8_t v_b_550_, uint8_t v_c_551_, uint8_t v_d_552_, uint8_t v_e_553_, uint8_t v_h_554_, uint8_t v_k_555_){
_start:
{
uint8_t v___y_557_; uint8_t v___y_558_; uint8_t v___y_563_; uint8_t v___x_564_; 
v___x_564_ = l_SquarePatch_agree(v_a_549_, v_b_550_);
if (v___x_564_ == 0)
{
uint8_t v___x_565_; 
v___x_565_ = 1;
v___y_563_ = v___x_565_;
goto v___jp_562_;
}
else
{
uint8_t v___x_566_; 
v___x_566_ = 0;
v___y_563_ = v___x_566_;
goto v___jp_562_;
}
v___jp_556_:
{
uint8_t v___x_559_; uint8_t v_t1_560_; 
v___x_559_ = l_SquarePatch_agree(v_h_554_, v___y_558_);
v_t1_560_ = l_SquarePatch_agree(v_e_553_, v___x_559_);
if (v_k_555_ == 0)
{
if (v_t1_560_ == 0)
{
if (v_e_553_ == 0)
{
if (v_h_554_ == 0)
{
return v_h_554_;
}
else
{
if (v_c_551_ == 0)
{
return v___y_557_;
}
else
{
return v_c_551_;
}
}
}
else
{
if (v___y_557_ == 0)
{
if (v_c_551_ == 0)
{
return v_h_554_;
}
else
{
return v_c_551_;
}
}
else
{
if (v_c_551_ == 0)
{
return v___y_557_;
}
else
{
if (v_h_554_ == 0)
{
return v___y_557_;
}
else
{
return v_t1_560_;
}
}
}
}
}
else
{
if (v_e_553_ == 0)
{
return v_e_553_;
}
else
{
if (v_h_554_ == 0)
{
return v_h_554_;
}
else
{
if (v_c_551_ == 0)
{
return v___y_557_;
}
else
{
return v_c_551_;
}
}
}
}
}
else
{
if (v_e_553_ == 0)
{
if (v_h_554_ == 0)
{
if (v___y_557_ == 0)
{
if (v_t1_560_ == 0)
{
return v_k_555_;
}
else
{
return v_c_551_;
}
}
else
{
if (v_c_551_ == 0)
{
return v___y_557_;
}
else
{
return v_t1_560_;
}
}
}
else
{
if (v_t1_560_ == 0)
{
return v_t1_560_;
}
else
{
if (v_c_551_ == 0)
{
return v_t1_560_;
}
else
{
if (v___y_557_ == 0)
{
return v_t1_560_;
}
else
{
return v_e_553_;
}
}
}
}
}
else
{
if (v_h_554_ == 0)
{
if (v_t1_560_ == 0)
{
return v_t1_560_;
}
else
{
if (v_c_551_ == 0)
{
return v_t1_560_;
}
else
{
if (v___y_557_ == 0)
{
return v_t1_560_;
}
else
{
return v_h_554_;
}
}
}
}
else
{
uint8_t v___x_561_; 
v___x_561_ = 0;
return v___x_561_;
}
}
}
}
v___jp_562_:
{
if (v_d_552_ == 0)
{
v___y_557_ = v___y_563_;
v___y_558_ = v___y_563_;
goto v___jp_556_;
}
else
{
v___y_557_ = v___y_563_;
v___y_558_ = v_c_551_;
goto v___jp_556_;
}
}
}
}
static inline uint8_t l_SquarePatch_old4(uint8_t v_a_583_, uint8_t v_b_584_, uint8_t v_c_585_, uint8_t v_d_586_){
_start:
{
uint8_t v___y_588_; uint8_t v___x_592_; 
v___x_592_ = l_SquarePatch_agree(v_b_584_, v_d_586_);
if (v___x_592_ == 0)
{
uint8_t v___x_593_; 
v___x_593_ = 1;
v___y_588_ = v___x_593_;
goto v___jp_587_;
}
else
{
uint8_t v___x_594_; 
v___x_594_ = 0;
v___y_588_ = v___x_594_;
goto v___jp_587_;
}
v___jp_587_:
{
if (v_c_585_ == 0)
{
uint8_t v___x_589_; uint8_t v___x_590_; 
v___x_589_ = 1;
v___x_590_ = l_SquarePatch_agree(v___y_588_, v___x_589_);
return v___x_590_;
}
else
{
uint8_t v___x_591_; 
v___x_591_ = l_SquarePatch_agree(v___y_588_, v_a_583_);
return v___x_591_;
}
}
}
}
static inline uint8_t l_SquarePatch_old5(uint8_t v_a_605_, uint8_t v_b_606_, uint8_t v_c_607_, uint8_t v_d_608_, uint8_t v_e_609_){
_start:
{
uint8_t v___y_611_; uint8_t v___x_616_; 
v___x_616_ = l_SquarePatch_agree(v_b_606_, v_d_608_);
if (v___x_616_ == 0)
{
uint8_t v___x_617_; 
v___x_617_ = 1;
v___y_611_ = v___x_617_;
goto v___jp_610_;
}
else
{
uint8_t v___x_618_; 
v___x_618_ = 0;
v___y_611_ = v___x_618_;
goto v___jp_610_;
}
v___jp_610_:
{
if (v_c_607_ == 0)
{
uint8_t v___x_612_; uint8_t v___x_613_; 
v___x_612_ = 1;
v___x_613_ = l_SquarePatch_agree(v_e_609_, v___x_612_);
return v___x_613_;
}
else
{
if (v___y_611_ == 0)
{
uint8_t v___x_614_; 
v___x_614_ = l_SquarePatch_agree(v_e_609_, v_c_607_);
return v___x_614_;
}
else
{
uint8_t v___x_615_; 
v___x_615_ = l_SquarePatch_agree(v_e_609_, v_a_605_);
return v___x_615_;
}
}
}
}
}
static inline uint8_t l_SquarePatch_old6(uint8_t v_a_631_, uint8_t v_b_632_, uint8_t v_c_633_, uint8_t v_d_634_, uint8_t v_e_635_, uint8_t v_h_636_, uint8_t v_k_637_){
_start:
{
uint8_t v___y_639_; uint8_t v___y_644_; uint8_t v___x_646_; 
v___x_646_ = l_SquarePatch_agree(v_b_632_, v_d_634_);
if (v___x_646_ == 0)
{
uint8_t v___x_647_; 
v___x_647_ = 1;
v___y_644_ = v___x_647_;
goto v___jp_643_;
}
else
{
uint8_t v___x_648_; 
v___x_648_ = 0;
v___y_644_ = v___x_648_;
goto v___jp_643_;
}
v___jp_638_:
{
uint8_t v___x_640_; 
v___x_640_ = l_SquarePatch_agree(v_k_637_, v___y_639_);
if (v___x_640_ == 0)
{
uint8_t v___x_641_; 
v___x_641_ = 1;
return v___x_641_;
}
else
{
uint8_t v___x_642_; 
v___x_642_ = 0;
return v___x_642_;
}
}
v___jp_643_:
{
if (v_a_631_ == 0)
{
if (v_c_633_ == 0)
{
v___y_639_ = v_c_633_;
goto v___jp_638_;
}
else
{
if (v_e_635_ == 0)
{
v___y_639_ = v_e_635_;
goto v___jp_638_;
}
else
{
if (v_h_636_ == 0)
{
v___y_639_ = v_h_636_;
goto v___jp_638_;
}
else
{
v___y_639_ = v___y_644_;
goto v___jp_638_;
}
}
}
}
else
{
uint8_t v___x_645_; 
v___x_645_ = 0;
v___y_639_ = v___x_645_;
goto v___jp_638_;
}
}
}
}
static inline uint8_t l_SquarePatch_old(uint8_t v_u_665_, uint8_t v_v_666_, uint8_t v_w_667_, uint8_t v_a_668_, uint8_t v_b_669_, uint8_t v_c_670_, uint8_t v_d_671_, uint8_t v_e_672_, uint8_t v_h_673_, uint8_t v_k_674_){
_start:
{
if (v_w_667_ == 0)
{
if (v_v_666_ == 0)
{
if (v_u_665_ == 0)
{
uint8_t v___x_675_; 
v___x_675_ = l_SquarePatch_old0(v_a_668_, v_b_669_, v_c_670_, v_d_671_, v_e_672_, v_h_673_, v_k_674_);
return v___x_675_;
}
else
{
uint8_t v___x_676_; 
v___x_676_ = l_SquarePatch_old1(v_a_668_, v_b_669_, v_c_670_, v_d_671_, v_e_672_, v_h_673_, v_k_674_);
return v___x_676_;
}
}
else
{
if (v_u_665_ == 0)
{
uint8_t v___x_677_; 
v___x_677_ = l_SquarePatch_old2(v_a_668_, v_b_669_, v_c_670_, v_d_671_, v_e_672_, v_h_673_);
return v___x_677_;
}
else
{
uint8_t v___x_678_; 
v___x_678_ = l_SquarePatch_old3(v_a_668_, v_b_669_, v_c_670_, v_d_671_, v_e_672_, v_h_673_, v_k_674_);
return v___x_678_;
}
}
}
else
{
if (v_v_666_ == 0)
{
if (v_u_665_ == 0)
{
uint8_t v___x_679_; 
v___x_679_ = l_SquarePatch_old4(v_a_668_, v_b_669_, v_c_670_, v_d_671_);
return v___x_679_;
}
else
{
uint8_t v___x_680_; 
v___x_680_ = l_SquarePatch_old5(v_a_668_, v_b_669_, v_c_670_, v_d_671_, v_e_672_);
return v___x_680_;
}
}
else
{
if (v_u_665_ == 0)
{
uint8_t v___x_681_; 
v___x_681_ = l_SquarePatch_old6(v_a_668_, v_b_669_, v_c_670_, v_d_671_, v_e_672_, v_h_673_, v_k_674_);
return v___x_681_;
}
else
{
uint8_t v___x_682_; 
v___x_682_ = 0;
return v___x_682_;
}
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
