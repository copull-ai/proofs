/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Lean 4.36.0 proofs at https://github.com/copull-ai/proofs */
/* Fixed scalar checks with the required integer operations. */
#include <stdint.h>
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return (uint64_t)(1U*a + b); }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
static inline uint8_t l_Cavlc_sense(uint64_t v_x_3110_);
static inline uint8_t l_Cavlc_mux(uint8_t v_s_829_, uint8_t v_x_830_, uint8_t v_y_831_);
static inline uint8_t l_Cavlc_tile10(uint8_t v_a_840_, uint8_t v_b_841_, uint8_t v_c_842_, uint8_t v_d_843_, uint8_t v_e_844_, uint8_t v_f_845_);
static uint8_t l_Cavlc_tile11(uint8_t v_a_888_, uint8_t v_b_889_, uint8_t v_c_890_, uint8_t v_d_891_, uint8_t v_e_892_, uint8_t v_f_893_);
static uint8_t l_Cavlc_tile12(uint8_t v_a_941_, uint8_t v_b_942_, uint8_t v_c_943_, uint8_t v_d_944_, uint8_t v_e_945_, uint8_t v_f_946_);
static inline uint8_t l_Cavlc_tile13(uint8_t v_a_994_, uint8_t v_b_995_, uint8_t v_c_996_, uint8_t v_d_997_, uint8_t v_e_998_, uint8_t v_f_999_);
static uint8_t l_Cavlc_tile14(uint8_t v_a_1038_, uint8_t v_b_1039_, uint8_t v_c_1040_, uint8_t v_d_1041_, uint8_t v_e_1042_, uint8_t v_f_1043_);
static inline uint8_t l_Cavlc_tile15(uint8_t v_a_1091_, uint8_t v_b_1092_, uint8_t v_c_1093_, uint8_t v_d_1094_, uint8_t v_e_1095_, uint8_t v_f_1096_);
static inline uint8_t l_Cavlc_tile16(uint8_t v_a_1120_, uint8_t v_b_1121_, uint8_t v_c_1122_, uint8_t v_d_1123_, uint8_t v_e_1124_, uint8_t v_f_1125_);
static inline uint8_t l_Cavlc_tile17(uint8_t v_a_1159_, uint8_t v_b_1160_, uint8_t v_c_1161_, uint8_t v_d_1162_, uint8_t v_e_1163_, uint8_t v_f_1164_);
static inline uint8_t l_Cavlc_tile18(uint8_t v_a_1201_, uint8_t v_b_1202_, uint8_t v_c_1203_, uint8_t v_d_1204_, uint8_t v_e_1205_, uint8_t v_f_1206_);
static uint8_t l_Cavlc_tile19(uint8_t v_a_1246_, uint8_t v_b_1247_, uint8_t v_c_1248_, uint8_t v_d_1249_, uint8_t v_e_1250_, uint8_t v_f_1251_);
static uint8_t l_Cavlc_tile20(uint8_t v_a_1296_, uint8_t v_b_1297_, uint8_t v_c_1298_, uint8_t v_d_1299_, uint8_t v_e_1300_, uint8_t v_f_1301_);
static uint8_t l_Cavlc_tile21(uint8_t v_a_1347_, uint8_t v_b_1348_, uint8_t v_c_1349_, uint8_t v_d_1350_, uint8_t v_e_1351_, uint8_t v_f_1352_);
static uint8_t l_Cavlc_tile22(uint8_t v_a_1399_, uint8_t v_b_1400_, uint8_t v_c_1401_, uint8_t v_d_1402_, uint8_t v_e_1403_, uint8_t v_f_1404_);
static uint8_t l_Cavlc_tile23(uint8_t v_a_1451_, uint8_t v_b_1452_, uint8_t v_c_1453_, uint8_t v_d_1454_, uint8_t v_e_1455_, uint8_t v_f_1456_);
static inline uint8_t l_Cavlc_tile24(uint8_t v_a_1502_, uint8_t v_b_1503_, uint8_t v_c_1504_, uint8_t v_d_1505_, uint8_t v_e_1506_, uint8_t v_f_1507_);
static uint8_t l_Cavlc_tile25(uint8_t v_a_1540_, uint8_t v_b_1541_, uint8_t v_c_1542_, uint8_t v_d_1543_, uint8_t v_e_1544_, uint8_t v_f_1545_);
static inline uint8_t l_Cavlc_tile26(uint8_t v_a_1592_, uint8_t v_b_1593_, uint8_t v_c_1594_, uint8_t v_d_1595_, uint8_t v_e_1596_, uint8_t v_f_1597_);
static inline uint8_t l_Cavlc_tile27(uint8_t v_a_1636_, uint8_t v_b_1637_, uint8_t v_c_1638_, uint8_t v_d_1639_, uint8_t v_e_1640_, uint8_t v_f_1641_);
static uint8_t l_Cavlc_tile28(uint8_t v_a_1681_, uint8_t v_b_1682_, uint8_t v_c_1683_, uint8_t v_d_1684_, uint8_t v_e_1685_, uint8_t v_f_1686_);
static inline uint8_t l_Cavlc_tile29(uint8_t v_a_1742_, uint8_t v_b_1743_, uint8_t v_c_1744_, uint8_t v_d_1745_, uint8_t v_e_1746_, uint8_t v_f_1747_);
static inline uint8_t l_Cavlc_tile30(uint8_t v_a_1790_, uint8_t v_b_1791_, uint8_t v_c_1792_, uint8_t v_d_1793_, uint8_t v_e_1794_, uint8_t v_f_1795_);
static uint8_t l_Cavlc_tile31(uint8_t v_a_1837_, uint8_t v_b_1838_, uint8_t v_c_1839_, uint8_t v_d_1840_, uint8_t v_e_1841_, uint8_t v_f_1842_);
static inline uint8_t l_Cavlc_tile32(uint8_t v_a_1887_, uint8_t v_b_1888_, uint8_t v_c_1889_, uint8_t v_d_1890_, uint8_t v_e_1891_, uint8_t v_f_1892_);
static inline uint8_t l_Cavlc_tile33(uint8_t v_a_1931_, uint8_t v_b_1932_, uint8_t v_c_1933_, uint8_t v_d_1934_, uint8_t v_e_1935_, uint8_t v_f_1936_);
static inline uint8_t l_Cavlc_tile34(uint8_t v_a_1978_, uint8_t v_b_1979_, uint8_t v_c_1980_, uint8_t v_d_1981_, uint8_t v_e_1982_, uint8_t v_f_1983_);
static uint8_t l_Cavlc_tile35(uint8_t v_a_2024_, uint8_t v_b_2025_, uint8_t v_c_2026_, uint8_t v_d_2027_, uint8_t v_e_2028_, uint8_t v_f_2029_);
static inline uint8_t l_Cavlc_tile36(uint8_t v_a_2077_, uint8_t v_b_2078_, uint8_t v_c_2079_, uint8_t v_d_2080_, uint8_t v_e_2081_, uint8_t v_f_2082_);
static inline uint8_t l_Cavlc_tile37(uint8_t v_a_2121_, uint8_t v_b_2122_, uint8_t v_c_2123_, uint8_t v_d_2124_, uint8_t v_e_2125_, uint8_t v_f_2126_);
static uint8_t l_Cavlc_tile38(uint8_t v_a_2152_, uint8_t v_b_2153_, uint8_t v_c_2154_, uint8_t v_d_2155_, uint8_t v_e_2156_, uint8_t v_f_2157_);
static uint8_t l_Cavlc_tile39(uint8_t v_a_2202_, uint8_t v_b_2203_, uint8_t v_c_2204_, uint8_t v_d_2205_, uint8_t v_e_2206_, uint8_t v_f_2207_);
static inline uint8_t l_Cavlc_tile40(uint8_t v_a_2253_, uint8_t v_b_2254_, uint8_t v_c_2255_, uint8_t v_d_2256_, uint8_t v_e_2257_, uint8_t v_f_2258_);
static inline uint8_t l_Cavlc_tile41(uint8_t v_a_2289_, uint8_t v_b_2290_, uint8_t v_c_2291_, uint8_t v_d_2292_, uint8_t v_e_2293_, uint8_t v_f_2294_);
static uint8_t l_Cavlc_tile42(uint8_t v_a_2336_, uint8_t v_b_2337_, uint8_t v_c_2338_, uint8_t v_d_2339_, uint8_t v_e_2340_, uint8_t v_f_2341_);
static uint8_t l_Cavlc_tile43(uint8_t v_a_2392_, uint8_t v_b_2393_, uint8_t v_c_2394_, uint8_t v_d_2395_, uint8_t v_e_2396_, uint8_t v_f_2397_);
static inline uint8_t l_Cavlc_tile44(uint8_t v_a_2448_, uint8_t v_b_2449_, uint8_t v_c_2450_, uint8_t v_d_2451_, uint8_t v_e_2452_, uint8_t v_f_2453_);
static inline uint8_t l_Cavlc_tile45(uint8_t v_a_2490_, uint8_t v_b_2491_, uint8_t v_c_2492_, uint8_t v_d_2493_, uint8_t v_e_2494_, uint8_t v_f_2495_);
static inline uint8_t l_Cavlc_tile46(uint8_t v_a_2534_, uint8_t v_b_2535_, uint8_t v_c_2536_, uint8_t v_d_2537_, uint8_t v_e_2538_, uint8_t v_f_2539_);
static inline uint8_t l_Cavlc_tile47(uint8_t v_a_2562_, uint8_t v_b_2563_, uint8_t v_c_2564_, uint8_t v_d_2565_, uint8_t v_e_2566_, uint8_t v_f_2567_);
static inline uint8_t l_Cavlc_tile48(uint8_t v_a_2595_, uint8_t v_b_2596_, uint8_t v_c_2597_, uint8_t v_d_2598_, uint8_t v_e_2599_, uint8_t v_f_2600_);
static uint8_t l_Cavlc_tile49(uint8_t v_a_2637_, uint8_t v_b_2638_, uint8_t v_c_2639_, uint8_t v_d_2640_, uint8_t v_e_2641_, uint8_t v_f_2642_);
static inline uint8_t l_Cavlc_tile50(uint8_t v_a_2688_, uint8_t v_b_2689_, uint8_t v_c_2690_, uint8_t v_d_2691_, uint8_t v_e_2692_, uint8_t v_f_2693_);
static inline uint8_t l_Cavlc_tile51(uint8_t v_a_2731_, uint8_t v_b_2732_, uint8_t v_c_2733_, uint8_t v_d_2734_, uint8_t v_e_2735_, uint8_t v_f_2736_);
static inline uint64_t l_Cavlc_emit(uint8_t v_x_3119_, uint64_t v_w_3120_);
static uint64_t l_Cavlc_encode(uint64_t v_a_3175_, uint64_t v_b_3176_, uint64_t v_c_3177_, uint64_t v_d_3178_, uint64_t v_e_3179_, uint64_t v_f_3180_, uint64_t v_g_3181_, uint64_t v_h_3182_, uint64_t v_i_3183_, uint64_t v_j_3184_);
static inline uint8_t l_Cavlc_sense(uint64_t v_x_3110_){
_start:
{
uint64_t v___x_3111_; uint8_t v___x_3112_; 
v___x_3111_ = 1ULL;
v___x_3112_ = lean_uint64_dec_lt(v_x_3110_, v___x_3111_);
if (v___x_3112_ == 0)
{
uint8_t v___x_3113_; 
v___x_3113_ = 1;
return v___x_3113_;
}
else
{
uint8_t v___x_3114_; 
v___x_3114_ = 0;
return v___x_3114_;
}
}
}
static inline uint8_t l_Cavlc_mux(uint8_t v_s_829_, uint8_t v_x_830_, uint8_t v_y_831_){
_start:
{
if (v_s_829_ == 0)
{
return v_x_830_;
}
else
{
return v_y_831_;
}
}
}
static inline uint8_t l_Cavlc_tile10(uint8_t v_a_840_, uint8_t v_b_841_, uint8_t v_c_842_, uint8_t v_d_843_, uint8_t v_e_844_, uint8_t v_f_845_){
_start:
{
uint8_t v___y_847_; uint8_t v___y_848_; uint8_t v___y_849_; uint8_t v___y_850_; uint8_t v___y_851_; uint8_t v___y_852_; uint8_t v___y_866_; 
if (v_a_840_ == 0)
{
uint8_t v___x_872_; 
v___x_872_ = 1;
v___y_866_ = v___x_872_;
goto v___jp_865_;
}
else
{
uint8_t v___x_873_; 
v___x_873_ = 0;
v___y_866_ = v___x_873_;
goto v___jp_865_;
}
v___jp_846_:
{
uint8_t v___x_853_; uint8_t v___x_854_; uint8_t v___x_855_; uint8_t v___x_856_; uint8_t v___x_857_; uint8_t v___x_858_; uint8_t v___x_859_; uint8_t v___x_860_; uint8_t v___x_861_; uint8_t v___x_862_; uint8_t v___x_863_; uint8_t v___x_864_; 
v___x_853_ = l_Cavlc_mux(v_c_842_, v___y_851_, v___y_852_);
v___x_854_ = l_Cavlc_mux(v_d_843_, v___x_853_, v___y_850_);
v___x_855_ = l_Cavlc_mux(v_e_844_, v___y_849_, v___x_854_);
v___x_856_ = l_Cavlc_mux(v_c_842_, v_b_841_, v___y_852_);
v___x_857_ = l_Cavlc_mux(v_d_843_, v___x_856_, v___y_850_);
v___x_858_ = l_Cavlc_mux(v_b_841_, v___y_850_, v_a_840_);
v___x_859_ = l_Cavlc_mux(v_c_842_, v___x_858_, v___y_848_);
v___x_860_ = l_Cavlc_mux(v_b_841_, v___y_847_, v_a_840_);
v___x_861_ = l_Cavlc_mux(v_c_842_, v___x_860_, v___y_850_);
v___x_862_ = l_Cavlc_mux(v_d_843_, v___x_859_, v___x_861_);
v___x_863_ = l_Cavlc_mux(v_e_844_, v___x_857_, v___x_862_);
v___x_864_ = l_Cavlc_mux(v_f_845_, v___x_855_, v___x_863_);
return v___x_864_;
}
v___jp_865_:
{
uint8_t v___x_867_; uint8_t v___x_868_; uint8_t v___x_869_; uint8_t v___x_870_; uint8_t v___x_871_; 
v___x_867_ = 0;
v___x_868_ = l_Cavlc_mux(v_b_841_, v___y_866_, v___x_867_);
v___x_869_ = l_Cavlc_mux(v_c_842_, v___x_868_, v___x_867_);
v___x_870_ = 1;
v___x_871_ = l_Cavlc_mux(v_b_841_, v_a_840_, v___x_870_);
if (v_b_841_ == 0)
{
v___y_847_ = v___y_866_;
v___y_848_ = v___x_870_;
v___y_849_ = v___x_869_;
v___y_850_ = v___x_867_;
v___y_851_ = v___x_871_;
v___y_852_ = v___x_870_;
goto v___jp_846_;
}
else
{
v___y_847_ = v___y_866_;
v___y_848_ = v___x_870_;
v___y_849_ = v___x_869_;
v___y_850_ = v___x_867_;
v___y_851_ = v___x_871_;
v___y_852_ = v___x_867_;
goto v___jp_846_;
}
}
}
}
static uint8_t l_Cavlc_tile11(uint8_t v_a_888_, uint8_t v_b_889_, uint8_t v_c_890_, uint8_t v_d_891_, uint8_t v_e_892_, uint8_t v_f_893_){
_start:
{
uint8_t v___y_895_; uint8_t v___y_896_; uint8_t v___y_897_; uint8_t v___y_898_; uint8_t v___y_899_; uint8_t v___y_918_; 
if (v_b_889_ == 0)
{
uint8_t v___x_925_; 
v___x_925_ = 1;
v___y_918_ = v___x_925_;
goto v___jp_917_;
}
else
{
uint8_t v___x_926_; 
v___x_926_ = 0;
v___y_918_ = v___x_926_;
goto v___jp_917_;
}
v___jp_894_:
{
uint8_t v___x_900_; uint8_t v___x_901_; uint8_t v___x_902_; uint8_t v___x_903_; uint8_t v___x_904_; uint8_t v___x_905_; uint8_t v___x_906_; uint8_t v___x_907_; uint8_t v___x_908_; uint8_t v___x_909_; uint8_t v___x_910_; uint8_t v___x_911_; uint8_t v___x_912_; uint8_t v___x_913_; uint8_t v___x_914_; uint8_t v___x_915_; uint8_t v___x_916_; 
v___x_900_ = l_Cavlc_mux(v_b_889_, v___y_897_, v___y_899_);
v___x_901_ = l_Cavlc_mux(v_c_890_, v___x_900_, v___y_897_);
v___x_902_ = 1;
v___x_903_ = l_Cavlc_mux(v_b_889_, v_a_888_, v___x_902_);
v___x_904_ = l_Cavlc_mux(v_c_890_, v___y_896_, v___x_903_);
v___x_905_ = l_Cavlc_mux(v_d_891_, v___x_901_, v___x_904_);
v___x_906_ = l_Cavlc_mux(v_e_892_, v___y_895_, v___x_905_);
v___x_907_ = l_Cavlc_mux(v_b_889_, v___x_902_, v_a_888_);
v___x_908_ = l_Cavlc_mux(v_c_890_, v___x_907_, v___y_897_);
v___x_909_ = l_Cavlc_mux(v_c_890_, v___y_897_, v___x_900_);
v___x_910_ = l_Cavlc_mux(v_d_891_, v___x_908_, v___x_909_);
v___x_911_ = l_Cavlc_mux(v_c_890_, v___y_898_, v___x_900_);
v___x_912_ = l_Cavlc_mux(v_b_889_, v___y_899_, v___y_897_);
v___x_913_ = l_Cavlc_mux(v_c_890_, v___x_912_, v___y_898_);
v___x_914_ = l_Cavlc_mux(v_d_891_, v___x_911_, v___x_913_);
v___x_915_ = l_Cavlc_mux(v_e_892_, v___x_910_, v___x_914_);
v___x_916_ = l_Cavlc_mux(v_f_893_, v___x_906_, v___x_915_);
return v___x_916_;
}
v___jp_917_:
{
uint8_t v___x_919_; uint8_t v___x_920_; uint8_t v___x_921_; uint8_t v___x_922_; uint8_t v___x_923_; 
v___x_919_ = 0;
v___x_920_ = l_Cavlc_mux(v_b_889_, v_a_888_, v___x_919_);
v___x_921_ = l_Cavlc_mux(v_c_890_, v___y_918_, v___x_920_);
v___x_922_ = l_Cavlc_mux(v_b_889_, v___x_919_, v_a_888_);
v___x_923_ = l_Cavlc_mux(v_d_891_, v___x_921_, v___x_922_);
if (v_a_888_ == 0)
{
uint8_t v___x_924_; 
v___x_924_ = 1;
v___y_895_ = v___x_923_;
v___y_896_ = v___x_920_;
v___y_897_ = v___x_919_;
v___y_898_ = v___x_922_;
v___y_899_ = v___x_924_;
goto v___jp_894_;
}
else
{
v___y_895_ = v___x_923_;
v___y_896_ = v___x_920_;
v___y_897_ = v___x_919_;
v___y_898_ = v___x_922_;
v___y_899_ = v___x_919_;
goto v___jp_894_;
}
}
}
}
static uint8_t l_Cavlc_tile12(uint8_t v_a_941_, uint8_t v_b_942_, uint8_t v_c_943_, uint8_t v_d_944_, uint8_t v_e_945_, uint8_t v_f_946_){
_start:
{
uint8_t v___x_947_; uint8_t v___x_948_; uint8_t v___y_950_; uint8_t v___y_951_; uint8_t v___y_952_; uint8_t v___y_953_; uint8_t v___y_954_; uint8_t v___x_971_; uint8_t v___y_973_; 
v___x_947_ = 0;
v___x_948_ = l_Cavlc_mux(v_b_942_, v___x_947_, v_a_941_);
v___x_971_ = l_Cavlc_mux(v_c_943_, v___x_948_, v_a_941_);
if (v_a_941_ == 0)
{
uint8_t v___x_979_; 
v___x_979_ = 1;
v___y_973_ = v___x_979_;
goto v___jp_972_;
}
else
{
v___y_973_ = v___x_947_;
goto v___jp_972_;
}
v___jp_949_:
{
uint8_t v___x_955_; uint8_t v___x_956_; uint8_t v___x_957_; uint8_t v___x_958_; uint8_t v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; uint8_t v___x_962_; uint8_t v___x_963_; uint8_t v___x_964_; uint8_t v___x_965_; uint8_t v___x_966_; uint8_t v___x_967_; uint8_t v___x_968_; uint8_t v___x_969_; uint8_t v___x_970_; 
v___x_955_ = l_Cavlc_mux(v_c_943_, v___y_951_, v___y_954_);
v___x_956_ = l_Cavlc_mux(v_b_942_, v___x_947_, v___y_950_);
v___x_957_ = l_Cavlc_mux(v_c_943_, v___x_947_, v___x_956_);
v___x_958_ = l_Cavlc_mux(v_d_944_, v___x_955_, v___x_957_);
v___x_959_ = l_Cavlc_mux(v_e_945_, v___y_952_, v___x_958_);
v___x_960_ = l_Cavlc_mux(v_c_943_, v___y_953_, v___y_954_);
v___x_961_ = l_Cavlc_mux(v_b_942_, v_a_941_, v___x_947_);
v___x_962_ = l_Cavlc_mux(v_c_943_, v___x_961_, v___x_956_);
v___x_963_ = l_Cavlc_mux(v_d_944_, v___x_960_, v___x_962_);
v___x_964_ = l_Cavlc_mux(v_b_942_, v___y_953_, v___y_950_);
v___x_965_ = l_Cavlc_mux(v_c_943_, v___x_964_, v___y_951_);
v___x_966_ = l_Cavlc_mux(v_b_942_, v___y_950_, v_a_941_);
v___x_967_ = l_Cavlc_mux(v_c_943_, v___x_966_, v___x_948_);
v___x_968_ = l_Cavlc_mux(v_d_944_, v___x_965_, v___x_967_);
v___x_969_ = l_Cavlc_mux(v_e_945_, v___x_963_, v___x_968_);
v___x_970_ = l_Cavlc_mux(v_f_946_, v___x_959_, v___x_969_);
return v___x_970_;
}
v___jp_972_:
{
uint8_t v___x_974_; uint8_t v___x_975_; uint8_t v___x_976_; uint8_t v___x_977_; uint8_t v___x_978_; 
v___x_974_ = l_Cavlc_mux(v_b_942_, v___y_973_, v___x_947_);
v___x_975_ = l_Cavlc_mux(v_c_943_, v___x_948_, v___x_974_);
v___x_976_ = l_Cavlc_mux(v_d_944_, v___x_971_, v___x_975_);
v___x_977_ = 1;
v___x_978_ = l_Cavlc_mux(v_b_942_, v___y_973_, v___x_977_);
if (v_b_942_ == 0)
{
v___y_950_ = v___y_973_;
v___y_951_ = v___x_978_;
v___y_952_ = v___x_976_;
v___y_953_ = v___x_977_;
v___y_954_ = v___x_977_;
goto v___jp_949_;
}
else
{
v___y_950_ = v___y_973_;
v___y_951_ = v___x_978_;
v___y_952_ = v___x_976_;
v___y_953_ = v___x_977_;
v___y_954_ = v___x_947_;
goto v___jp_949_;
}
}
}
}
static inline uint8_t l_Cavlc_tile13(uint8_t v_a_994_, uint8_t v_b_995_, uint8_t v_c_996_, uint8_t v_d_997_, uint8_t v_e_998_, uint8_t v_f_999_){
_start:
{
uint8_t v___x_1000_; uint8_t v___x_1001_; uint8_t v___x_1002_; uint8_t v___x_1003_; uint8_t v___x_1004_; uint8_t v___y_1006_; uint8_t v___y_1007_; uint8_t v___x_1015_; uint8_t v___y_1017_; 
v___x_1000_ = 0;
v___x_1001_ = l_Cavlc_mux(v_b_995_, v_a_994_, v___x_1000_);
v___x_1002_ = l_Cavlc_mux(v_c_996_, v___x_1001_, v___x_1000_);
v___x_1003_ = l_Cavlc_mux(v_b_995_, v___x_1000_, v_a_994_);
v___x_1004_ = l_Cavlc_mux(v_c_996_, v___x_1000_, v___x_1003_);
v___x_1015_ = l_Cavlc_mux(v_d_997_, v___x_1002_, v___x_1004_);
if (v_a_994_ == 0)
{
uint8_t v___x_1023_; 
v___x_1023_ = 1;
v___y_1017_ = v___x_1023_;
goto v___jp_1016_;
}
else
{
v___y_1017_ = v___x_1000_;
goto v___jp_1016_;
}
v___jp_1005_:
{
uint8_t v___x_1008_; uint8_t v___x_1009_; uint8_t v___x_1010_; uint8_t v___x_1011_; uint8_t v___x_1012_; uint8_t v___x_1013_; uint8_t v___x_1014_; 
v___x_1008_ = l_Cavlc_mux(v_c_996_, v___y_1007_, v___x_1000_);
v___x_1009_ = l_Cavlc_mux(v_d_997_, v___x_1008_, v___x_1004_);
v___x_1010_ = 1;
v___x_1011_ = l_Cavlc_mux(v_c_996_, v___x_1010_, v___y_1007_);
v___x_1012_ = l_Cavlc_mux(v_d_997_, v___x_1011_, v___x_1000_);
v___x_1013_ = l_Cavlc_mux(v_e_998_, v___x_1009_, v___x_1012_);
v___x_1014_ = l_Cavlc_mux(v_f_999_, v___y_1006_, v___x_1013_);
return v___x_1014_;
}
v___jp_1016_:
{
uint8_t v___x_1018_; uint8_t v___x_1019_; uint8_t v___x_1020_; uint8_t v___x_1021_; 
v___x_1018_ = l_Cavlc_mux(v_c_996_, v___y_1017_, v___x_1000_);
v___x_1019_ = l_Cavlc_mux(v_c_996_, v___x_1001_, v___x_1003_);
v___x_1020_ = l_Cavlc_mux(v_d_997_, v___x_1018_, v___x_1019_);
v___x_1021_ = l_Cavlc_mux(v_e_998_, v___x_1015_, v___x_1020_);
if (v_b_995_ == 0)
{
uint8_t v___x_1022_; 
v___x_1022_ = 1;
v___y_1006_ = v___x_1021_;
v___y_1007_ = v___x_1022_;
goto v___jp_1005_;
}
else
{
v___y_1006_ = v___x_1021_;
v___y_1007_ = v___x_1000_;
goto v___jp_1005_;
}
}
}
}
static uint8_t l_Cavlc_tile14(uint8_t v_a_1038_, uint8_t v_b_1039_, uint8_t v_c_1040_, uint8_t v_d_1041_, uint8_t v_e_1042_, uint8_t v_f_1043_){
_start:
{
uint8_t v___x_1044_; uint8_t v___y_1046_; uint8_t v___y_1047_; uint8_t v___y_1048_; uint8_t v___y_1049_; uint8_t v___y_1050_; uint8_t v___y_1051_; uint8_t v___y_1052_; uint8_t v___y_1067_; 
v___x_1044_ = 1;
if (v_a_1038_ == 0)
{
v___y_1067_ = v___x_1044_;
goto v___jp_1066_;
}
else
{
uint8_t v___x_1076_; 
v___x_1076_ = 0;
v___y_1067_ = v___x_1076_;
goto v___jp_1066_;
}
v___jp_1045_:
{
uint8_t v___x_1053_; uint8_t v___x_1054_; uint8_t v___x_1055_; uint8_t v___x_1056_; uint8_t v___x_1057_; uint8_t v___x_1058_; uint8_t v___x_1059_; uint8_t v___x_1060_; uint8_t v___x_1061_; uint8_t v___x_1062_; uint8_t v___x_1063_; uint8_t v___x_1064_; uint8_t v___x_1065_; 
v___x_1053_ = l_Cavlc_mux(v_c_1040_, v___y_1052_, v___y_1049_);
v___x_1054_ = l_Cavlc_mux(v_d_1041_, v___y_1048_, v___x_1053_);
v___x_1055_ = l_Cavlc_mux(v_e_1042_, v___y_1047_, v___x_1054_);
v___x_1056_ = l_Cavlc_mux(v_c_1040_, v___y_1052_, v___y_1046_);
v___x_1057_ = l_Cavlc_mux(v_b_1039_, v_a_1038_, v___y_1051_);
v___x_1058_ = l_Cavlc_mux(v_c_1040_, v___y_1046_, v___x_1057_);
v___x_1059_ = l_Cavlc_mux(v_d_1041_, v___x_1056_, v___x_1058_);
v___x_1060_ = l_Cavlc_mux(v_c_1040_, v___x_1044_, v___y_1050_);
v___x_1061_ = l_Cavlc_mux(v_b_1039_, v___y_1049_, v___y_1051_);
v___x_1062_ = l_Cavlc_mux(v_c_1040_, v___y_1051_, v___x_1061_);
v___x_1063_ = l_Cavlc_mux(v_d_1041_, v___x_1060_, v___x_1062_);
v___x_1064_ = l_Cavlc_mux(v_e_1042_, v___x_1059_, v___x_1063_);
v___x_1065_ = l_Cavlc_mux(v_f_1043_, v___x_1055_, v___x_1064_);
return v___x_1065_;
}
v___jp_1066_:
{
uint8_t v___x_1068_; uint8_t v___x_1069_; uint8_t v___x_1070_; uint8_t v___x_1071_; uint8_t v___x_1072_; uint8_t v___x_1073_; uint8_t v___x_1074_; uint8_t v___x_1075_; 
v___x_1068_ = l_Cavlc_mux(v_b_1039_, v___x_1044_, v___y_1067_);
v___x_1069_ = l_Cavlc_mux(v_b_1039_, v_a_1038_, v___y_1067_);
v___x_1070_ = l_Cavlc_mux(v_c_1040_, v___x_1068_, v___x_1069_);
v___x_1071_ = 0;
v___x_1072_ = l_Cavlc_mux(v_b_1039_, v___x_1071_, v___y_1067_);
v___x_1073_ = l_Cavlc_mux(v_c_1040_, v___x_1072_, v___x_1044_);
v___x_1074_ = l_Cavlc_mux(v_d_1041_, v___x_1070_, v___x_1073_);
v___x_1075_ = l_Cavlc_mux(v_c_1040_, v___y_1067_, v___x_1068_);
if (v_b_1039_ == 0)
{
v___y_1046_ = v___x_1068_;
v___y_1047_ = v___x_1074_;
v___y_1048_ = v___x_1075_;
v___y_1049_ = v___y_1067_;
v___y_1050_ = v___x_1072_;
v___y_1051_ = v___x_1071_;
v___y_1052_ = v___x_1044_;
goto v___jp_1045_;
}
else
{
v___y_1046_ = v___x_1068_;
v___y_1047_ = v___x_1074_;
v___y_1048_ = v___x_1075_;
v___y_1049_ = v___y_1067_;
v___y_1050_ = v___x_1072_;
v___y_1051_ = v___x_1071_;
v___y_1052_ = v___x_1071_;
goto v___jp_1045_;
}
}
}
}
static inline uint8_t l_Cavlc_tile15(uint8_t v_a_1091_, uint8_t v_b_1092_, uint8_t v_c_1093_, uint8_t v_d_1094_, uint8_t v_e_1095_, uint8_t v_f_1096_){
_start:
{
uint8_t v___x_1097_; uint8_t v___y_1099_; 
v___x_1097_ = 0;
if (v_a_1091_ == 0)
{
uint8_t v___x_1105_; 
v___x_1105_ = 1;
v___y_1099_ = v___x_1105_;
goto v___jp_1098_;
}
else
{
v___y_1099_ = v___x_1097_;
goto v___jp_1098_;
}
v___jp_1098_:
{
uint8_t v___x_1100_; uint8_t v___x_1101_; uint8_t v___x_1102_; uint8_t v___x_1103_; uint8_t v___x_1104_; 
v___x_1100_ = l_Cavlc_mux(v_b_1092_, v___y_1099_, v___x_1097_);
v___x_1101_ = l_Cavlc_mux(v_c_1093_, v___x_1100_, v___x_1097_);
v___x_1102_ = l_Cavlc_mux(v_d_1094_, v___x_1101_, v___x_1097_);
v___x_1103_ = l_Cavlc_mux(v_e_1095_, v___x_1102_, v___x_1097_);
v___x_1104_ = l_Cavlc_mux(v_f_1096_, v___x_1097_, v___x_1103_);
return v___x_1104_;
}
}
}
static inline uint8_t l_Cavlc_tile16(uint8_t v_a_1120_, uint8_t v_b_1121_, uint8_t v_c_1122_, uint8_t v_d_1123_, uint8_t v_e_1124_, uint8_t v_f_1125_){
_start:
{
uint8_t v___x_1126_; uint8_t v___y_1128_; 
v___x_1126_ = 1;
if (v_a_1120_ == 0)
{
v___y_1128_ = v___x_1126_;
goto v___jp_1127_;
}
else
{
uint8_t v___x_1144_; 
v___x_1144_ = 0;
v___y_1128_ = v___x_1144_;
goto v___jp_1127_;
}
v___jp_1127_:
{
uint8_t v___x_1129_; uint8_t v___x_1130_; uint8_t v___x_1131_; uint8_t v___x_1132_; uint8_t v___x_1133_; uint8_t v___x_1134_; uint8_t v___x_1135_; uint8_t v___x_1136_; uint8_t v___x_1137_; uint8_t v___x_1138_; uint8_t v___x_1139_; uint8_t v___x_1140_; uint8_t v___x_1141_; uint8_t v___x_1142_; uint8_t v___x_1143_; 
v___x_1129_ = 0;
v___x_1130_ = l_Cavlc_mux(v_b_1121_, v___y_1128_, v___x_1129_);
v___x_1131_ = l_Cavlc_mux(v_c_1122_, v___x_1126_, v___x_1130_);
v___x_1132_ = l_Cavlc_mux(v_d_1123_, v___x_1131_, v___x_1129_);
v___x_1133_ = l_Cavlc_mux(v_b_1121_, v___x_1129_, v___y_1128_);
v___x_1134_ = l_Cavlc_mux(v_c_1122_, v___x_1133_, v___x_1130_);
v___x_1135_ = l_Cavlc_mux(v_d_1123_, v___x_1134_, v___x_1129_);
v___x_1136_ = l_Cavlc_mux(v_e_1124_, v___x_1132_, v___x_1135_);
v___x_1137_ = l_Cavlc_mux(v_c_1122_, v___x_1129_, v___x_1130_);
v___x_1138_ = l_Cavlc_mux(v_d_1123_, v___x_1137_, v___x_1129_);
v___x_1139_ = l_Cavlc_mux(v_b_1121_, v___x_1129_, v_a_1120_);
v___x_1140_ = l_Cavlc_mux(v_c_1122_, v___x_1139_, v___x_1129_);
v___x_1141_ = l_Cavlc_mux(v_d_1123_, v___x_1140_, v___x_1129_);
v___x_1142_ = l_Cavlc_mux(v_e_1124_, v___x_1138_, v___x_1141_);
v___x_1143_ = l_Cavlc_mux(v_f_1125_, v___x_1136_, v___x_1142_);
return v___x_1143_;
}
}
}
static inline uint8_t l_Cavlc_tile17(uint8_t v_a_1159_, uint8_t v_b_1160_, uint8_t v_c_1161_, uint8_t v_d_1162_, uint8_t v_e_1163_, uint8_t v_f_1164_){
_start:
{
uint8_t v___y_1166_; uint8_t v___y_1167_; uint8_t v___y_1168_; uint8_t v___y_1169_; uint8_t v___y_1170_; uint8_t v___y_1181_; 
if (v_b_1160_ == 0)
{
uint8_t v___x_1185_; 
v___x_1185_ = 1;
v___y_1181_ = v___x_1185_;
goto v___jp_1180_;
}
else
{
uint8_t v___x_1186_; 
v___x_1186_ = 0;
v___y_1181_ = v___x_1186_;
goto v___jp_1180_;
}
v___jp_1165_:
{
uint8_t v___x_1171_; uint8_t v___x_1172_; uint8_t v___x_1173_; uint8_t v___x_1174_; uint8_t v___x_1175_; uint8_t v___x_1176_; uint8_t v___x_1177_; uint8_t v___x_1178_; uint8_t v___x_1179_; 
v___x_1171_ = l_Cavlc_mux(v_b_1160_, v___y_1167_, v___y_1170_);
v___x_1172_ = l_Cavlc_mux(v_b_1160_, v___y_1170_, v___y_1166_);
v___x_1173_ = l_Cavlc_mux(v_c_1161_, v___x_1171_, v___x_1172_);
v___x_1174_ = l_Cavlc_mux(v_d_1162_, v___x_1173_, v___y_1168_);
v___x_1175_ = l_Cavlc_mux(v_e_1163_, v___y_1168_, v___x_1174_);
v___x_1176_ = l_Cavlc_mux(v_c_1161_, v___y_1166_, v___y_1169_);
v___x_1177_ = l_Cavlc_mux(v_d_1162_, v___y_1166_, v___x_1176_);
v___x_1178_ = l_Cavlc_mux(v_e_1163_, v___x_1177_, v___y_1166_);
v___x_1179_ = l_Cavlc_mux(v_f_1164_, v___x_1175_, v___x_1178_);
return v___x_1179_;
}
v___jp_1180_:
{
uint8_t v___x_1182_; uint8_t v___x_1183_; uint8_t v___x_1184_; 
v___x_1182_ = 0;
v___x_1183_ = l_Cavlc_mux(v_c_1161_, v___y_1181_, v___x_1182_);
v___x_1184_ = 1;
if (v_a_1159_ == 0)
{
v___y_1166_ = v___x_1182_;
v___y_1167_ = v___x_1184_;
v___y_1168_ = v___x_1183_;
v___y_1169_ = v___y_1181_;
v___y_1170_ = v___x_1184_;
goto v___jp_1165_;
}
else
{
v___y_1166_ = v___x_1182_;
v___y_1167_ = v___x_1184_;
v___y_1168_ = v___x_1183_;
v___y_1169_ = v___y_1181_;
v___y_1170_ = v___x_1182_;
goto v___jp_1165_;
}
}
}
}
static inline uint8_t l_Cavlc_tile18(uint8_t v_a_1201_, uint8_t v_b_1202_, uint8_t v_c_1203_, uint8_t v_d_1204_, uint8_t v_e_1205_, uint8_t v_f_1206_){
_start:
{
uint8_t v___y_1208_; 
if (v_a_1201_ == 0)
{
uint8_t v___x_1230_; 
v___x_1230_ = 1;
v___y_1208_ = v___x_1230_;
goto v___jp_1207_;
}
else
{
uint8_t v___x_1231_; 
v___x_1231_ = 0;
v___y_1208_ = v___x_1231_;
goto v___jp_1207_;
}
v___jp_1207_:
{
uint8_t v___x_1209_; uint8_t v___x_1210_; uint8_t v___x_1211_; uint8_t v___x_1212_; uint8_t v___x_1213_; uint8_t v___x_1214_; uint8_t v___x_1215_; uint8_t v___x_1216_; uint8_t v___x_1217_; uint8_t v___x_1218_; uint8_t v___x_1219_; uint8_t v___x_1220_; uint8_t v___x_1221_; uint8_t v___x_1222_; uint8_t v___x_1223_; uint8_t v___x_1224_; uint8_t v___x_1225_; uint8_t v___x_1226_; uint8_t v___x_1227_; uint8_t v___x_1228_; uint8_t v___x_1229_; 
v___x_1209_ = l_Cavlc_mux(v_c_1203_, v___y_1208_, v_a_1201_);
v___x_1210_ = 0;
v___x_1211_ = l_Cavlc_mux(v_b_1202_, v___y_1208_, v___x_1210_);
v___x_1212_ = l_Cavlc_mux(v_d_1204_, v___x_1209_, v___x_1211_);
v___x_1213_ = 1;
v___x_1214_ = l_Cavlc_mux(v_b_1202_, v___y_1208_, v_a_1201_);
v___x_1215_ = l_Cavlc_mux(v_c_1203_, v___x_1213_, v___x_1214_);
v___x_1216_ = l_Cavlc_mux(v_b_1202_, v_a_1201_, v___x_1210_);
v___x_1217_ = l_Cavlc_mux(v_c_1203_, v___x_1214_, v___x_1216_);
v___x_1218_ = l_Cavlc_mux(v_d_1204_, v___x_1215_, v___x_1217_);
v___x_1219_ = l_Cavlc_mux(v_e_1205_, v___x_1212_, v___x_1218_);
v___x_1220_ = l_Cavlc_mux(v_b_1202_, v___x_1210_, v_a_1201_);
v___x_1221_ = l_Cavlc_mux(v_c_1203_, v_b_1202_, v___x_1220_);
v___x_1222_ = l_Cavlc_mux(v_c_1203_, v___y_1208_, v___x_1216_);
v___x_1223_ = l_Cavlc_mux(v_d_1204_, v___x_1221_, v___x_1222_);
v___x_1224_ = l_Cavlc_mux(v_b_1202_, v___x_1213_, v___y_1208_);
v___x_1225_ = l_Cavlc_mux(v_c_1203_, v___x_1224_, v___x_1211_);
v___x_1226_ = l_Cavlc_mux(v_c_1203_, v___x_1210_, v___x_1216_);
v___x_1227_ = l_Cavlc_mux(v_d_1204_, v___x_1225_, v___x_1226_);
v___x_1228_ = l_Cavlc_mux(v_e_1205_, v___x_1223_, v___x_1227_);
v___x_1229_ = l_Cavlc_mux(v_f_1206_, v___x_1219_, v___x_1228_);
return v___x_1229_;
}
}
}
static uint8_t l_Cavlc_tile19(uint8_t v_a_1246_, uint8_t v_b_1247_, uint8_t v_c_1248_, uint8_t v_d_1249_, uint8_t v_e_1250_, uint8_t v_f_1251_){
_start:
{
uint8_t v___x_1252_; uint8_t v___x_1253_; uint8_t v___y_1255_; uint8_t v___y_1256_; uint8_t v___y_1257_; uint8_t v___y_1258_; uint8_t v___y_1275_; 
v___x_1252_ = 1;
v___x_1253_ = l_Cavlc_mux(v_b_1247_, v___x_1252_, v_a_1246_);
if (v_b_1247_ == 0)
{
v___y_1275_ = v___x_1252_;
goto v___jp_1274_;
}
else
{
uint8_t v___x_1281_; 
v___x_1281_ = 0;
v___y_1275_ = v___x_1281_;
goto v___jp_1274_;
}
v___jp_1254_:
{
uint8_t v___x_1259_; uint8_t v___x_1260_; uint8_t v___x_1261_; uint8_t v___x_1262_; uint8_t v___x_1263_; uint8_t v___x_1264_; uint8_t v___x_1265_; uint8_t v___x_1266_; uint8_t v___x_1267_; uint8_t v___x_1268_; uint8_t v___x_1269_; uint8_t v___x_1270_; uint8_t v___x_1271_; uint8_t v___x_1272_; uint8_t v___x_1273_; 
v___x_1259_ = l_Cavlc_mux(v_d_1249_, v___y_1257_, v___y_1258_);
v___x_1260_ = l_Cavlc_mux(v_e_1250_, v___y_1256_, v___x_1259_);
v___x_1261_ = l_Cavlc_mux(v_b_1247_, v___y_1258_, v___y_1255_);
v___x_1262_ = l_Cavlc_mux(v_b_1247_, v_a_1246_, v___y_1258_);
v___x_1263_ = l_Cavlc_mux(v_c_1248_, v___x_1261_, v___x_1262_);
v___x_1264_ = l_Cavlc_mux(v_b_1247_, v___x_1252_, v___y_1258_);
v___x_1265_ = l_Cavlc_mux(v_c_1248_, v___x_1264_, v___y_1255_);
v___x_1266_ = l_Cavlc_mux(v_d_1249_, v___x_1263_, v___x_1265_);
v___x_1267_ = l_Cavlc_mux(v_b_1247_, v___y_1255_, v___y_1258_);
v___x_1268_ = l_Cavlc_mux(v_c_1248_, v___x_1253_, v___x_1267_);
v___x_1269_ = l_Cavlc_mux(v_b_1247_, v___y_1258_, v___x_1252_);
v___x_1270_ = l_Cavlc_mux(v_c_1248_, v___x_1269_, v___x_1252_);
v___x_1271_ = l_Cavlc_mux(v_d_1249_, v___x_1268_, v___x_1270_);
v___x_1272_ = l_Cavlc_mux(v_e_1250_, v___x_1266_, v___x_1271_);
v___x_1273_ = l_Cavlc_mux(v_f_1251_, v___x_1260_, v___x_1272_);
return v___x_1273_;
}
v___jp_1274_:
{
uint8_t v___x_1276_; uint8_t v___x_1277_; uint8_t v___x_1278_; uint8_t v___x_1279_; uint8_t v___x_1280_; 
v___x_1276_ = 0;
v___x_1277_ = l_Cavlc_mux(v_b_1247_, v_a_1246_, v___x_1276_);
v___x_1278_ = l_Cavlc_mux(v_c_1248_, v___y_1275_, v___x_1277_);
v___x_1279_ = l_Cavlc_mux(v_d_1249_, v___x_1253_, v___x_1278_);
v___x_1280_ = l_Cavlc_mux(v_c_1248_, v___x_1277_, v___x_1276_);
if (v_a_1246_ == 0)
{
v___y_1255_ = v___x_1276_;
v___y_1256_ = v___x_1279_;
v___y_1257_ = v___x_1280_;
v___y_1258_ = v___x_1252_;
goto v___jp_1254_;
}
else
{
v___y_1255_ = v___x_1276_;
v___y_1256_ = v___x_1279_;
v___y_1257_ = v___x_1280_;
v___y_1258_ = v___x_1276_;
goto v___jp_1254_;
}
}
}
}
static uint8_t l_Cavlc_tile20(uint8_t v_a_1296_, uint8_t v_b_1297_, uint8_t v_c_1298_, uint8_t v_d_1299_, uint8_t v_e_1300_, uint8_t v_f_1301_){
_start:
{
uint8_t v___y_1303_; uint8_t v___y_1304_; uint8_t v___y_1305_; uint8_t v___y_1306_; uint8_t v___y_1323_; 
if (v_a_1296_ == 0)
{
uint8_t v___x_1331_; 
v___x_1331_ = 1;
v___y_1323_ = v___x_1331_;
goto v___jp_1322_;
}
else
{
uint8_t v___x_1332_; 
v___x_1332_ = 0;
v___y_1323_ = v___x_1332_;
goto v___jp_1322_;
}
v___jp_1302_:
{
uint8_t v___x_1307_; uint8_t v___x_1308_; uint8_t v___x_1309_; uint8_t v___x_1310_; uint8_t v___x_1311_; uint8_t v___x_1312_; uint8_t v___x_1313_; uint8_t v___x_1314_; uint8_t v___x_1315_; uint8_t v___x_1316_; uint8_t v___x_1317_; uint8_t v___x_1318_; uint8_t v___x_1319_; uint8_t v___x_1320_; uint8_t v___x_1321_; 
v___x_1307_ = l_Cavlc_mux(v_b_1297_, v___y_1304_, v_a_1296_);
v___x_1308_ = l_Cavlc_mux(v_c_1298_, v___y_1306_, v___x_1307_);
v___x_1309_ = l_Cavlc_mux(v_b_1297_, v___y_1303_, v_a_1296_);
v___x_1310_ = l_Cavlc_mux(v_c_1298_, v_b_1297_, v___x_1309_);
v___x_1311_ = l_Cavlc_mux(v_d_1299_, v___x_1308_, v___x_1310_);
v___x_1312_ = l_Cavlc_mux(v_e_1300_, v___y_1305_, v___x_1311_);
v___x_1313_ = l_Cavlc_mux(v_b_1297_, v_a_1296_, v___y_1304_);
v___x_1314_ = l_Cavlc_mux(v_c_1298_, v___y_1306_, v___x_1313_);
v___x_1315_ = l_Cavlc_mux(v_c_1298_, v___x_1307_, v___x_1313_);
v___x_1316_ = l_Cavlc_mux(v_d_1299_, v___x_1314_, v___x_1315_);
v___x_1317_ = l_Cavlc_mux(v_c_1298_, v___x_1307_, v___y_1304_);
v___x_1318_ = l_Cavlc_mux(v_c_1298_, v_b_1297_, v___y_1306_);
v___x_1319_ = l_Cavlc_mux(v_d_1299_, v___x_1317_, v___x_1318_);
v___x_1320_ = l_Cavlc_mux(v_e_1300_, v___x_1316_, v___x_1319_);
v___x_1321_ = l_Cavlc_mux(v_f_1301_, v___x_1312_, v___x_1320_);
return v___x_1321_;
}
v___jp_1322_:
{
uint8_t v___x_1324_; uint8_t v___x_1325_; uint8_t v___x_1326_; uint8_t v___x_1327_; uint8_t v___x_1328_; uint8_t v___x_1329_; uint8_t v___x_1330_; 
v___x_1324_ = 1;
v___x_1325_ = l_Cavlc_mux(v_b_1297_, v___y_1323_, v___x_1324_);
v___x_1326_ = l_Cavlc_mux(v_c_1298_, v___x_1325_, v_b_1297_);
v___x_1327_ = 0;
v___x_1328_ = l_Cavlc_mux(v_b_1297_, v___x_1327_, v___y_1323_);
v___x_1329_ = l_Cavlc_mux(v_c_1298_, v___x_1324_, v___x_1328_);
v___x_1330_ = l_Cavlc_mux(v_d_1299_, v___x_1326_, v___x_1329_);
if (v_b_1297_ == 0)
{
v___y_1303_ = v___y_1323_;
v___y_1304_ = v___x_1327_;
v___y_1305_ = v___x_1330_;
v___y_1306_ = v___x_1324_;
goto v___jp_1302_;
}
else
{
v___y_1303_ = v___y_1323_;
v___y_1304_ = v___x_1327_;
v___y_1305_ = v___x_1330_;
v___y_1306_ = v___x_1327_;
goto v___jp_1302_;
}
}
}
}
static uint8_t l_Cavlc_tile21(uint8_t v_a_1347_, uint8_t v_b_1348_, uint8_t v_c_1349_, uint8_t v_d_1350_, uint8_t v_e_1351_, uint8_t v_f_1352_){
_start:
{
uint8_t v___y_1354_; uint8_t v___y_1355_; uint8_t v___y_1356_; uint8_t v___y_1357_; uint8_t v___y_1362_; 
if (v_a_1347_ == 0)
{
uint8_t v___x_1383_; 
v___x_1383_ = 1;
v___y_1362_ = v___x_1383_;
goto v___jp_1361_;
}
else
{
uint8_t v___x_1384_; 
v___x_1384_ = 0;
v___y_1362_ = v___x_1384_;
goto v___jp_1361_;
}
v___jp_1353_:
{
uint8_t v___x_1358_; uint8_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1358_ = l_Cavlc_mux(v_d_1350_, v___y_1355_, v___y_1357_);
v___x_1359_ = l_Cavlc_mux(v_e_1351_, v___y_1354_, v___x_1358_);
v___x_1360_ = l_Cavlc_mux(v_f_1352_, v___y_1356_, v___x_1359_);
return v___x_1360_;
}
v___jp_1361_:
{
uint8_t v___x_1363_; uint8_t v___x_1364_; uint8_t v___x_1365_; uint8_t v___x_1366_; uint8_t v___x_1367_; uint8_t v___x_1368_; uint8_t v___x_1369_; uint8_t v___x_1370_; uint8_t v___x_1371_; uint8_t v___x_1372_; uint8_t v___x_1373_; uint8_t v___x_1374_; uint8_t v___x_1375_; uint8_t v___x_1376_; uint8_t v___x_1377_; uint8_t v___x_1378_; uint8_t v___x_1379_; uint8_t v___x_1380_; uint8_t v___x_1381_; uint8_t v___x_1382_; 
v___x_1363_ = 0;
v___x_1364_ = l_Cavlc_mux(v_b_1348_, v___x_1363_, v_a_1347_);
v___x_1365_ = l_Cavlc_mux(v_c_1349_, v___y_1362_, v___x_1364_);
v___x_1366_ = l_Cavlc_mux(v_b_1348_, v___x_1363_, v___y_1362_);
v___x_1367_ = 1;
v___x_1368_ = l_Cavlc_mux(v_b_1348_, v___x_1367_, v_a_1347_);
v___x_1369_ = l_Cavlc_mux(v_c_1349_, v___x_1366_, v___x_1368_);
v___x_1370_ = l_Cavlc_mux(v_d_1350_, v___x_1365_, v___x_1369_);
v___x_1371_ = l_Cavlc_mux(v_b_1348_, v___y_1362_, v___x_1367_);
v___x_1372_ = l_Cavlc_mux(v_c_1349_, v___x_1368_, v___x_1371_);
v___x_1373_ = l_Cavlc_mux(v_c_1349_, v___x_1371_, v___x_1364_);
v___x_1374_ = l_Cavlc_mux(v_d_1350_, v___x_1372_, v___x_1373_);
v___x_1375_ = l_Cavlc_mux(v_e_1351_, v___x_1370_, v___x_1374_);
v___x_1376_ = l_Cavlc_mux(v_b_1348_, v_a_1347_, v___x_1367_);
v___x_1377_ = l_Cavlc_mux(v_c_1349_, v___x_1376_, v___x_1368_);
v___x_1378_ = l_Cavlc_mux(v_b_1348_, v___x_1367_, v___y_1362_);
v___x_1379_ = l_Cavlc_mux(v_c_1349_, v___x_1378_, v___x_1368_);
v___x_1380_ = l_Cavlc_mux(v_d_1350_, v___x_1377_, v___x_1379_);
v___x_1381_ = l_Cavlc_mux(v_b_1348_, v_a_1347_, v___y_1362_);
v___x_1382_ = l_Cavlc_mux(v_c_1349_, v___x_1376_, v___x_1381_);
if (v_b_1348_ == 0)
{
v___y_1354_ = v___x_1380_;
v___y_1355_ = v___x_1382_;
v___y_1356_ = v___x_1375_;
v___y_1357_ = v___x_1367_;
goto v___jp_1353_;
}
else
{
v___y_1354_ = v___x_1380_;
v___y_1355_ = v___x_1382_;
v___y_1356_ = v___x_1375_;
v___y_1357_ = v___x_1363_;
goto v___jp_1353_;
}
}
}
}
static uint8_t l_Cavlc_tile22(uint8_t v_a_1399_, uint8_t v_b_1400_, uint8_t v_c_1401_, uint8_t v_d_1402_, uint8_t v_e_1403_, uint8_t v_f_1404_){
_start:
{
uint8_t v___x_1405_; uint8_t v___y_1407_; uint8_t v___y_1408_; uint8_t v___y_1409_; uint8_t v___y_1410_; uint8_t v___y_1411_; uint8_t v___y_1412_; uint8_t v___y_1413_; uint8_t v___y_1426_; 
v___x_1405_ = 1;
if (v_a_1399_ == 0)
{
v___y_1426_ = v___x_1405_;
goto v___jp_1425_;
}
else
{
uint8_t v___x_1436_; 
v___x_1436_ = 0;
v___y_1426_ = v___x_1436_;
goto v___jp_1425_;
}
v___jp_1406_:
{
uint8_t v___x_1414_; uint8_t v___x_1415_; uint8_t v___x_1416_; uint8_t v___x_1417_; uint8_t v___x_1418_; uint8_t v___x_1419_; uint8_t v___x_1420_; uint8_t v___x_1421_; uint8_t v___x_1422_; uint8_t v___x_1423_; uint8_t v___x_1424_; 
v___x_1414_ = l_Cavlc_mux(v_d_1402_, v___y_1411_, v___y_1413_);
v___x_1415_ = l_Cavlc_mux(v_e_1403_, v___y_1408_, v___x_1414_);
v___x_1416_ = l_Cavlc_mux(v_b_1400_, v___y_1412_, v___x_1405_);
v___x_1417_ = l_Cavlc_mux(v_c_1401_, v___y_1413_, v___x_1416_);
v___x_1418_ = l_Cavlc_mux(v_d_1402_, v___x_1417_, v___y_1410_);
v___x_1419_ = l_Cavlc_mux(v_b_1400_, v___y_1407_, v___y_1412_);
v___x_1420_ = l_Cavlc_mux(v_c_1401_, v___y_1409_, v___x_1419_);
v___x_1421_ = l_Cavlc_mux(v_c_1401_, v___y_1413_, v_b_1400_);
v___x_1422_ = l_Cavlc_mux(v_d_1402_, v___x_1420_, v___x_1421_);
v___x_1423_ = l_Cavlc_mux(v_e_1403_, v___x_1418_, v___x_1422_);
v___x_1424_ = l_Cavlc_mux(v_f_1404_, v___x_1415_, v___x_1423_);
return v___x_1424_;
}
v___jp_1425_:
{
uint8_t v___x_1427_; uint8_t v___x_1428_; uint8_t v___x_1429_; uint8_t v___x_1430_; uint8_t v___x_1431_; uint8_t v___x_1432_; uint8_t v___x_1433_; uint8_t v___x_1434_; uint8_t v___x_1435_; 
v___x_1427_ = l_Cavlc_mux(v_b_1400_, v___x_1405_, v___y_1426_);
v___x_1428_ = 0;
v___x_1429_ = l_Cavlc_mux(v_b_1400_, v_a_1399_, v___x_1428_);
v___x_1430_ = l_Cavlc_mux(v_c_1401_, v___x_1427_, v___x_1429_);
v___x_1431_ = l_Cavlc_mux(v_b_1400_, v___y_1426_, v___x_1428_);
v___x_1432_ = l_Cavlc_mux(v_c_1401_, v___x_1431_, v___x_1428_);
v___x_1433_ = l_Cavlc_mux(v_d_1402_, v___x_1430_, v___x_1432_);
v___x_1434_ = l_Cavlc_mux(v_b_1400_, v___x_1405_, v_a_1399_);
v___x_1435_ = l_Cavlc_mux(v_c_1401_, v___x_1434_, v_a_1399_);
if (v_b_1400_ == 0)
{
v___y_1407_ = v___x_1428_;
v___y_1408_ = v___x_1433_;
v___y_1409_ = v___x_1427_;
v___y_1410_ = v___x_1431_;
v___y_1411_ = v___x_1435_;
v___y_1412_ = v___y_1426_;
v___y_1413_ = v___x_1405_;
goto v___jp_1406_;
}
else
{
v___y_1407_ = v___x_1428_;
v___y_1408_ = v___x_1433_;
v___y_1409_ = v___x_1427_;
v___y_1410_ = v___x_1431_;
v___y_1411_ = v___x_1435_;
v___y_1412_ = v___y_1426_;
v___y_1413_ = v___x_1428_;
goto v___jp_1406_;
}
}
}
}
static uint8_t l_Cavlc_tile23(uint8_t v_a_1451_, uint8_t v_b_1452_, uint8_t v_c_1453_, uint8_t v_d_1454_, uint8_t v_e_1455_, uint8_t v_f_1456_){
_start:
{
uint8_t v___y_1458_; uint8_t v___y_1459_; uint8_t v___y_1460_; uint8_t v___y_1461_; uint8_t v___y_1462_; uint8_t v___y_1463_; uint8_t v___y_1477_; 
if (v_a_1451_ == 0)
{
uint8_t v___x_1486_; 
v___x_1486_ = 1;
v___y_1477_ = v___x_1486_;
goto v___jp_1476_;
}
else
{
uint8_t v___x_1487_; 
v___x_1487_ = 0;
v___y_1477_ = v___x_1487_;
goto v___jp_1476_;
}
v___jp_1457_:
{
uint8_t v___x_1464_; uint8_t v___x_1465_; uint8_t v___x_1466_; uint8_t v___x_1467_; uint8_t v___x_1468_; uint8_t v___x_1469_; uint8_t v___x_1470_; uint8_t v___x_1471_; uint8_t v___x_1472_; uint8_t v___x_1473_; uint8_t v___x_1474_; uint8_t v___x_1475_; 
v___x_1464_ = l_Cavlc_mux(v_c_1453_, v_b_1452_, v___y_1463_);
v___x_1465_ = l_Cavlc_mux(v_d_1454_, v___y_1461_, v___x_1464_);
v___x_1466_ = l_Cavlc_mux(v_e_1455_, v___y_1459_, v___x_1465_);
v___x_1467_ = l_Cavlc_mux(v_b_1452_, v___y_1462_, v___y_1460_);
v___x_1468_ = l_Cavlc_mux(v_c_1453_, v___x_1467_, v___y_1462_);
v___x_1469_ = l_Cavlc_mux(v_d_1454_, v___x_1468_, v___x_1464_);
v___x_1470_ = l_Cavlc_mux(v_b_1452_, v___y_1462_, v_a_1451_);
v___x_1471_ = l_Cavlc_mux(v_b_1452_, v___y_1458_, v___y_1460_);
v___x_1472_ = l_Cavlc_mux(v_c_1453_, v___x_1470_, v___x_1471_);
v___x_1473_ = l_Cavlc_mux(v_d_1454_, v___y_1462_, v___x_1472_);
v___x_1474_ = l_Cavlc_mux(v_e_1455_, v___x_1469_, v___x_1473_);
v___x_1475_ = l_Cavlc_mux(v_f_1456_, v___x_1466_, v___x_1474_);
return v___x_1475_;
}
v___jp_1476_:
{
uint8_t v___x_1478_; uint8_t v___x_1479_; uint8_t v___x_1480_; uint8_t v___x_1481_; uint8_t v___x_1482_; uint8_t v___x_1483_; uint8_t v___x_1484_; uint8_t v___x_1485_; 
v___x_1478_ = 0;
v___x_1479_ = l_Cavlc_mux(v_b_1452_, v___y_1477_, v___x_1478_);
v___x_1480_ = l_Cavlc_mux(v_c_1453_, v___x_1479_, v___x_1478_);
v___x_1481_ = 1;
v___x_1482_ = l_Cavlc_mux(v_c_1453_, v___x_1481_, v___x_1479_);
v___x_1483_ = l_Cavlc_mux(v_d_1454_, v___x_1480_, v___x_1482_);
v___x_1484_ = l_Cavlc_mux(v_b_1452_, v_a_1451_, v___x_1478_);
v___x_1485_ = l_Cavlc_mux(v_c_1453_, v___x_1484_, v___x_1478_);
if (v_b_1452_ == 0)
{
v___y_1458_ = v___x_1481_;
v___y_1459_ = v___x_1483_;
v___y_1460_ = v___y_1477_;
v___y_1461_ = v___x_1485_;
v___y_1462_ = v___x_1478_;
v___y_1463_ = v___x_1481_;
goto v___jp_1457_;
}
else
{
v___y_1458_ = v___x_1481_;
v___y_1459_ = v___x_1483_;
v___y_1460_ = v___y_1477_;
v___y_1461_ = v___x_1485_;
v___y_1462_ = v___x_1478_;
v___y_1463_ = v___x_1478_;
goto v___jp_1457_;
}
}
}
}
static inline uint8_t l_Cavlc_tile24(uint8_t v_a_1502_, uint8_t v_b_1503_, uint8_t v_c_1504_, uint8_t v_d_1505_, uint8_t v_e_1506_, uint8_t v_f_1507_){
_start:
{
uint8_t v___y_1509_; uint8_t v___y_1510_; uint8_t v___y_1521_; 
if (v_b_1503_ == 0)
{
uint8_t v___x_1524_; 
v___x_1524_ = 1;
v___y_1521_ = v___x_1524_;
goto v___jp_1520_;
}
else
{
uint8_t v___x_1525_; 
v___x_1525_ = 0;
v___y_1521_ = v___x_1525_;
goto v___jp_1520_;
}
v___jp_1508_:
{
uint8_t v___x_1511_; uint8_t v___x_1512_; uint8_t v___x_1513_; uint8_t v___x_1514_; uint8_t v___x_1515_; uint8_t v___x_1516_; uint8_t v___x_1517_; uint8_t v___x_1518_; uint8_t v___x_1519_; 
v___x_1511_ = 0;
v___x_1512_ = l_Cavlc_mux(v_b_1503_, v___y_1510_, v___x_1511_);
v___x_1513_ = l_Cavlc_mux(v_c_1504_, v___y_1509_, v___x_1512_);
v___x_1514_ = l_Cavlc_mux(v_d_1505_, v___x_1513_, v___x_1512_);
v___x_1515_ = l_Cavlc_mux(v_c_1504_, v___y_1509_, v___x_1511_);
v___x_1516_ = l_Cavlc_mux(v_c_1504_, v___x_1512_, v___x_1511_);
v___x_1517_ = l_Cavlc_mux(v_d_1505_, v___x_1515_, v___x_1516_);
v___x_1518_ = l_Cavlc_mux(v_e_1506_, v___x_1514_, v___x_1517_);
v___x_1519_ = l_Cavlc_mux(v_f_1507_, v___x_1518_, v___x_1513_);
return v___x_1519_;
}
v___jp_1520_:
{
if (v_a_1502_ == 0)
{
uint8_t v___x_1522_; 
v___x_1522_ = 1;
v___y_1509_ = v___y_1521_;
v___y_1510_ = v___x_1522_;
goto v___jp_1508_;
}
else
{
uint8_t v___x_1523_; 
v___x_1523_ = 0;
v___y_1509_ = v___y_1521_;
v___y_1510_ = v___x_1523_;
goto v___jp_1508_;
}
}
}
}
static uint8_t l_Cavlc_tile25(uint8_t v_a_1540_, uint8_t v_b_1541_, uint8_t v_c_1542_, uint8_t v_d_1543_, uint8_t v_e_1544_, uint8_t v_f_1545_){
_start:
{
uint8_t v___y_1547_; uint8_t v___y_1548_; uint8_t v___y_1549_; uint8_t v___y_1550_; uint8_t v___y_1551_; uint8_t v___y_1552_; uint8_t v___y_1570_; 
if (v_a_1540_ == 0)
{
uint8_t v___x_1576_; 
v___x_1576_ = 1;
v___y_1570_ = v___x_1576_;
goto v___jp_1569_;
}
else
{
uint8_t v___x_1577_; 
v___x_1577_ = 0;
v___y_1570_ = v___x_1577_;
goto v___jp_1569_;
}
v___jp_1546_:
{
uint8_t v___x_1553_; uint8_t v___x_1554_; uint8_t v___x_1555_; uint8_t v___x_1556_; uint8_t v___x_1557_; uint8_t v___x_1558_; uint8_t v___x_1559_; uint8_t v___x_1560_; uint8_t v___x_1561_; uint8_t v___x_1562_; uint8_t v___x_1563_; uint8_t v___x_1564_; uint8_t v___x_1565_; uint8_t v___x_1566_; uint8_t v___x_1567_; uint8_t v___x_1568_; 
v___x_1553_ = l_Cavlc_mux(v_c_1542_, v___y_1551_, v___y_1552_);
v___x_1554_ = 1;
v___x_1555_ = l_Cavlc_mux(v_b_1541_, v___x_1554_, v___y_1550_);
v___x_1556_ = l_Cavlc_mux(v_c_1542_, v___y_1551_, v___x_1555_);
v___x_1557_ = l_Cavlc_mux(v_d_1543_, v___x_1553_, v___x_1556_);
v___x_1558_ = l_Cavlc_mux(v_e_1544_, v___y_1548_, v___x_1557_);
v___x_1559_ = l_Cavlc_mux(v_c_1542_, v___x_1554_, v___y_1547_);
v___x_1560_ = l_Cavlc_mux(v_b_1541_, v___x_1554_, v_a_1540_);
v___x_1561_ = l_Cavlc_mux(v_b_1541_, v_a_1540_, v___y_1550_);
v___x_1562_ = l_Cavlc_mux(v_c_1542_, v___x_1560_, v___x_1561_);
v___x_1563_ = l_Cavlc_mux(v_d_1543_, v___x_1559_, v___x_1562_);
v___x_1564_ = l_Cavlc_mux(v_c_1542_, v___y_1549_, v___y_1552_);
v___x_1565_ = l_Cavlc_mux(v_c_1542_, v___y_1552_, v___x_1555_);
v___x_1566_ = l_Cavlc_mux(v_d_1543_, v___x_1564_, v___x_1565_);
v___x_1567_ = l_Cavlc_mux(v_e_1544_, v___x_1563_, v___x_1566_);
v___x_1568_ = l_Cavlc_mux(v_f_1545_, v___x_1558_, v___x_1567_);
return v___x_1568_;
}
v___jp_1569_:
{
uint8_t v___x_1571_; uint8_t v___x_1572_; uint8_t v___x_1573_; uint8_t v___x_1574_; 
v___x_1571_ = 0;
v___x_1572_ = l_Cavlc_mux(v_b_1541_, v___y_1570_, v___x_1571_);
v___x_1573_ = l_Cavlc_mux(v_b_1541_, v_a_1540_, v___x_1571_);
v___x_1574_ = l_Cavlc_mux(v_d_1543_, v___x_1572_, v___x_1573_);
if (v_b_1541_ == 0)
{
uint8_t v___x_1575_; 
v___x_1575_ = 1;
v___y_1547_ = v___x_1573_;
v___y_1548_ = v___x_1574_;
v___y_1549_ = v___x_1571_;
v___y_1550_ = v___y_1570_;
v___y_1551_ = v___x_1572_;
v___y_1552_ = v___x_1575_;
goto v___jp_1546_;
}
else
{
v___y_1547_ = v___x_1573_;
v___y_1548_ = v___x_1574_;
v___y_1549_ = v___x_1571_;
v___y_1550_ = v___y_1570_;
v___y_1551_ = v___x_1572_;
v___y_1552_ = v___x_1571_;
goto v___jp_1546_;
}
}
}
}
static inline uint8_t l_Cavlc_tile26(uint8_t v_a_1592_, uint8_t v_b_1593_, uint8_t v_c_1594_, uint8_t v_d_1595_, uint8_t v_e_1596_, uint8_t v_f_1597_){
_start:
{
uint8_t v___y_1599_; uint8_t v___y_1600_; uint8_t v___y_1601_; uint8_t v___y_1602_; uint8_t v___x_1609_; uint8_t v___y_1611_; 
v___x_1609_ = 1;
if (v_a_1592_ == 0)
{
v___y_1611_ = v___x_1609_;
goto v___jp_1610_;
}
else
{
uint8_t v___x_1621_; 
v___x_1621_ = 0;
v___y_1611_ = v___x_1621_;
goto v___jp_1610_;
}
v___jp_1598_:
{
uint8_t v___x_1603_; uint8_t v___x_1604_; uint8_t v___x_1605_; uint8_t v___x_1606_; uint8_t v___x_1607_; uint8_t v___x_1608_; 
v___x_1603_ = l_Cavlc_mux(v_c_1594_, v___y_1602_, v___y_1600_);
v___x_1604_ = l_Cavlc_mux(v_d_1595_, v___x_1603_, v___y_1600_);
v___x_1605_ = l_Cavlc_mux(v_c_1594_, v___y_1599_, v___y_1600_);
v___x_1606_ = l_Cavlc_mux(v_d_1595_, v___x_1605_, v___y_1599_);
v___x_1607_ = l_Cavlc_mux(v_e_1596_, v___x_1604_, v___x_1606_);
v___x_1608_ = l_Cavlc_mux(v_f_1597_, v___y_1601_, v___x_1607_);
return v___x_1608_;
}
v___jp_1610_:
{
uint8_t v___x_1612_; uint8_t v___x_1613_; uint8_t v___x_1614_; uint8_t v___x_1615_; uint8_t v___x_1616_; uint8_t v___x_1617_; uint8_t v___x_1618_; uint8_t v___x_1619_; uint8_t v___x_1620_; 
v___x_1612_ = l_Cavlc_mux(v_b_1593_, v___x_1609_, v___y_1611_);
v___x_1613_ = 0;
v___x_1614_ = l_Cavlc_mux(v_c_1594_, v___x_1612_, v___x_1613_);
v___x_1615_ = l_Cavlc_mux(v_d_1595_, v___x_1614_, v___x_1613_);
v___x_1616_ = l_Cavlc_mux(v_b_1593_, v___x_1613_, v_a_1592_);
v___x_1617_ = l_Cavlc_mux(v_b_1593_, v___y_1611_, v___x_1613_);
v___x_1618_ = l_Cavlc_mux(v_c_1594_, v___x_1616_, v___x_1617_);
v___x_1619_ = l_Cavlc_mux(v_d_1595_, v___x_1618_, v___x_1613_);
v___x_1620_ = l_Cavlc_mux(v_e_1596_, v___x_1615_, v___x_1619_);
if (v_b_1593_ == 0)
{
v___y_1599_ = v___x_1617_;
v___y_1600_ = v___x_1613_;
v___y_1601_ = v___x_1620_;
v___y_1602_ = v___x_1609_;
goto v___jp_1598_;
}
else
{
v___y_1599_ = v___x_1617_;
v___y_1600_ = v___x_1613_;
v___y_1601_ = v___x_1620_;
v___y_1602_ = v___x_1613_;
goto v___jp_1598_;
}
}
}
}
static inline uint8_t l_Cavlc_tile27(uint8_t v_a_1636_, uint8_t v_b_1637_, uint8_t v_c_1638_, uint8_t v_d_1639_, uint8_t v_e_1640_, uint8_t v_f_1641_){
_start:
{
uint8_t v___x_1642_; uint8_t v___x_1643_; uint8_t v___y_1645_; uint8_t v___y_1646_; uint8_t v___y_1647_; uint8_t v___y_1648_; uint8_t v___x_1656_; uint8_t v___y_1658_; 
v___x_1642_ = 0;
v___x_1643_ = l_Cavlc_mux(v_b_1637_, v_a_1636_, v___x_1642_);
v___x_1656_ = l_Cavlc_mux(v_c_1638_, v___x_1643_, v___x_1642_);
if (v_a_1636_ == 0)
{
uint8_t v___x_1666_; 
v___x_1666_ = 1;
v___y_1658_ = v___x_1666_;
goto v___jp_1657_;
}
else
{
v___y_1658_ = v___x_1642_;
goto v___jp_1657_;
}
v___jp_1644_:
{
uint8_t v___x_1649_; uint8_t v___x_1650_; uint8_t v___x_1651_; uint8_t v___x_1652_; uint8_t v___x_1653_; uint8_t v___x_1654_; uint8_t v___x_1655_; 
v___x_1649_ = l_Cavlc_mux(v_c_1638_, v___y_1645_, v___y_1648_);
v___x_1650_ = l_Cavlc_mux(v_d_1639_, v___x_1643_, v___x_1649_);
v___x_1651_ = l_Cavlc_mux(v_b_1637_, v___x_1642_, v___y_1646_);
v___x_1652_ = l_Cavlc_mux(v_c_1638_, v___x_1651_, v___x_1642_);
v___x_1653_ = l_Cavlc_mux(v_d_1639_, v___x_1652_, v___x_1642_);
v___x_1654_ = l_Cavlc_mux(v_e_1640_, v___x_1650_, v___x_1653_);
v___x_1655_ = l_Cavlc_mux(v_f_1641_, v___y_1647_, v___x_1654_);
return v___x_1655_;
}
v___jp_1657_:
{
uint8_t v___x_1659_; uint8_t v___x_1660_; uint8_t v___x_1661_; uint8_t v___x_1662_; uint8_t v___x_1663_; uint8_t v___x_1664_; 
v___x_1659_ = l_Cavlc_mux(v_b_1637_, v___y_1658_, v___x_1642_);
v___x_1660_ = l_Cavlc_mux(v_c_1638_, v___x_1659_, v___x_1642_);
v___x_1661_ = l_Cavlc_mux(v_d_1639_, v___x_1656_, v___x_1660_);
v___x_1662_ = l_Cavlc_mux(v_b_1637_, v___x_1642_, v_a_1636_);
v___x_1663_ = l_Cavlc_mux(v_c_1638_, v___x_1662_, v___x_1642_);
v___x_1664_ = l_Cavlc_mux(v_e_1640_, v___x_1661_, v___x_1663_);
if (v_b_1637_ == 0)
{
uint8_t v___x_1665_; 
v___x_1665_ = 1;
v___y_1645_ = v___x_1659_;
v___y_1646_ = v___y_1658_;
v___y_1647_ = v___x_1664_;
v___y_1648_ = v___x_1665_;
goto v___jp_1644_;
}
else
{
v___y_1645_ = v___x_1659_;
v___y_1646_ = v___y_1658_;
v___y_1647_ = v___x_1664_;
v___y_1648_ = v___x_1642_;
goto v___jp_1644_;
}
}
}
}
static uint8_t l_Cavlc_tile28(uint8_t v_a_1681_, uint8_t v_b_1682_, uint8_t v_c_1683_, uint8_t v_d_1684_, uint8_t v_e_1685_, uint8_t v_f_1686_){
_start:
{
uint8_t v___y_1688_; uint8_t v___y_1689_; uint8_t v___y_1690_; uint8_t v___y_1691_; uint8_t v___y_1692_; uint8_t v___y_1693_; uint8_t v___y_1694_; uint8_t v___y_1704_; uint8_t v___y_1705_; uint8_t v___y_1706_; uint8_t v___y_1707_; uint8_t v___y_1708_; uint8_t v___y_1718_; 
if (v_b_1682_ == 0)
{
uint8_t v___x_1726_; 
v___x_1726_ = 1;
v___y_1718_ = v___x_1726_;
goto v___jp_1717_;
}
else
{
uint8_t v___x_1727_; 
v___x_1727_ = 0;
v___y_1718_ = v___x_1727_;
goto v___jp_1717_;
}
v___jp_1687_:
{
uint8_t v___x_1695_; uint8_t v___x_1696_; uint8_t v___x_1697_; uint8_t v___x_1698_; uint8_t v___x_1699_; uint8_t v___x_1700_; uint8_t v___x_1701_; uint8_t v___x_1702_; 
v___x_1695_ = l_Cavlc_mux(v_d_1684_, v___y_1694_, v___y_1690_);
v___x_1696_ = l_Cavlc_mux(v_b_1682_, v___y_1689_, v___y_1692_);
v___x_1697_ = l_Cavlc_mux(v_c_1683_, v___x_1696_, v___y_1688_);
v___x_1698_ = l_Cavlc_mux(v_b_1682_, v___y_1692_, v___y_1693_);
v___x_1699_ = l_Cavlc_mux(v_c_1683_, v___x_1698_, v_a_1681_);
v___x_1700_ = l_Cavlc_mux(v_d_1684_, v___x_1697_, v___x_1699_);
v___x_1701_ = l_Cavlc_mux(v_e_1685_, v___x_1695_, v___x_1700_);
v___x_1702_ = l_Cavlc_mux(v_f_1686_, v___y_1691_, v___x_1701_);
return v___x_1702_;
}
v___jp_1703_:
{
uint8_t v___x_1709_; uint8_t v___x_1710_; uint8_t v___x_1711_; uint8_t v___x_1712_; uint8_t v___x_1713_; uint8_t v___x_1714_; uint8_t v___x_1715_; uint8_t v___x_1716_; 
v___x_1709_ = l_Cavlc_mux(v_b_1682_, v___y_1708_, v___y_1705_);
v___x_1710_ = l_Cavlc_mux(v_b_1682_, v_a_1681_, v___y_1708_);
v___x_1711_ = l_Cavlc_mux(v_c_1683_, v___x_1709_, v___x_1710_);
v___x_1712_ = l_Cavlc_mux(v_b_1682_, v___y_1707_, v_a_1681_);
v___x_1713_ = l_Cavlc_mux(v_b_1682_, v___y_1708_, v_a_1681_);
v___x_1714_ = l_Cavlc_mux(v_c_1683_, v___x_1712_, v___x_1713_);
v___x_1715_ = l_Cavlc_mux(v_d_1684_, v___x_1711_, v___x_1714_);
v___x_1716_ = l_Cavlc_mux(v_e_1685_, v___y_1706_, v___x_1715_);
if (v_c_1683_ == 0)
{
v___y_1688_ = v___y_1704_;
v___y_1689_ = v___y_1705_;
v___y_1690_ = v___x_1712_;
v___y_1691_ = v___x_1716_;
v___y_1692_ = v___y_1708_;
v___y_1693_ = v___y_1707_;
v___y_1694_ = v___y_1705_;
goto v___jp_1687_;
}
else
{
v___y_1688_ = v___y_1704_;
v___y_1689_ = v___y_1705_;
v___y_1690_ = v___x_1712_;
v___y_1691_ = v___x_1716_;
v___y_1692_ = v___y_1708_;
v___y_1693_ = v___y_1707_;
v___y_1694_ = v___y_1707_;
goto v___jp_1687_;
}
}
v___jp_1717_:
{
uint8_t v___x_1719_; uint8_t v___x_1720_; uint8_t v___x_1721_; uint8_t v___x_1722_; uint8_t v___x_1723_; uint8_t v___x_1724_; uint8_t v___x_1725_; 
v___x_1719_ = 0;
v___x_1720_ = l_Cavlc_mux(v_b_1682_, v_a_1681_, v___x_1719_);
v___x_1721_ = l_Cavlc_mux(v_c_1683_, v___y_1718_, v___x_1720_);
v___x_1722_ = 1;
v___x_1723_ = l_Cavlc_mux(v_b_1682_, v___x_1722_, v_a_1681_);
v___x_1724_ = l_Cavlc_mux(v_c_1683_, v_a_1681_, v___x_1723_);
v___x_1725_ = l_Cavlc_mux(v_d_1684_, v___x_1721_, v___x_1724_);
if (v_a_1681_ == 0)
{
v___y_1704_ = v___x_1720_;
v___y_1705_ = v___x_1722_;
v___y_1706_ = v___x_1725_;
v___y_1707_ = v___x_1719_;
v___y_1708_ = v___x_1722_;
goto v___jp_1703_;
}
else
{
v___y_1704_ = v___x_1720_;
v___y_1705_ = v___x_1722_;
v___y_1706_ = v___x_1725_;
v___y_1707_ = v___x_1719_;
v___y_1708_ = v___x_1719_;
goto v___jp_1703_;
}
}
}
}
static inline uint8_t l_Cavlc_tile29(uint8_t v_a_1742_, uint8_t v_b_1743_, uint8_t v_c_1744_, uint8_t v_d_1745_, uint8_t v_e_1746_, uint8_t v_f_1747_){
_start:
{
uint8_t v___x_1748_; uint8_t v___y_1750_; uint8_t v___y_1751_; uint8_t v___y_1752_; uint8_t v___y_1772_; 
v___x_1748_ = 0;
if (v_a_1742_ == 0)
{
uint8_t v___x_1775_; 
v___x_1775_ = 1;
v___y_1772_ = v___x_1775_;
goto v___jp_1771_;
}
else
{
v___y_1772_ = v___x_1748_;
goto v___jp_1771_;
}
v___jp_1749_:
{
uint8_t v___x_1753_; uint8_t v___x_1754_; uint8_t v___x_1755_; uint8_t v___x_1756_; uint8_t v___x_1757_; uint8_t v___x_1758_; uint8_t v___x_1759_; uint8_t v___x_1760_; uint8_t v___x_1761_; uint8_t v___x_1762_; uint8_t v___x_1763_; uint8_t v___x_1764_; uint8_t v___x_1765_; uint8_t v___x_1766_; uint8_t v___x_1767_; uint8_t v___x_1768_; uint8_t v___x_1769_; uint8_t v___x_1770_; 
v___x_1753_ = l_Cavlc_mux(v_c_1744_, v___y_1750_, v___y_1752_);
v___x_1754_ = 1;
v___x_1755_ = l_Cavlc_mux(v_b_1743_, v___x_1748_, v_a_1742_);
v___x_1756_ = l_Cavlc_mux(v_c_1744_, v___x_1754_, v___x_1755_);
v___x_1757_ = l_Cavlc_mux(v_d_1745_, v___x_1753_, v___x_1756_);
v___x_1758_ = l_Cavlc_mux(v_b_1743_, v___y_1751_, v___x_1754_);
v___x_1759_ = l_Cavlc_mux(v_c_1744_, v___y_1752_, v___x_1758_);
v___x_1760_ = l_Cavlc_mux(v_b_1743_, v___x_1754_, v_a_1742_);
v___x_1761_ = l_Cavlc_mux(v_c_1744_, v___x_1758_, v___x_1760_);
v___x_1762_ = l_Cavlc_mux(v_d_1745_, v___x_1759_, v___x_1761_);
v___x_1763_ = l_Cavlc_mux(v_e_1746_, v___x_1757_, v___x_1762_);
v___x_1764_ = l_Cavlc_mux(v_b_1743_, v_a_1742_, v___x_1754_);
v___x_1765_ = l_Cavlc_mux(v_c_1744_, v___y_1750_, v___x_1764_);
v___x_1766_ = l_Cavlc_mux(v_d_1745_, v___x_1765_, v___x_1761_);
v___x_1767_ = l_Cavlc_mux(v_c_1744_, v___x_1754_, v___y_1752_);
v___x_1768_ = l_Cavlc_mux(v_d_1745_, v_c_1744_, v___x_1767_);
v___x_1769_ = l_Cavlc_mux(v_e_1746_, v___x_1766_, v___x_1768_);
v___x_1770_ = l_Cavlc_mux(v_f_1747_, v___x_1763_, v___x_1769_);
return v___x_1770_;
}
v___jp_1771_:
{
uint8_t v___x_1773_; 
v___x_1773_ = l_Cavlc_mux(v_b_1743_, v___x_1748_, v___y_1772_);
if (v_b_1743_ == 0)
{
uint8_t v___x_1774_; 
v___x_1774_ = 1;
v___y_1750_ = v___x_1773_;
v___y_1751_ = v___y_1772_;
v___y_1752_ = v___x_1774_;
goto v___jp_1749_;
}
else
{
v___y_1750_ = v___x_1773_;
v___y_1751_ = v___y_1772_;
v___y_1752_ = v___x_1748_;
goto v___jp_1749_;
}
}
}
}
static inline uint8_t l_Cavlc_tile30(uint8_t v_a_1790_, uint8_t v_b_1791_, uint8_t v_c_1792_, uint8_t v_d_1793_, uint8_t v_e_1794_, uint8_t v_f_1795_){
_start:
{
uint8_t v___x_1796_; uint8_t v___x_1797_; uint8_t v___x_1798_; uint8_t v___y_1800_; 
v___x_1796_ = 1;
v___x_1797_ = l_Cavlc_mux(v_b_1791_, v_a_1790_, v___x_1796_);
v___x_1798_ = l_Cavlc_mux(v_c_1792_, v_a_1790_, v___x_1797_);
if (v_a_1790_ == 0)
{
v___y_1800_ = v___x_1796_;
goto v___jp_1799_;
}
else
{
uint8_t v___x_1822_; 
v___x_1822_ = 0;
v___y_1800_ = v___x_1822_;
goto v___jp_1799_;
}
v___jp_1799_:
{
uint8_t v___x_1801_; uint8_t v___x_1802_; uint8_t v___x_1803_; uint8_t v___x_1804_; uint8_t v___x_1805_; uint8_t v___x_1806_; uint8_t v___x_1807_; uint8_t v___x_1808_; uint8_t v___x_1809_; uint8_t v___x_1810_; uint8_t v___x_1811_; uint8_t v___x_1812_; uint8_t v___x_1813_; uint8_t v___x_1814_; uint8_t v___x_1815_; uint8_t v___x_1816_; uint8_t v___x_1817_; uint8_t v___x_1818_; uint8_t v___x_1819_; uint8_t v___x_1820_; uint8_t v___x_1821_; 
v___x_1801_ = l_Cavlc_mux(v_b_1791_, v___y_1800_, v_a_1790_);
v___x_1802_ = l_Cavlc_mux(v_b_1791_, v___x_1796_, v___y_1800_);
v___x_1803_ = l_Cavlc_mux(v_c_1792_, v___x_1801_, v___x_1802_);
v___x_1804_ = l_Cavlc_mux(v_d_1793_, v___x_1798_, v___x_1803_);
v___x_1805_ = 0;
v___x_1806_ = l_Cavlc_mux(v_b_1791_, v_a_1790_, v___x_1805_);
v___x_1807_ = l_Cavlc_mux(v_c_1792_, v___x_1796_, v___x_1806_);
v___x_1808_ = l_Cavlc_mux(v_b_1791_, v_a_1790_, v___y_1800_);
v___x_1809_ = l_Cavlc_mux(v_c_1792_, v___x_1805_, v___x_1808_);
v___x_1810_ = l_Cavlc_mux(v_d_1793_, v___x_1807_, v___x_1809_);
v___x_1811_ = l_Cavlc_mux(v_e_1794_, v___x_1804_, v___x_1810_);
v___x_1812_ = l_Cavlc_mux(v_b_1791_, v___y_1800_, v___x_1805_);
v___x_1813_ = l_Cavlc_mux(v_c_1792_, v_b_1791_, v___x_1812_);
v___x_1814_ = l_Cavlc_mux(v_c_1792_, v___x_1806_, v___x_1805_);
v___x_1815_ = l_Cavlc_mux(v_d_1793_, v___x_1813_, v___x_1814_);
v___x_1816_ = l_Cavlc_mux(v_b_1791_, v___x_1805_, v_a_1790_);
v___x_1817_ = l_Cavlc_mux(v_c_1792_, v___x_1816_, v___x_1812_);
v___x_1818_ = l_Cavlc_mux(v_c_1792_, v___x_1805_, v_b_1791_);
v___x_1819_ = l_Cavlc_mux(v_d_1793_, v___x_1817_, v___x_1818_);
v___x_1820_ = l_Cavlc_mux(v_e_1794_, v___x_1815_, v___x_1819_);
v___x_1821_ = l_Cavlc_mux(v_f_1795_, v___x_1811_, v___x_1820_);
return v___x_1821_;
}
}
}
static uint8_t l_Cavlc_tile31(uint8_t v_a_1837_, uint8_t v_b_1838_, uint8_t v_c_1839_, uint8_t v_d_1840_, uint8_t v_e_1841_, uint8_t v_f_1842_){
_start:
{
uint8_t v___y_1844_; uint8_t v___y_1845_; uint8_t v___y_1846_; uint8_t v___y_1847_; uint8_t v___y_1848_; uint8_t v___y_1849_; uint8_t v___y_1857_; 
if (v_a_1837_ == 0)
{
uint8_t v___x_1871_; 
v___x_1871_ = 1;
v___y_1857_ = v___x_1871_;
goto v___jp_1856_;
}
else
{
uint8_t v___x_1872_; 
v___x_1872_ = 0;
v___y_1857_ = v___x_1872_;
goto v___jp_1856_;
}
v___jp_1843_:
{
uint8_t v___x_1850_; uint8_t v___x_1851_; uint8_t v___x_1852_; uint8_t v___x_1853_; uint8_t v___x_1854_; uint8_t v___x_1855_; 
v___x_1850_ = l_Cavlc_mux(v_c_1839_, v___y_1848_, v___y_1849_);
v___x_1851_ = l_Cavlc_mux(v_b_1838_, v___y_1844_, v___y_1847_);
v___x_1852_ = l_Cavlc_mux(v_c_1839_, v___x_1851_, v___y_1844_);
v___x_1853_ = l_Cavlc_mux(v_d_1840_, v___x_1850_, v___x_1852_);
v___x_1854_ = l_Cavlc_mux(v_e_1841_, v___y_1846_, v___x_1853_);
v___x_1855_ = l_Cavlc_mux(v_f_1842_, v___y_1845_, v___x_1854_);
return v___x_1855_;
}
v___jp_1856_:
{
uint8_t v___x_1858_; uint8_t v___x_1859_; uint8_t v___x_1860_; uint8_t v___x_1861_; uint8_t v___x_1862_; uint8_t v___x_1863_; uint8_t v___x_1864_; uint8_t v___x_1865_; uint8_t v___x_1866_; uint8_t v___x_1867_; uint8_t v___x_1868_; uint8_t v___x_1869_; uint8_t v___x_1870_; 
v___x_1858_ = 0;
v___x_1859_ = l_Cavlc_mux(v_b_1838_, v___y_1857_, v___x_1858_);
v___x_1860_ = 1;
v___x_1861_ = l_Cavlc_mux(v_b_1838_, v_a_1837_, v___x_1860_);
v___x_1862_ = l_Cavlc_mux(v_c_1839_, v___x_1859_, v___x_1861_);
v___x_1863_ = l_Cavlc_mux(v_b_1838_, v___x_1860_, v___y_1857_);
v___x_1864_ = l_Cavlc_mux(v_c_1839_, v___x_1863_, v___x_1860_);
v___x_1865_ = l_Cavlc_mux(v_d_1840_, v___x_1862_, v___x_1864_);
v___x_1866_ = l_Cavlc_mux(v_c_1839_, v___x_1858_, v___x_1859_);
v___x_1867_ = l_Cavlc_mux(v_d_1840_, v___x_1863_, v___x_1866_);
v___x_1868_ = l_Cavlc_mux(v_e_1841_, v___x_1865_, v___x_1867_);
v___x_1869_ = l_Cavlc_mux(v_b_1838_, v_a_1837_, v___y_1857_);
v___x_1870_ = l_Cavlc_mux(v_d_1840_, v___y_1857_, v___x_1869_);
if (v_b_1838_ == 0)
{
v___y_1844_ = v___x_1858_;
v___y_1845_ = v___x_1868_;
v___y_1846_ = v___x_1870_;
v___y_1847_ = v___y_1857_;
v___y_1848_ = v___x_1869_;
v___y_1849_ = v___x_1860_;
goto v___jp_1843_;
}
else
{
v___y_1844_ = v___x_1858_;
v___y_1845_ = v___x_1868_;
v___y_1846_ = v___x_1870_;
v___y_1847_ = v___y_1857_;
v___y_1848_ = v___x_1869_;
v___y_1849_ = v___x_1858_;
goto v___jp_1843_;
}
}
}
}
static inline uint8_t l_Cavlc_tile32(uint8_t v_a_1887_, uint8_t v_b_1888_, uint8_t v_c_1889_, uint8_t v_d_1890_, uint8_t v_e_1891_, uint8_t v_f_1892_){
_start:
{
uint8_t v___x_1893_; uint8_t v___y_1895_; 
v___x_1893_ = 1;
if (v_a_1887_ == 0)
{
v___y_1895_ = v___x_1893_;
goto v___jp_1894_;
}
else
{
uint8_t v___x_1916_; 
v___x_1916_ = 0;
v___y_1895_ = v___x_1916_;
goto v___jp_1894_;
}
v___jp_1894_:
{
uint8_t v___x_1896_; uint8_t v___x_1897_; uint8_t v___x_1898_; uint8_t v___x_1899_; uint8_t v___x_1900_; uint8_t v___x_1901_; uint8_t v___x_1902_; uint8_t v___x_1903_; uint8_t v___x_1904_; uint8_t v___x_1905_; uint8_t v___x_1906_; uint8_t v___x_1907_; uint8_t v___x_1908_; uint8_t v___x_1909_; uint8_t v___x_1910_; uint8_t v___x_1911_; uint8_t v___x_1912_; uint8_t v___x_1913_; uint8_t v___x_1914_; uint8_t v___x_1915_; 
v___x_1896_ = l_Cavlc_mux(v_b_1888_, v___x_1893_, v___y_1895_);
v___x_1897_ = l_Cavlc_mux(v_b_1888_, v_a_1887_, v___x_1893_);
v___x_1898_ = l_Cavlc_mux(v_c_1889_, v___x_1893_, v___x_1897_);
v___x_1899_ = l_Cavlc_mux(v_d_1890_, v___x_1896_, v___x_1898_);
v___x_1900_ = 0;
v___x_1901_ = l_Cavlc_mux(v_b_1888_, v___y_1895_, v___x_1900_);
v___x_1902_ = l_Cavlc_mux(v_b_1888_, v___x_1893_, v_a_1887_);
v___x_1903_ = l_Cavlc_mux(v_c_1889_, v___x_1901_, v___x_1902_);
v___x_1904_ = l_Cavlc_mux(v_b_1888_, v_a_1887_, v___y_1895_);
v___x_1905_ = l_Cavlc_mux(v_b_1888_, v___y_1895_, v_a_1887_);
v___x_1906_ = l_Cavlc_mux(v_c_1889_, v___x_1904_, v___x_1905_);
v___x_1907_ = l_Cavlc_mux(v_d_1890_, v___x_1903_, v___x_1906_);
v___x_1908_ = l_Cavlc_mux(v_e_1891_, v___x_1899_, v___x_1907_);
v___x_1909_ = l_Cavlc_mux(v_c_1889_, v___x_1896_, v___x_1897_);
v___x_1910_ = l_Cavlc_mux(v_b_1888_, v_a_1887_, v___x_1900_);
v___x_1911_ = l_Cavlc_mux(v_b_1888_, v___x_1900_, v___y_1895_);
v___x_1912_ = l_Cavlc_mux(v_c_1889_, v___x_1910_, v___x_1911_);
v___x_1913_ = l_Cavlc_mux(v_d_1890_, v___x_1909_, v___x_1912_);
v___x_1914_ = l_Cavlc_mux(v_e_1891_, v___x_1913_, v_a_1887_);
v___x_1915_ = l_Cavlc_mux(v_f_1892_, v___x_1908_, v___x_1914_);
return v___x_1915_;
}
}
}
static inline uint8_t l_Cavlc_tile33(uint8_t v_a_1931_, uint8_t v_b_1932_, uint8_t v_c_1933_, uint8_t v_d_1934_, uint8_t v_e_1935_, uint8_t v_f_1936_){
_start:
{
uint8_t v___x_1937_; uint8_t v___y_1939_; 
v___x_1937_ = 0;
if (v_a_1931_ == 0)
{
uint8_t v___x_1963_; 
v___x_1963_ = 1;
v___y_1939_ = v___x_1963_;
goto v___jp_1938_;
}
else
{
v___y_1939_ = v___x_1937_;
goto v___jp_1938_;
}
v___jp_1938_:
{
uint8_t v___x_1940_; uint8_t v___x_1941_; uint8_t v___x_1942_; uint8_t v___x_1943_; uint8_t v___x_1944_; uint8_t v___x_1945_; uint8_t v___x_1946_; uint8_t v___x_1947_; uint8_t v___x_1948_; uint8_t v___x_1949_; uint8_t v___x_1950_; uint8_t v___x_1951_; uint8_t v___x_1952_; uint8_t v___x_1953_; uint8_t v___x_1954_; uint8_t v___x_1955_; uint8_t v___x_1956_; uint8_t v___x_1957_; uint8_t v___x_1958_; uint8_t v___x_1959_; uint8_t v___x_1960_; uint8_t v___x_1961_; uint8_t v___x_1962_; 
v___x_1940_ = l_Cavlc_mux(v_b_1932_, v___x_1937_, v___y_1939_);
v___x_1941_ = l_Cavlc_mux(v_b_1932_, v___x_1937_, v_a_1931_);
v___x_1942_ = l_Cavlc_mux(v_b_1932_, v___y_1939_, v_a_1931_);
v___x_1943_ = l_Cavlc_mux(v_c_1933_, v___x_1941_, v___x_1942_);
v___x_1944_ = l_Cavlc_mux(v_d_1934_, v___x_1940_, v___x_1943_);
v___x_1945_ = l_Cavlc_mux(v_c_1933_, v___x_1942_, v___x_1941_);
v___x_1946_ = 1;
v___x_1947_ = l_Cavlc_mux(v_b_1932_, v___x_1946_, v___y_1939_);
v___x_1948_ = l_Cavlc_mux(v_c_1933_, v___y_1939_, v___x_1947_);
v___x_1949_ = l_Cavlc_mux(v_d_1934_, v___x_1945_, v___x_1948_);
v___x_1950_ = l_Cavlc_mux(v_e_1935_, v___x_1944_, v___x_1949_);
v___x_1951_ = l_Cavlc_mux(v_b_1932_, v___y_1939_, v___x_1937_);
v___x_1952_ = l_Cavlc_mux(v_c_1933_, v___x_1946_, v___x_1951_);
v___x_1953_ = l_Cavlc_mux(v_b_1932_, v_a_1931_, v___x_1946_);
v___x_1954_ = l_Cavlc_mux(v_b_1932_, v___x_1946_, v_a_1931_);
v___x_1955_ = l_Cavlc_mux(v_c_1933_, v___x_1953_, v___x_1954_);
v___x_1956_ = l_Cavlc_mux(v_d_1934_, v___x_1952_, v___x_1955_);
v___x_1957_ = l_Cavlc_mux(v_b_1932_, v___y_1939_, v___x_1946_);
v___x_1958_ = l_Cavlc_mux(v_c_1933_, v___x_1957_, v___x_1940_);
v___x_1959_ = l_Cavlc_mux(v_c_1933_, v___x_1951_, v___x_1940_);
v___x_1960_ = l_Cavlc_mux(v_d_1934_, v___x_1958_, v___x_1959_);
v___x_1961_ = l_Cavlc_mux(v_e_1935_, v___x_1956_, v___x_1960_);
v___x_1962_ = l_Cavlc_mux(v_f_1936_, v___x_1950_, v___x_1961_);
return v___x_1962_;
}
}
}
static inline uint8_t l_Cavlc_tile34(uint8_t v_a_1978_, uint8_t v_b_1979_, uint8_t v_c_1980_, uint8_t v_d_1981_, uint8_t v_e_1982_, uint8_t v_f_1983_){
_start:
{
uint8_t v___x_1984_; uint8_t v___y_1986_; uint8_t v___y_1987_; uint8_t v___y_1988_; uint8_t v___x_1995_; uint8_t v___y_1997_; 
v___x_1984_ = 0;
v___x_1995_ = l_Cavlc_mux(v_b_1979_, v___x_1984_, v_a_1978_);
if (v_a_1978_ == 0)
{
uint8_t v___x_2009_; 
v___x_2009_ = 1;
v___y_1997_ = v___x_2009_;
goto v___jp_1996_;
}
else
{
v___y_1997_ = v___x_1984_;
goto v___jp_1996_;
}
v___jp_1985_:
{
uint8_t v___x_1989_; uint8_t v___x_1990_; uint8_t v___x_1991_; uint8_t v___x_1992_; uint8_t v___x_1993_; uint8_t v___x_1994_; 
v___x_1989_ = l_Cavlc_mux(v_c_1980_, v_b_1979_, v___y_1988_);
v___x_1990_ = l_Cavlc_mux(v_c_1980_, v_b_1979_, v___y_1986_);
v___x_1991_ = l_Cavlc_mux(v_d_1981_, v___x_1989_, v___x_1990_);
v___x_1992_ = l_Cavlc_mux(v_c_1980_, v___x_1984_, v___y_1986_);
v___x_1993_ = l_Cavlc_mux(v_e_1982_, v___x_1991_, v___x_1992_);
v___x_1994_ = l_Cavlc_mux(v_f_1983_, v___y_1987_, v___x_1993_);
return v___x_1994_;
}
v___jp_1996_:
{
uint8_t v___x_1998_; uint8_t v___x_1999_; uint8_t v___x_2000_; uint8_t v___x_2001_; uint8_t v___x_2002_; uint8_t v___x_2003_; uint8_t v___x_2004_; uint8_t v___x_2005_; uint8_t v___x_2006_; uint8_t v___x_2007_; uint8_t v___x_2008_; 
v___x_1998_ = l_Cavlc_mux(v_b_1979_, v___x_1984_, v___y_1997_);
v___x_1999_ = l_Cavlc_mux(v_c_1980_, v___x_1995_, v___x_1998_);
v___x_2000_ = 1;
v___x_2001_ = l_Cavlc_mux(v_d_1981_, v___x_1999_, v___x_2000_);
v___x_2002_ = l_Cavlc_mux(v_b_1979_, v___y_1997_, v_a_1978_);
v___x_2003_ = l_Cavlc_mux(v_c_1980_, v___x_1998_, v___x_2002_);
v___x_2004_ = l_Cavlc_mux(v_b_1979_, v_a_1978_, v___x_2000_);
v___x_2005_ = l_Cavlc_mux(v_b_1979_, v___x_2000_, v_a_1978_);
v___x_2006_ = l_Cavlc_mux(v_c_1980_, v___x_2004_, v___x_2005_);
v___x_2007_ = l_Cavlc_mux(v_d_1981_, v___x_2003_, v___x_2006_);
v___x_2008_ = l_Cavlc_mux(v_e_1982_, v___x_2001_, v___x_2007_);
if (v_b_1979_ == 0)
{
v___y_1986_ = v___x_2005_;
v___y_1987_ = v___x_2008_;
v___y_1988_ = v___x_2000_;
goto v___jp_1985_;
}
else
{
v___y_1986_ = v___x_2005_;
v___y_1987_ = v___x_2008_;
v___y_1988_ = v___x_1984_;
goto v___jp_1985_;
}
}
}
}
static uint8_t l_Cavlc_tile35(uint8_t v_a_2024_, uint8_t v_b_2025_, uint8_t v_c_2026_, uint8_t v_d_2027_, uint8_t v_e_2028_, uint8_t v_f_2029_){
_start:
{
uint8_t v___y_2031_; uint8_t v___y_2032_; uint8_t v___y_2033_; uint8_t v___y_2034_; uint8_t v___y_2035_; uint8_t v___y_2036_; uint8_t v___y_2048_; 
if (v_a_2024_ == 0)
{
uint8_t v___x_2061_; 
v___x_2061_ = 1;
v___y_2048_ = v___x_2061_;
goto v___jp_2047_;
}
else
{
uint8_t v___x_2062_; 
v___x_2062_ = 0;
v___y_2048_ = v___x_2062_;
goto v___jp_2047_;
}
v___jp_2030_:
{
uint8_t v___x_2037_; uint8_t v___x_2038_; uint8_t v___x_2039_; uint8_t v___x_2040_; uint8_t v___x_2041_; uint8_t v___x_2042_; uint8_t v___x_2043_; uint8_t v___x_2044_; uint8_t v___x_2045_; uint8_t v___x_2046_; 
v___x_2037_ = l_Cavlc_mux(v_c_2026_, v___y_2032_, v___y_2036_);
v___x_2038_ = l_Cavlc_mux(v_b_2025_, v___y_2035_, v_a_2024_);
v___x_2039_ = l_Cavlc_mux(v_c_2026_, v___y_2035_, v___x_2038_);
v___x_2040_ = l_Cavlc_mux(v_d_2027_, v___x_2037_, v___x_2039_);
v___x_2041_ = l_Cavlc_mux(v_c_2026_, v___y_2031_, v_b_2025_);
v___x_2042_ = l_Cavlc_mux(v_b_2025_, v___y_2032_, v___y_2033_);
v___x_2043_ = l_Cavlc_mux(v_c_2026_, v___x_2042_, v___x_2038_);
v___x_2044_ = l_Cavlc_mux(v_d_2027_, v___x_2041_, v___x_2043_);
v___x_2045_ = l_Cavlc_mux(v_e_2028_, v___x_2040_, v___x_2044_);
v___x_2046_ = l_Cavlc_mux(v_f_2029_, v___y_2034_, v___x_2045_);
return v___x_2046_;
}
v___jp_2047_:
{
uint8_t v___x_2049_; uint8_t v___x_2050_; uint8_t v___x_2051_; uint8_t v___x_2052_; uint8_t v___x_2053_; uint8_t v___x_2054_; uint8_t v___x_2055_; uint8_t v___x_2056_; uint8_t v___x_2057_; uint8_t v___x_2058_; uint8_t v___x_2059_; uint8_t v___x_2060_; 
v___x_2049_ = 0;
v___x_2050_ = l_Cavlc_mux(v_b_2025_, v___x_2049_, v_a_2024_);
v___x_2051_ = l_Cavlc_mux(v_c_2026_, v___y_2048_, v___x_2050_);
v___x_2052_ = 1;
v___x_2053_ = l_Cavlc_mux(v_d_2027_, v___x_2051_, v___x_2052_);
v___x_2054_ = l_Cavlc_mux(v_b_2025_, v___y_2048_, v___x_2049_);
v___x_2055_ = l_Cavlc_mux(v_c_2026_, v___x_2050_, v___x_2054_);
v___x_2056_ = l_Cavlc_mux(v_b_2025_, v___y_2048_, v___x_2052_);
v___x_2057_ = l_Cavlc_mux(v_b_2025_, v___x_2052_, v___y_2048_);
v___x_2058_ = l_Cavlc_mux(v_c_2026_, v___x_2056_, v___x_2057_);
v___x_2059_ = l_Cavlc_mux(v_d_2027_, v___x_2055_, v___x_2058_);
v___x_2060_ = l_Cavlc_mux(v_e_2028_, v___x_2053_, v___x_2059_);
if (v_b_2025_ == 0)
{
v___y_2031_ = v___x_2050_;
v___y_2032_ = v___x_2049_;
v___y_2033_ = v___y_2048_;
v___y_2034_ = v___x_2060_;
v___y_2035_ = v___x_2052_;
v___y_2036_ = v___x_2052_;
goto v___jp_2030_;
}
else
{
v___y_2031_ = v___x_2050_;
v___y_2032_ = v___x_2049_;
v___y_2033_ = v___y_2048_;
v___y_2034_ = v___x_2060_;
v___y_2035_ = v___x_2052_;
v___y_2036_ = v___x_2049_;
goto v___jp_2030_;
}
}
}
}
static inline uint8_t l_Cavlc_tile36(uint8_t v_a_2077_, uint8_t v_b_2078_, uint8_t v_c_2079_, uint8_t v_d_2080_, uint8_t v_e_2081_, uint8_t v_f_2082_){
_start:
{
uint8_t v___x_2083_; uint8_t v___x_2084_; uint8_t v___x_2085_; uint8_t v___x_2086_; uint8_t v___x_2087_; uint8_t v___x_2088_; uint8_t v___x_2089_; uint8_t v___y_2091_; 
v___x_2083_ = 1;
v___x_2084_ = 0;
v___x_2085_ = l_Cavlc_mux(v_b_2078_, v___x_2084_, v_a_2077_);
v___x_2086_ = l_Cavlc_mux(v_c_2079_, v___x_2083_, v___x_2085_);
v___x_2087_ = l_Cavlc_mux(v_b_2078_, v_a_2077_, v___x_2083_);
v___x_2088_ = l_Cavlc_mux(v_c_2079_, v___x_2087_, v_a_2077_);
v___x_2089_ = l_Cavlc_mux(v_d_2080_, v___x_2086_, v___x_2088_);
if (v_a_2077_ == 0)
{
v___y_2091_ = v___x_2083_;
goto v___jp_2090_;
}
else
{
v___y_2091_ = v___x_2084_;
goto v___jp_2090_;
}
v___jp_2090_:
{
uint8_t v___x_2092_; uint8_t v___x_2093_; uint8_t v___x_2094_; uint8_t v___x_2095_; uint8_t v___x_2096_; uint8_t v___x_2097_; uint8_t v___x_2098_; uint8_t v___x_2099_; uint8_t v___x_2100_; uint8_t v___x_2101_; uint8_t v___x_2102_; uint8_t v___x_2103_; uint8_t v___x_2104_; uint8_t v___x_2105_; uint8_t v___x_2106_; 
v___x_2092_ = l_Cavlc_mux(v_b_2078_, v___y_2091_, v___x_2083_);
v___x_2093_ = l_Cavlc_mux(v_c_2079_, v___x_2087_, v___x_2092_);
v___x_2094_ = l_Cavlc_mux(v_c_2079_, v___y_2091_, v_b_2078_);
v___x_2095_ = l_Cavlc_mux(v_d_2080_, v___x_2093_, v___x_2094_);
v___x_2096_ = l_Cavlc_mux(v_e_2081_, v___x_2089_, v___x_2095_);
v___x_2097_ = l_Cavlc_mux(v_b_2078_, v___y_2091_, v_a_2077_);
v___x_2098_ = l_Cavlc_mux(v_b_2078_, v___x_2083_, v_a_2077_);
v___x_2099_ = l_Cavlc_mux(v_c_2079_, v___x_2097_, v___x_2098_);
v___x_2100_ = l_Cavlc_mux(v_c_2079_, v___x_2092_, v___x_2098_);
v___x_2101_ = l_Cavlc_mux(v_d_2080_, v___x_2099_, v___x_2100_);
v___x_2102_ = l_Cavlc_mux(v_c_2079_, v_b_2078_, v___x_2098_);
v___x_2103_ = l_Cavlc_mux(v_c_2079_, v___x_2085_, v___x_2098_);
v___x_2104_ = l_Cavlc_mux(v_d_2080_, v___x_2102_, v___x_2103_);
v___x_2105_ = l_Cavlc_mux(v_e_2081_, v___x_2101_, v___x_2104_);
v___x_2106_ = l_Cavlc_mux(v_f_2082_, v___x_2096_, v___x_2105_);
return v___x_2106_;
}
}
}
static inline uint8_t l_Cavlc_tile37(uint8_t v_a_2121_, uint8_t v_b_2122_, uint8_t v_c_2123_, uint8_t v_d_2124_, uint8_t v_e_2125_, uint8_t v_f_2126_){
_start:
{
uint8_t v___x_2127_; uint8_t v___x_2128_; uint8_t v___x_2129_; uint8_t v___x_2130_; uint8_t v___y_2132_; 
v___x_2127_ = 1;
v___x_2128_ = l_Cavlc_mux(v_d_2124_, v_c_2123_, v___x_2127_);
v___x_2129_ = 0;
v___x_2130_ = l_Cavlc_mux(v_e_2125_, v___x_2128_, v___x_2129_);
if (v_a_2121_ == 0)
{
v___y_2132_ = v___x_2127_;
goto v___jp_2131_;
}
else
{
v___y_2132_ = v___x_2129_;
goto v___jp_2131_;
}
v___jp_2131_:
{
uint8_t v___x_2133_; uint8_t v___x_2134_; uint8_t v___x_2135_; uint8_t v___x_2136_; uint8_t v___x_2137_; 
v___x_2133_ = l_Cavlc_mux(v_b_2122_, v___y_2132_, v___x_2129_);
v___x_2134_ = l_Cavlc_mux(v_c_2123_, v___x_2133_, v___x_2129_);
v___x_2135_ = l_Cavlc_mux(v_d_2124_, v___x_2134_, v___x_2129_);
v___x_2136_ = l_Cavlc_mux(v_e_2125_, v___x_2135_, v___x_2129_);
v___x_2137_ = l_Cavlc_mux(v_f_2126_, v___x_2130_, v___x_2136_);
return v___x_2137_;
}
}
}
static uint8_t l_Cavlc_tile38(uint8_t v_a_2152_, uint8_t v_b_2153_, uint8_t v_c_2154_, uint8_t v_d_2155_, uint8_t v_e_2156_, uint8_t v_f_2157_){
_start:
{
uint8_t v___x_2158_; uint8_t v___y_2160_; uint8_t v___y_2161_; uint8_t v___y_2162_; uint8_t v___y_2163_; uint8_t v___x_2169_; uint8_t v___y_2171_; 
v___x_2158_ = 1;
v___x_2169_ = l_Cavlc_mux(v_b_2153_, v_a_2152_, v___x_2158_);
if (v_a_2152_ == 0)
{
v___y_2171_ = v___x_2158_;
goto v___jp_2170_;
}
else
{
uint8_t v___x_2187_; 
v___x_2187_ = 0;
v___y_2171_ = v___x_2187_;
goto v___jp_2170_;
}
v___jp_2159_:
{
uint8_t v___x_2164_; uint8_t v___x_2165_; uint8_t v___x_2166_; uint8_t v___x_2167_; uint8_t v___x_2168_; 
v___x_2164_ = l_Cavlc_mux(v_b_2153_, v___x_2158_, v_a_2152_);
v___x_2165_ = l_Cavlc_mux(v_c_2154_, v___y_2163_, v___x_2164_);
v___x_2166_ = l_Cavlc_mux(v_d_2155_, v___y_2162_, v___x_2165_);
v___x_2167_ = l_Cavlc_mux(v_e_2156_, v___y_2160_, v___x_2166_);
v___x_2168_ = l_Cavlc_mux(v_f_2157_, v___y_2161_, v___x_2167_);
return v___x_2168_;
}
v___jp_2170_:
{
uint8_t v___x_2172_; uint8_t v___x_2173_; uint8_t v___x_2174_; uint8_t v___x_2175_; uint8_t v___x_2176_; uint8_t v___x_2177_; uint8_t v___x_2178_; uint8_t v___x_2179_; uint8_t v___x_2180_; uint8_t v___x_2181_; uint8_t v___x_2182_; uint8_t v___x_2183_; uint8_t v___x_2184_; uint8_t v___x_2185_; uint8_t v___x_2186_; 
v___x_2172_ = l_Cavlc_mux(v_b_2153_, v_a_2152_, v___y_2171_);
v___x_2173_ = 0;
v___x_2174_ = l_Cavlc_mux(v_b_2153_, v_a_2152_, v___x_2173_);
v___x_2175_ = l_Cavlc_mux(v_c_2154_, v___x_2172_, v___x_2174_);
v___x_2176_ = l_Cavlc_mux(v_d_2155_, v___x_2169_, v___x_2175_);
v___x_2177_ = l_Cavlc_mux(v_b_2153_, v___y_2171_, v___x_2158_);
v___x_2178_ = l_Cavlc_mux(v_c_2154_, v___y_2171_, v___x_2177_);
v___x_2179_ = l_Cavlc_mux(v_b_2153_, v___y_2171_, v_a_2152_);
v___x_2180_ = l_Cavlc_mux(v_c_2154_, v___x_2179_, v___x_2177_);
v___x_2181_ = l_Cavlc_mux(v_d_2155_, v___x_2178_, v___x_2180_);
v___x_2182_ = l_Cavlc_mux(v_e_2156_, v___x_2176_, v___x_2181_);
v___x_2183_ = l_Cavlc_mux(v_c_2154_, v___y_2171_, v_b_2153_);
v___x_2184_ = l_Cavlc_mux(v_c_2154_, v___x_2173_, v___x_2174_);
v___x_2185_ = l_Cavlc_mux(v_d_2155_, v___x_2183_, v___x_2184_);
v___x_2186_ = l_Cavlc_mux(v_c_2154_, v___x_2173_, v___x_2172_);
if (v_b_2153_ == 0)
{
v___y_2160_ = v___x_2185_;
v___y_2161_ = v___x_2182_;
v___y_2162_ = v___x_2186_;
v___y_2163_ = v___x_2158_;
goto v___jp_2159_;
}
else
{
v___y_2160_ = v___x_2185_;
v___y_2161_ = v___x_2182_;
v___y_2162_ = v___x_2186_;
v___y_2163_ = v___x_2173_;
goto v___jp_2159_;
}
}
}
}
static uint8_t l_Cavlc_tile39(uint8_t v_a_2202_, uint8_t v_b_2203_, uint8_t v_c_2204_, uint8_t v_d_2205_, uint8_t v_e_2206_, uint8_t v_f_2207_){
_start:
{
uint8_t v___y_2209_; uint8_t v___y_2210_; uint8_t v___y_2211_; uint8_t v___y_2212_; uint8_t v___y_2213_; uint8_t v___y_2214_; uint8_t v___y_2228_; 
if (v_a_2202_ == 0)
{
uint8_t v___x_2237_; 
v___x_2237_ = 1;
v___y_2228_ = v___x_2237_;
goto v___jp_2227_;
}
else
{
uint8_t v___x_2238_; 
v___x_2238_ = 0;
v___y_2228_ = v___x_2238_;
goto v___jp_2227_;
}
v___jp_2208_:
{
uint8_t v___x_2215_; uint8_t v___x_2216_; uint8_t v___x_2217_; uint8_t v___x_2218_; uint8_t v___x_2219_; uint8_t v___x_2220_; uint8_t v___x_2221_; uint8_t v___x_2222_; uint8_t v___x_2223_; uint8_t v___x_2224_; uint8_t v___x_2225_; uint8_t v___x_2226_; 
v___x_2215_ = l_Cavlc_mux(v_c_2204_, v___y_2214_, v___y_2210_);
v___x_2216_ = l_Cavlc_mux(v_d_2205_, v___y_2213_, v___x_2215_);
v___x_2217_ = l_Cavlc_mux(v_e_2206_, v___y_2211_, v___x_2216_);
v___x_2218_ = l_Cavlc_mux(v_b_2203_, v_a_2202_, v___y_2210_);
v___x_2219_ = l_Cavlc_mux(v_c_2204_, v___x_2218_, v___y_2212_);
v___x_2220_ = l_Cavlc_mux(v_c_2204_, v_a_2202_, v___y_2209_);
v___x_2221_ = l_Cavlc_mux(v_d_2205_, v___x_2219_, v___x_2220_);
v___x_2222_ = l_Cavlc_mux(v_b_2203_, v___y_2209_, v___y_2210_);
v___x_2223_ = l_Cavlc_mux(v_c_2204_, v_a_2202_, v___x_2222_);
v___x_2224_ = l_Cavlc_mux(v_d_2205_, v___y_2209_, v___x_2223_);
v___x_2225_ = l_Cavlc_mux(v_e_2206_, v___x_2221_, v___x_2224_);
v___x_2226_ = l_Cavlc_mux(v_f_2207_, v___x_2217_, v___x_2225_);
return v___x_2226_;
}
v___jp_2227_:
{
uint8_t v___x_2229_; uint8_t v___x_2230_; uint8_t v___x_2231_; uint8_t v___x_2232_; uint8_t v___x_2233_; uint8_t v___x_2234_; uint8_t v___x_2235_; uint8_t v___x_2236_; 
v___x_2229_ = l_Cavlc_mux(v_b_2203_, v___y_2228_, v_a_2202_);
v___x_2230_ = l_Cavlc_mux(v_c_2204_, v___x_2229_, v___y_2228_);
v___x_2231_ = 1;
v___x_2232_ = 0;
v___x_2233_ = l_Cavlc_mux(v_b_2203_, v___x_2232_, v___y_2228_);
v___x_2234_ = l_Cavlc_mux(v_c_2204_, v___x_2231_, v___x_2233_);
v___x_2235_ = l_Cavlc_mux(v_d_2205_, v___x_2230_, v___x_2234_);
v___x_2236_ = l_Cavlc_mux(v_c_2204_, v___x_2229_, v_b_2203_);
if (v_b_2203_ == 0)
{
v___y_2209_ = v___y_2228_;
v___y_2210_ = v___x_2231_;
v___y_2211_ = v___x_2235_;
v___y_2212_ = v___x_2232_;
v___y_2213_ = v___x_2236_;
v___y_2214_ = v___x_2231_;
goto v___jp_2208_;
}
else
{
v___y_2209_ = v___y_2228_;
v___y_2210_ = v___x_2231_;
v___y_2211_ = v___x_2235_;
v___y_2212_ = v___x_2232_;
v___y_2213_ = v___x_2236_;
v___y_2214_ = v___x_2232_;
goto v___jp_2208_;
}
}
}
}
static inline uint8_t l_Cavlc_tile40(uint8_t v_a_2253_, uint8_t v_b_2254_, uint8_t v_c_2255_, uint8_t v_d_2256_, uint8_t v_e_2257_, uint8_t v_f_2258_){
_start:
{
uint8_t v___x_2259_; uint8_t v___y_2261_; 
v___x_2259_ = 0;
if (v_a_2253_ == 0)
{
uint8_t v___x_2274_; 
v___x_2274_ = 1;
v___y_2261_ = v___x_2274_;
goto v___jp_2260_;
}
else
{
v___y_2261_ = v___x_2259_;
goto v___jp_2260_;
}
v___jp_2260_:
{
uint8_t v___x_2262_; uint8_t v___x_2263_; uint8_t v___x_2264_; uint8_t v___x_2265_; uint8_t v___x_2266_; uint8_t v___x_2267_; uint8_t v___x_2268_; uint8_t v___x_2269_; uint8_t v___x_2270_; uint8_t v___x_2271_; uint8_t v___x_2272_; uint8_t v___x_2273_; 
v___x_2262_ = l_Cavlc_mux(v_b_2254_, v___y_2261_, v___x_2259_);
v___x_2263_ = l_Cavlc_mux(v_c_2255_, v___x_2259_, v___x_2262_);
v___x_2264_ = l_Cavlc_mux(v_d_2256_, v___x_2263_, v___x_2259_);
v___x_2265_ = l_Cavlc_mux(v_e_2257_, v___x_2259_, v___x_2264_);
v___x_2266_ = l_Cavlc_mux(v_c_2255_, v___x_2259_, v_b_2254_);
v___x_2267_ = l_Cavlc_mux(v_b_2254_, v_a_2253_, v___x_2259_);
v___x_2268_ = l_Cavlc_mux(v_c_2255_, v___x_2259_, v___x_2267_);
v___x_2269_ = l_Cavlc_mux(v_d_2256_, v___x_2266_, v___x_2268_);
v___x_2270_ = l_Cavlc_mux(v_b_2254_, v___x_2259_, v___y_2261_);
v___x_2271_ = l_Cavlc_mux(v_c_2255_, v___x_2259_, v___x_2270_);
v___x_2272_ = l_Cavlc_mux(v_e_2257_, v___x_2269_, v___x_2271_);
v___x_2273_ = l_Cavlc_mux(v_f_2258_, v___x_2265_, v___x_2272_);
return v___x_2273_;
}
}
}
static inline uint8_t l_Cavlc_tile41(uint8_t v_a_2289_, uint8_t v_b_2290_, uint8_t v_c_2291_, uint8_t v_d_2292_, uint8_t v_e_2293_, uint8_t v_f_2294_){
_start:
{
uint8_t v___x_2295_; uint8_t v___x_2296_; uint8_t v___y_2298_; 
v___x_2295_ = 0;
v___x_2296_ = l_Cavlc_mux(v_b_2290_, v___x_2295_, v_a_2289_);
if (v_a_2289_ == 0)
{
uint8_t v___x_2321_; 
v___x_2321_ = 1;
v___y_2298_ = v___x_2321_;
goto v___jp_2297_;
}
else
{
v___y_2298_ = v___x_2295_;
goto v___jp_2297_;
}
v___jp_2297_:
{
uint8_t v___x_2299_; uint8_t v___x_2300_; uint8_t v___x_2301_; uint8_t v___x_2302_; uint8_t v___x_2303_; uint8_t v___x_2304_; uint8_t v___x_2305_; uint8_t v___x_2306_; uint8_t v___x_2307_; uint8_t v___x_2308_; uint8_t v___x_2309_; uint8_t v___x_2310_; uint8_t v___x_2311_; uint8_t v___x_2312_; uint8_t v___x_2313_; uint8_t v___x_2314_; uint8_t v___x_2315_; uint8_t v___x_2316_; uint8_t v___x_2317_; uint8_t v___x_2318_; uint8_t v___x_2319_; uint8_t v___x_2320_; 
v___x_2299_ = 1;
v___x_2300_ = l_Cavlc_mux(v_b_2290_, v___y_2298_, v___x_2299_);
v___x_2301_ = l_Cavlc_mux(v_c_2291_, v___x_2296_, v___x_2300_);
v___x_2302_ = l_Cavlc_mux(v_b_2290_, v___y_2298_, v_a_2289_);
v___x_2303_ = l_Cavlc_mux(v_c_2291_, v___x_2302_, v_b_2290_);
v___x_2304_ = l_Cavlc_mux(v_d_2292_, v___x_2301_, v___x_2303_);
v___x_2305_ = l_Cavlc_mux(v_b_2290_, v___y_2298_, v___x_2295_);
v___x_2306_ = l_Cavlc_mux(v_c_2291_, v___x_2295_, v___x_2305_);
v___x_2307_ = l_Cavlc_mux(v_c_2291_, v___x_2305_, v___x_2295_);
v___x_2308_ = l_Cavlc_mux(v_d_2292_, v___x_2306_, v___x_2307_);
v___x_2309_ = l_Cavlc_mux(v_e_2293_, v___x_2304_, v___x_2308_);
v___x_2310_ = l_Cavlc_mux(v_b_2290_, v_a_2289_, v___x_2299_);
v___x_2311_ = l_Cavlc_mux(v_b_2290_, v___x_2299_, v_a_2289_);
v___x_2312_ = l_Cavlc_mux(v_c_2291_, v___x_2310_, v___x_2311_);
v___x_2313_ = l_Cavlc_mux(v_c_2291_, v___x_2302_, v___x_2310_);
v___x_2314_ = l_Cavlc_mux(v_d_2292_, v___x_2312_, v___x_2313_);
v___x_2315_ = l_Cavlc_mux(v_c_2291_, v___x_2295_, v___y_2298_);
v___x_2316_ = l_Cavlc_mux(v_b_2290_, v___x_2295_, v___y_2298_);
v___x_2317_ = l_Cavlc_mux(v_c_2291_, v___x_2305_, v___x_2316_);
v___x_2318_ = l_Cavlc_mux(v_d_2292_, v___x_2315_, v___x_2317_);
v___x_2319_ = l_Cavlc_mux(v_e_2293_, v___x_2314_, v___x_2318_);
v___x_2320_ = l_Cavlc_mux(v_f_2294_, v___x_2309_, v___x_2319_);
return v___x_2320_;
}
}
}
static uint8_t l_Cavlc_tile42(uint8_t v_a_2336_, uint8_t v_b_2337_, uint8_t v_c_2338_, uint8_t v_d_2339_, uint8_t v_e_2340_, uint8_t v_f_2341_){
_start:
{
uint8_t v___y_2343_; uint8_t v___y_2344_; uint8_t v___y_2345_; uint8_t v___y_2346_; uint8_t v___y_2347_; uint8_t v___y_2348_; uint8_t v___y_2367_; 
if (v_a_2336_ == 0)
{
uint8_t v___x_2376_; 
v___x_2376_ = 1;
v___y_2367_ = v___x_2376_;
goto v___jp_2366_;
}
else
{
uint8_t v___x_2377_; 
v___x_2377_ = 0;
v___y_2367_ = v___x_2377_;
goto v___jp_2366_;
}
v___jp_2342_:
{
uint8_t v___x_2349_; uint8_t v___x_2350_; uint8_t v___x_2351_; uint8_t v___x_2352_; uint8_t v___x_2353_; uint8_t v___x_2354_; uint8_t v___x_2355_; uint8_t v___x_2356_; uint8_t v___x_2357_; uint8_t v___x_2358_; uint8_t v___x_2359_; uint8_t v___x_2360_; uint8_t v___x_2361_; uint8_t v___x_2362_; uint8_t v___x_2363_; uint8_t v___x_2364_; uint8_t v___x_2365_; 
v___x_2349_ = l_Cavlc_mux(v_c_2338_, v___y_2346_, v___y_2348_);
v___x_2350_ = l_Cavlc_mux(v_b_2337_, v_a_2336_, v___y_2347_);
v___x_2351_ = l_Cavlc_mux(v_c_2338_, v___y_2345_, v___x_2350_);
v___x_2352_ = l_Cavlc_mux(v_d_2339_, v___x_2349_, v___x_2351_);
v___x_2353_ = l_Cavlc_mux(v_e_2340_, v___y_2344_, v___x_2352_);
v___x_2354_ = l_Cavlc_mux(v_b_2337_, v___y_2345_, v___y_2347_);
v___x_2355_ = l_Cavlc_mux(v_c_2338_, v___y_2343_, v___x_2354_);
v___x_2356_ = l_Cavlc_mux(v_b_2337_, v___y_2343_, v_a_2336_);
v___x_2357_ = l_Cavlc_mux(v_c_2338_, v___x_2356_, v___y_2347_);
v___x_2358_ = l_Cavlc_mux(v_d_2339_, v___x_2355_, v___x_2357_);
v___x_2359_ = l_Cavlc_mux(v_b_2337_, v___y_2347_, v___y_2345_);
v___x_2360_ = l_Cavlc_mux(v_c_2338_, v___y_2345_, v___x_2359_);
v___x_2361_ = l_Cavlc_mux(v_b_2337_, v___y_2347_, v_a_2336_);
v___x_2362_ = l_Cavlc_mux(v_c_2338_, v_b_2337_, v___x_2361_);
v___x_2363_ = l_Cavlc_mux(v_d_2339_, v___x_2360_, v___x_2362_);
v___x_2364_ = l_Cavlc_mux(v_e_2340_, v___x_2358_, v___x_2363_);
v___x_2365_ = l_Cavlc_mux(v_f_2341_, v___x_2353_, v___x_2364_);
return v___x_2365_;
}
v___jp_2366_:
{
uint8_t v___x_2368_; uint8_t v___x_2369_; uint8_t v___x_2370_; uint8_t v___x_2371_; uint8_t v___x_2372_; uint8_t v___x_2373_; uint8_t v___x_2374_; uint8_t v___x_2375_; 
v___x_2368_ = 1;
v___x_2369_ = l_Cavlc_mux(v_b_2337_, v___y_2367_, v___x_2368_);
v___x_2370_ = l_Cavlc_mux(v_b_2337_, v_a_2336_, v___y_2367_);
v___x_2371_ = l_Cavlc_mux(v_c_2338_, v___x_2369_, v___x_2370_);
v___x_2372_ = 0;
v___x_2373_ = l_Cavlc_mux(v_c_2338_, v___x_2370_, v___x_2372_);
v___x_2374_ = l_Cavlc_mux(v_d_2339_, v___x_2371_, v___x_2373_);
v___x_2375_ = l_Cavlc_mux(v_b_2337_, v___y_2367_, v_a_2336_);
if (v_b_2337_ == 0)
{
v___y_2343_ = v___x_2368_;
v___y_2344_ = v___x_2374_;
v___y_2345_ = v___y_2367_;
v___y_2346_ = v___x_2375_;
v___y_2347_ = v___x_2372_;
v___y_2348_ = v___x_2368_;
goto v___jp_2342_;
}
else
{
v___y_2343_ = v___x_2368_;
v___y_2344_ = v___x_2374_;
v___y_2345_ = v___y_2367_;
v___y_2346_ = v___x_2375_;
v___y_2347_ = v___x_2372_;
v___y_2348_ = v___x_2372_;
goto v___jp_2342_;
}
}
}
}
static uint8_t l_Cavlc_tile43(uint8_t v_a_2392_, uint8_t v_b_2393_, uint8_t v_c_2394_, uint8_t v_d_2395_, uint8_t v_e_2396_, uint8_t v_f_2397_){
_start:
{
uint8_t v___y_2399_; uint8_t v___y_2400_; uint8_t v___y_2401_; uint8_t v___y_2402_; uint8_t v___y_2403_; uint8_t v___y_2404_; uint8_t v___y_2405_; uint8_t v___y_2415_; 
if (v_a_2392_ == 0)
{
uint8_t v___x_2432_; 
v___x_2432_ = 1;
v___y_2415_ = v___x_2432_;
goto v___jp_2414_;
}
else
{
uint8_t v___x_2433_; 
v___x_2433_ = 0;
v___y_2415_ = v___x_2433_;
goto v___jp_2414_;
}
v___jp_2398_:
{
uint8_t v___x_2406_; uint8_t v___x_2407_; uint8_t v___x_2408_; uint8_t v___x_2409_; uint8_t v___x_2410_; uint8_t v___x_2411_; uint8_t v___x_2412_; uint8_t v___x_2413_; 
v___x_2406_ = l_Cavlc_mux(v_c_2394_, v___y_2403_, v___y_2405_);
v___x_2407_ = l_Cavlc_mux(v_d_2395_, v___y_2400_, v___x_2406_);
v___x_2408_ = l_Cavlc_mux(v_c_2394_, v_a_2392_, v___y_2402_);
v___x_2409_ = l_Cavlc_mux(v_b_2393_, v___y_2399_, v___y_2403_);
v___x_2410_ = l_Cavlc_mux(v_c_2394_, v___x_2409_, v___y_2404_);
v___x_2411_ = l_Cavlc_mux(v_d_2395_, v___x_2408_, v___x_2410_);
v___x_2412_ = l_Cavlc_mux(v_e_2396_, v___x_2407_, v___x_2411_);
v___x_2413_ = l_Cavlc_mux(v_f_2397_, v___y_2401_, v___x_2412_);
return v___x_2413_;
}
v___jp_2414_:
{
uint8_t v___x_2416_; uint8_t v___x_2417_; uint8_t v___x_2418_; uint8_t v___x_2419_; uint8_t v___x_2420_; uint8_t v___x_2421_; uint8_t v___x_2422_; uint8_t v___x_2423_; uint8_t v___x_2424_; uint8_t v___x_2425_; uint8_t v___x_2426_; uint8_t v___x_2427_; uint8_t v___x_2428_; uint8_t v___x_2429_; uint8_t v___x_2430_; uint8_t v___x_2431_; 
v___x_2416_ = 1;
v___x_2417_ = l_Cavlc_mux(v_b_2393_, v___y_2415_, v___x_2416_);
v___x_2418_ = l_Cavlc_mux(v_b_2393_, v_a_2392_, v___x_2416_);
v___x_2419_ = l_Cavlc_mux(v_c_2394_, v___x_2417_, v___x_2418_);
v___x_2420_ = l_Cavlc_mux(v_b_2393_, v___x_2416_, v___y_2415_);
v___x_2421_ = l_Cavlc_mux(v_c_2394_, v___x_2420_, v_b_2393_);
v___x_2422_ = l_Cavlc_mux(v_d_2395_, v___x_2419_, v___x_2421_);
v___x_2423_ = l_Cavlc_mux(v_b_2393_, v_a_2392_, v___y_2415_);
v___x_2424_ = 0;
v___x_2425_ = l_Cavlc_mux(v_b_2393_, v___x_2424_, v_a_2392_);
v___x_2426_ = l_Cavlc_mux(v_c_2394_, v___x_2423_, v___x_2425_);
v___x_2427_ = l_Cavlc_mux(v_c_2394_, v___y_2415_, v___x_2416_);
v___x_2428_ = l_Cavlc_mux(v_d_2395_, v___x_2426_, v___x_2427_);
v___x_2429_ = l_Cavlc_mux(v_e_2396_, v___x_2422_, v___x_2428_);
v___x_2430_ = l_Cavlc_mux(v_b_2393_, v_a_2392_, v___x_2424_);
v___x_2431_ = l_Cavlc_mux(v_c_2394_, v___x_2430_, v___x_2420_);
if (v_b_2393_ == 0)
{
v___y_2399_ = v___y_2415_;
v___y_2400_ = v___x_2431_;
v___y_2401_ = v___x_2429_;
v___y_2402_ = v___x_2416_;
v___y_2403_ = v___x_2424_;
v___y_2404_ = v___x_2425_;
v___y_2405_ = v___x_2416_;
goto v___jp_2398_;
}
else
{
v___y_2399_ = v___y_2415_;
v___y_2400_ = v___x_2431_;
v___y_2401_ = v___x_2429_;
v___y_2402_ = v___x_2416_;
v___y_2403_ = v___x_2424_;
v___y_2404_ = v___x_2425_;
v___y_2405_ = v___x_2424_;
goto v___jp_2398_;
}
}
}
}
static inline uint8_t l_Cavlc_tile44(uint8_t v_a_2448_, uint8_t v_b_2449_, uint8_t v_c_2450_, uint8_t v_d_2451_, uint8_t v_e_2452_, uint8_t v_f_2453_){
_start:
{
uint8_t v___x_2454_; uint8_t v___y_2456_; 
v___x_2454_ = 0;
if (v_a_2448_ == 0)
{
uint8_t v___x_2475_; 
v___x_2475_ = 1;
v___y_2456_ = v___x_2475_;
goto v___jp_2455_;
}
else
{
v___y_2456_ = v___x_2454_;
goto v___jp_2455_;
}
v___jp_2455_:
{
uint8_t v___x_2457_; uint8_t v___x_2458_; uint8_t v___x_2459_; uint8_t v___x_2460_; uint8_t v___x_2461_; uint8_t v___x_2462_; uint8_t v___x_2463_; uint8_t v___x_2464_; uint8_t v___x_2465_; uint8_t v___x_2466_; uint8_t v___x_2467_; uint8_t v___x_2468_; uint8_t v___x_2469_; uint8_t v___x_2470_; uint8_t v___x_2471_; uint8_t v___x_2472_; uint8_t v___x_2473_; uint8_t v___x_2474_; 
v___x_2457_ = l_Cavlc_mux(v_b_2449_, v___y_2456_, v___x_2454_);
v___x_2458_ = l_Cavlc_mux(v_c_2450_, v___x_2454_, v___x_2457_);
v___x_2459_ = l_Cavlc_mux(v_c_2450_, v___x_2454_, v_b_2449_);
v___x_2460_ = l_Cavlc_mux(v_d_2451_, v___x_2458_, v___x_2459_);
v___x_2461_ = l_Cavlc_mux(v_b_2449_, v___x_2454_, v_a_2448_);
v___x_2462_ = l_Cavlc_mux(v_c_2450_, v___x_2454_, v___x_2461_);
v___x_2463_ = l_Cavlc_mux(v_d_2451_, v___x_2454_, v___x_2462_);
v___x_2464_ = l_Cavlc_mux(v_e_2452_, v___x_2460_, v___x_2463_);
v___x_2465_ = 1;
v___x_2466_ = l_Cavlc_mux(v_b_2449_, v_a_2448_, v___x_2465_);
v___x_2467_ = l_Cavlc_mux(v_c_2450_, v___x_2454_, v___x_2466_);
v___x_2468_ = l_Cavlc_mux(v_d_2451_, v___x_2467_, v___x_2454_);
v___x_2469_ = l_Cavlc_mux(v_c_2450_, v___x_2457_, v___x_2465_);
v___x_2470_ = l_Cavlc_mux(v_b_2449_, v___x_2465_, v___y_2456_);
v___x_2471_ = l_Cavlc_mux(v_c_2450_, v___x_2454_, v___x_2470_);
v___x_2472_ = l_Cavlc_mux(v_d_2451_, v___x_2469_, v___x_2471_);
v___x_2473_ = l_Cavlc_mux(v_e_2452_, v___x_2468_, v___x_2472_);
v___x_2474_ = l_Cavlc_mux(v_f_2453_, v___x_2464_, v___x_2473_);
return v___x_2474_;
}
}
}
static inline uint8_t l_Cavlc_tile45(uint8_t v_a_2490_, uint8_t v_b_2491_, uint8_t v_c_2492_, uint8_t v_d_2493_, uint8_t v_e_2494_, uint8_t v_f_2495_){
_start:
{
uint8_t v___x_2496_; uint8_t v___x_2497_; uint8_t v___x_2498_; uint8_t v___x_2499_; uint8_t v___x_2500_; uint8_t v___y_2502_; uint8_t v___y_2503_; uint8_t v___y_2504_; uint8_t v___y_2518_; 
v___x_2496_ = 0;
v___x_2497_ = 1;
v___x_2498_ = l_Cavlc_mux(v_b_2491_, v_a_2490_, v___x_2497_);
v___x_2499_ = l_Cavlc_mux(v_c_2492_, v___x_2498_, v_a_2490_);
v___x_2500_ = l_Cavlc_mux(v_d_2493_, v___x_2496_, v___x_2499_);
if (v_b_2491_ == 0)
{
v___y_2518_ = v___x_2497_;
goto v___jp_2517_;
}
else
{
v___y_2518_ = v___x_2496_;
goto v___jp_2517_;
}
v___jp_2501_:
{
uint8_t v___x_2505_; uint8_t v___x_2506_; uint8_t v___x_2507_; uint8_t v___x_2508_; uint8_t v___x_2509_; uint8_t v___x_2510_; uint8_t v___x_2511_; uint8_t v___x_2512_; uint8_t v___x_2513_; uint8_t v___x_2514_; uint8_t v___x_2515_; uint8_t v___x_2516_; 
v___x_2505_ = l_Cavlc_mux(v_b_2491_, v___x_2497_, v___y_2504_);
v___x_2506_ = l_Cavlc_mux(v_c_2492_, v_a_2490_, v___x_2505_);
v___x_2507_ = l_Cavlc_mux(v_d_2493_, v___y_2502_, v___x_2506_);
v___x_2508_ = l_Cavlc_mux(v_e_2494_, v___x_2500_, v___x_2507_);
v___x_2509_ = l_Cavlc_mux(v_b_2491_, v_a_2490_, v___y_2504_);
v___x_2510_ = l_Cavlc_mux(v_c_2492_, v___x_2496_, v___x_2509_);
v___x_2511_ = l_Cavlc_mux(v_d_2493_, v___x_2496_, v___x_2510_);
v___x_2512_ = l_Cavlc_mux(v_b_2491_, v___x_2496_, v___y_2504_);
v___x_2513_ = l_Cavlc_mux(v_c_2492_, v___x_2496_, v___x_2512_);
v___x_2514_ = l_Cavlc_mux(v_d_2493_, v___y_2503_, v___x_2513_);
v___x_2515_ = l_Cavlc_mux(v_e_2494_, v___x_2511_, v___x_2514_);
v___x_2516_ = l_Cavlc_mux(v_f_2495_, v___x_2508_, v___x_2515_);
return v___x_2516_;
}
v___jp_2517_:
{
uint8_t v___x_2519_; 
v___x_2519_ = l_Cavlc_mux(v_c_2492_, v_a_2490_, v___y_2518_);
if (v_a_2490_ == 0)
{
v___y_2502_ = v___x_2519_;
v___y_2503_ = v___y_2518_;
v___y_2504_ = v___x_2497_;
goto v___jp_2501_;
}
else
{
v___y_2502_ = v___x_2519_;
v___y_2503_ = v___y_2518_;
v___y_2504_ = v___x_2496_;
goto v___jp_2501_;
}
}
}
}
static inline uint8_t l_Cavlc_tile46(uint8_t v_a_2534_, uint8_t v_b_2535_, uint8_t v_c_2536_, uint8_t v_d_2537_, uint8_t v_e_2538_, uint8_t v_f_2539_){
_start:
{
uint8_t v___x_2540_; uint8_t v___x_2541_; uint8_t v___x_2542_; uint8_t v___x_2543_; uint8_t v___x_2544_; uint8_t v___x_2545_; uint8_t v___x_2546_; uint8_t v___x_2547_; 
v___x_2540_ = 0;
v___x_2541_ = l_Cavlc_mux(v_b_2535_, v___x_2540_, v_a_2534_);
v___x_2542_ = l_Cavlc_mux(v_c_2536_, v___x_2541_, v___x_2540_);
v___x_2543_ = l_Cavlc_mux(v_d_2537_, v___x_2542_, v___x_2540_);
v___x_2544_ = l_Cavlc_mux(v_c_2536_, v___x_2540_, v___x_2541_);
v___x_2545_ = l_Cavlc_mux(v_d_2537_, v___x_2544_, v___x_2541_);
v___x_2546_ = l_Cavlc_mux(v_e_2538_, v___x_2543_, v___x_2545_);
v___x_2547_ = l_Cavlc_mux(v_f_2539_, v___x_2540_, v___x_2546_);
return v___x_2547_;
}
}
static inline uint8_t l_Cavlc_tile47(uint8_t v_a_2562_, uint8_t v_b_2563_, uint8_t v_c_2564_, uint8_t v_d_2565_, uint8_t v_e_2566_, uint8_t v_f_2567_){
_start:
{
uint8_t v___x_2568_; uint8_t v___x_2569_; uint8_t v___x_2570_; uint8_t v___x_2571_; uint8_t v___x_2572_; uint8_t v___y_2574_; 
v___x_2568_ = 0;
v___x_2569_ = l_Cavlc_mux(v_b_2563_, v___x_2568_, v_a_2562_);
v___x_2570_ = l_Cavlc_mux(v_d_2565_, v___x_2568_, v___x_2569_);
v___x_2571_ = l_Cavlc_mux(v_e_2566_, v___x_2568_, v___x_2570_);
v___x_2572_ = 1;
if (v_a_2562_ == 0)
{
v___y_2574_ = v___x_2572_;
goto v___jp_2573_;
}
else
{
v___y_2574_ = v___x_2568_;
goto v___jp_2573_;
}
v___jp_2573_:
{
uint8_t v___x_2575_; uint8_t v___x_2576_; uint8_t v___x_2577_; uint8_t v___x_2578_; uint8_t v___x_2579_; uint8_t v___x_2580_; 
v___x_2575_ = l_Cavlc_mux(v_b_2563_, v___x_2572_, v___y_2574_);
v___x_2576_ = l_Cavlc_mux(v_b_2563_, v___x_2572_, v_a_2562_);
v___x_2577_ = l_Cavlc_mux(v_c_2564_, v___x_2575_, v___x_2576_);
v___x_2578_ = l_Cavlc_mux(v_d_2565_, v___x_2572_, v___x_2577_);
v___x_2579_ = l_Cavlc_mux(v_e_2566_, v___x_2572_, v___x_2578_);
v___x_2580_ = l_Cavlc_mux(v_f_2567_, v___x_2571_, v___x_2579_);
return v___x_2580_;
}
}
}
static inline uint8_t l_Cavlc_tile48(uint8_t v_a_2595_, uint8_t v_b_2596_, uint8_t v_c_2597_, uint8_t v_d_2598_, uint8_t v_e_2599_, uint8_t v_f_2600_){
_start:
{
uint8_t v___x_2601_; uint8_t v___x_2602_; uint8_t v___x_2603_; uint8_t v___x_2604_; uint8_t v___x_2605_; uint8_t v___x_2606_; uint8_t v___x_2607_; uint8_t v___x_2608_; uint8_t v___x_2609_; uint8_t v___x_2610_; uint8_t v___x_2611_; uint8_t v___x_2612_; uint8_t v___x_2613_; uint8_t v___y_2615_; 
v___x_2601_ = 1;
v___x_2602_ = l_Cavlc_mux(v_c_2597_, v___x_2601_, v_b_2596_);
v___x_2603_ = l_Cavlc_mux(v_d_2598_, v___x_2602_, v___x_2601_);
v___x_2604_ = l_Cavlc_mux(v_b_2596_, v___x_2601_, v_a_2595_);
v___x_2605_ = l_Cavlc_mux(v_c_2597_, v___x_2601_, v___x_2604_);
v___x_2606_ = l_Cavlc_mux(v_d_2598_, v___x_2602_, v___x_2605_);
v___x_2607_ = l_Cavlc_mux(v_e_2599_, v___x_2603_, v___x_2606_);
v___x_2608_ = 0;
v___x_2609_ = l_Cavlc_mux(v_b_2596_, v___x_2608_, v_a_2595_);
v___x_2610_ = l_Cavlc_mux(v_c_2597_, v_a_2595_, v___x_2609_);
v___x_2611_ = l_Cavlc_mux(v_b_2596_, v_a_2595_, v___x_2601_);
v___x_2612_ = l_Cavlc_mux(v_c_2597_, v___x_2611_, v___x_2601_);
v___x_2613_ = l_Cavlc_mux(v_d_2598_, v___x_2610_, v___x_2612_);
if (v_a_2595_ == 0)
{
v___y_2615_ = v___x_2601_;
goto v___jp_2614_;
}
else
{
v___y_2615_ = v___x_2608_;
goto v___jp_2614_;
}
v___jp_2614_:
{
uint8_t v___x_2616_; uint8_t v___x_2617_; uint8_t v___x_2618_; uint8_t v___x_2619_; uint8_t v___x_2620_; uint8_t v___x_2621_; uint8_t v___x_2622_; 
v___x_2616_ = l_Cavlc_mux(v_b_2596_, v___y_2615_, v___x_2601_);
v___x_2617_ = l_Cavlc_mux(v_c_2597_, v___x_2611_, v___x_2616_);
v___x_2618_ = l_Cavlc_mux(v_b_2596_, v___y_2615_, v_a_2595_);
v___x_2619_ = l_Cavlc_mux(v_c_2597_, v___x_2611_, v___x_2618_);
v___x_2620_ = l_Cavlc_mux(v_d_2598_, v___x_2617_, v___x_2619_);
v___x_2621_ = l_Cavlc_mux(v_e_2599_, v___x_2613_, v___x_2620_);
v___x_2622_ = l_Cavlc_mux(v_f_2600_, v___x_2607_, v___x_2621_);
return v___x_2622_;
}
}
}
static uint8_t l_Cavlc_tile49(uint8_t v_a_2637_, uint8_t v_b_2638_, uint8_t v_c_2639_, uint8_t v_d_2640_, uint8_t v_e_2641_, uint8_t v_f_2642_){
_start:
{
uint8_t v___x_2643_; uint8_t v___y_2645_; uint8_t v___y_2646_; uint8_t v___y_2647_; uint8_t v___y_2648_; uint8_t v___y_2649_; uint8_t v___y_2666_; 
v___x_2643_ = 1;
if (v_a_2637_ == 0)
{
v___y_2666_ = v___x_2643_;
goto v___jp_2665_;
}
else
{
uint8_t v___x_2673_; 
v___x_2673_ = 0;
v___y_2666_ = v___x_2673_;
goto v___jp_2665_;
}
v___jp_2644_:
{
uint8_t v___x_2650_; uint8_t v___x_2651_; uint8_t v___x_2652_; uint8_t v___x_2653_; uint8_t v___x_2654_; uint8_t v___x_2655_; uint8_t v___x_2656_; uint8_t v___x_2657_; uint8_t v___x_2658_; uint8_t v___x_2659_; uint8_t v___x_2660_; uint8_t v___x_2661_; uint8_t v___x_2662_; uint8_t v___x_2663_; uint8_t v___x_2664_; 
v___x_2650_ = l_Cavlc_mux(v_b_2638_, v_a_2637_, v___x_2643_);
v___x_2651_ = l_Cavlc_mux(v_c_2639_, v___y_2649_, v___x_2650_);
v___x_2652_ = l_Cavlc_mux(v_c_2639_, v___x_2643_, v___y_2649_);
v___x_2653_ = l_Cavlc_mux(v_d_2640_, v___x_2651_, v___x_2652_);
v___x_2654_ = l_Cavlc_mux(v_e_2641_, v___y_2646_, v___x_2653_);
v___x_2655_ = l_Cavlc_mux(v_b_2638_, v___y_2648_, v___x_2643_);
v___x_2656_ = l_Cavlc_mux(v_c_2639_, v___x_2643_, v___x_2655_);
v___x_2657_ = l_Cavlc_mux(v_d_2640_, v___y_2645_, v___x_2656_);
v___x_2658_ = l_Cavlc_mux(v_b_2638_, v___x_2643_, v_a_2637_);
v___x_2659_ = l_Cavlc_mux(v_c_2639_, v___y_2647_, v___x_2658_);
v___x_2660_ = l_Cavlc_mux(v_b_2638_, v_a_2637_, v___y_2648_);
v___x_2661_ = l_Cavlc_mux(v_c_2639_, v___x_2643_, v___x_2660_);
v___x_2662_ = l_Cavlc_mux(v_d_2640_, v___x_2659_, v___x_2661_);
v___x_2663_ = l_Cavlc_mux(v_e_2641_, v___x_2657_, v___x_2662_);
v___x_2664_ = l_Cavlc_mux(v_f_2642_, v___x_2654_, v___x_2663_);
return v___x_2664_;
}
v___jp_2665_:
{
uint8_t v___x_2667_; uint8_t v___x_2668_; uint8_t v___x_2669_; uint8_t v___x_2670_; uint8_t v___x_2671_; 
v___x_2667_ = l_Cavlc_mux(v_b_2638_, v___x_2643_, v___y_2666_);
v___x_2668_ = l_Cavlc_mux(v_b_2638_, v___y_2666_, v_a_2637_);
v___x_2669_ = l_Cavlc_mux(v_c_2639_, v___x_2667_, v___x_2668_);
v___x_2670_ = l_Cavlc_mux(v_c_2639_, v___x_2643_, v___x_2667_);
v___x_2671_ = l_Cavlc_mux(v_d_2640_, v___x_2669_, v___x_2670_);
if (v_b_2638_ == 0)
{
v___y_2645_ = v___x_2670_;
v___y_2646_ = v___x_2671_;
v___y_2647_ = v___x_2667_;
v___y_2648_ = v___y_2666_;
v___y_2649_ = v___x_2643_;
goto v___jp_2644_;
}
else
{
uint8_t v___x_2672_; 
v___x_2672_ = 0;
v___y_2645_ = v___x_2670_;
v___y_2646_ = v___x_2671_;
v___y_2647_ = v___x_2667_;
v___y_2648_ = v___y_2666_;
v___y_2649_ = v___x_2672_;
goto v___jp_2644_;
}
}
}
}
static inline uint8_t l_Cavlc_tile50(uint8_t v_a_2688_, uint8_t v_b_2689_, uint8_t v_c_2690_, uint8_t v_d_2691_, uint8_t v_e_2692_, uint8_t v_f_2693_){
_start:
{
uint8_t v___x_2694_; uint8_t v___x_2695_; uint8_t v___x_2696_; uint8_t v___x_2697_; uint8_t v___x_2698_; uint8_t v___x_2699_; uint8_t v___x_2700_; uint8_t v___x_2701_; uint8_t v___x_2702_; uint8_t v___x_2703_; uint8_t v___x_2704_; uint8_t v___x_2705_; uint8_t v___y_2707_; uint8_t v___y_2708_; uint8_t v___y_2716_; 
v___x_2694_ = 1;
v___x_2695_ = l_Cavlc_mux(v_b_2689_, v___x_2694_, v_a_2688_);
v___x_2696_ = l_Cavlc_mux(v_c_2690_, v___x_2694_, v___x_2695_);
v___x_2697_ = l_Cavlc_mux(v_d_2691_, v___x_2694_, v___x_2696_);
v___x_2698_ = l_Cavlc_mux(v_b_2689_, v_a_2688_, v___x_2694_);
v___x_2699_ = l_Cavlc_mux(v_c_2690_, v___x_2698_, v___x_2694_);
v___x_2700_ = l_Cavlc_mux(v_c_2690_, v___x_2694_, v___x_2698_);
v___x_2701_ = l_Cavlc_mux(v_d_2691_, v___x_2699_, v___x_2700_);
v___x_2702_ = l_Cavlc_mux(v_e_2692_, v___x_2697_, v___x_2701_);
v___x_2703_ = 0;
v___x_2704_ = l_Cavlc_mux(v_c_2690_, v_b_2689_, v___x_2703_);
v___x_2705_ = l_Cavlc_mux(v_d_2691_, v___x_2703_, v___x_2704_);
if (v_a_2688_ == 0)
{
v___y_2716_ = v___x_2694_;
goto v___jp_2715_;
}
else
{
v___y_2716_ = v___x_2703_;
goto v___jp_2715_;
}
v___jp_2706_:
{
uint8_t v___x_2709_; uint8_t v___x_2710_; uint8_t v___x_2711_; uint8_t v___x_2712_; uint8_t v___x_2713_; uint8_t v___x_2714_; 
v___x_2709_ = l_Cavlc_mux(v_c_2690_, v___y_2707_, v___y_2708_);
v___x_2710_ = l_Cavlc_mux(v_b_2689_, v___x_2694_, v___y_2707_);
v___x_2711_ = l_Cavlc_mux(v_c_2690_, v___x_2710_, v___y_2707_);
v___x_2712_ = l_Cavlc_mux(v_d_2691_, v___x_2709_, v___x_2711_);
v___x_2713_ = l_Cavlc_mux(v_e_2692_, v___x_2705_, v___x_2712_);
v___x_2714_ = l_Cavlc_mux(v_f_2693_, v___x_2702_, v___x_2713_);
return v___x_2714_;
}
v___jp_2715_:
{
if (v_b_2689_ == 0)
{
v___y_2707_ = v___y_2716_;
v___y_2708_ = v___x_2694_;
goto v___jp_2706_;
}
else
{
v___y_2707_ = v___y_2716_;
v___y_2708_ = v___x_2703_;
goto v___jp_2706_;
}
}
}
}
static inline uint8_t l_Cavlc_tile51(uint8_t v_a_2731_, uint8_t v_b_2732_, uint8_t v_c_2733_, uint8_t v_d_2734_, uint8_t v_e_2735_, uint8_t v_f_2736_){
_start:
{
uint8_t v___x_2737_; uint8_t v___y_2739_; 
v___x_2737_ = 0;
if (v_a_2731_ == 0)
{
uint8_t v___x_2748_; 
v___x_2748_ = 1;
v___y_2739_ = v___x_2748_;
goto v___jp_2738_;
}
else
{
v___y_2739_ = v___x_2737_;
goto v___jp_2738_;
}
v___jp_2738_:
{
uint8_t v___x_2740_; uint8_t v___x_2741_; uint8_t v___x_2742_; uint8_t v___x_2743_; uint8_t v___x_2744_; uint8_t v___x_2745_; uint8_t v___x_2746_; uint8_t v___x_2747_; 
v___x_2740_ = l_Cavlc_mux(v_c_2733_, v___y_2739_, v___x_2737_);
v___x_2741_ = l_Cavlc_mux(v_d_2734_, v___x_2740_, v___x_2737_);
v___x_2742_ = l_Cavlc_mux(v_e_2735_, v___x_2737_, v___x_2741_);
v___x_2743_ = l_Cavlc_mux(v_b_2732_, v___x_2737_, v___y_2739_);
v___x_2744_ = l_Cavlc_mux(v_c_2733_, v___x_2743_, v___x_2737_);
v___x_2745_ = l_Cavlc_mux(v_d_2734_, v___x_2744_, v___x_2737_);
v___x_2746_ = l_Cavlc_mux(v_e_2735_, v___x_2737_, v___x_2745_);
v___x_2747_ = l_Cavlc_mux(v_f_2736_, v___x_2742_, v___x_2746_);
return v___x_2747_;
}
}
}
static inline uint64_t l_Cavlc_emit(uint8_t v_x_3119_, uint64_t v_w_3120_){
_start:
{
if (v_x_3119_ == 0)
{
uint64_t v___x_3121_; 
v___x_3121_ = 0ULL;
return v___x_3121_;
}
else
{
return v_w_3120_;
}
}
}
static uint64_t l_Cavlc_encode(uint64_t v_a_3175_, uint64_t v_b_3176_, uint64_t v_c_3177_, uint64_t v_d_3178_, uint64_t v_e_3179_, uint64_t v_f_3180_, uint64_t v_g_3181_, uint64_t v_h_3182_, uint64_t v_i_3183_, uint64_t v_j_3184_){
_start:
{
uint8_t v___x_3185_; uint8_t v___x_3186_; uint8_t v___x_3187_; uint8_t v___x_3188_; uint8_t v___x_3189_; uint8_t v___x_3190_; uint8_t v___x_3191_; uint8_t v___x_3192_; uint8_t v___x_3193_; uint8_t v___x_3194_; uint8_t v_v10_3195_; uint8_t v_v11_3196_; uint8_t v_v12_3197_; uint8_t v_v13_3198_; uint8_t v_v14_3199_; uint8_t v_v15_3200_; uint8_t v_v16_3201_; uint8_t v_v17_3202_; uint8_t v_v18_3203_; uint8_t v_v19_3204_; uint8_t v_v20_3205_; uint8_t v_v21_3206_; uint8_t v_v22_3207_; uint8_t v_v23_3208_; uint8_t v_v24_3209_; uint8_t v_v25_3210_; uint8_t v_v26_3211_; uint8_t v_v27_3212_; uint8_t v_v28_3213_; uint8_t v_v29_3214_; uint8_t v_v30_3215_; uint8_t v_v31_3216_; uint8_t v_v32_3217_; uint8_t v_v33_3218_; uint8_t v_v34_3219_; uint8_t v_v35_3220_; uint8_t v_v36_3221_; uint8_t v_v37_3222_; uint8_t v_v38_3223_; uint8_t v_v39_3224_; uint8_t v_v40_3225_; uint8_t v_v41_3226_; uint8_t v_v42_3227_; uint8_t v_v43_3228_; uint8_t v_v44_3229_; uint8_t v_v45_3230_; uint8_t v_v46_3231_; uint8_t v_v47_3232_; uint8_t v_v48_3233_; uint8_t v_v49_3234_; uint8_t v_v50_3235_; uint8_t v_v51_3236_; uint64_t v___x_3237_; uint64_t v___x_3238_; uint64_t v___x_3239_; uint64_t v___x_3240_; uint64_t v___x_3241_; uint64_t v___x_3242_; uint64_t v___x_3243_; uint64_t v___x_3244_; uint64_t v___x_3245_; uint64_t v___x_3246_; uint64_t v___x_3247_; uint64_t v___x_3248_; uint64_t v___x_3249_; uint64_t v___x_3250_; uint64_t v___x_3251_; uint64_t v___x_3252_; uint64_t v___x_3253_; uint64_t v___x_3254_; uint64_t v___x_3255_; uint64_t v___x_3256_; uint64_t v___x_3257_; uint64_t v___x_3258_; uint64_t v___x_3259_; uint64_t v___x_3260_; uint64_t v___x_3261_; uint64_t v___x_3262_; uint64_t v___x_3263_; uint64_t v___x_3264_; uint64_t v___x_3265_; uint64_t v___x_3266_; uint64_t v___x_3267_; uint64_t v___x_3268_; 
v___x_3185_ = l_Cavlc_sense(v_a_3175_);
v___x_3186_ = l_Cavlc_sense(v_b_3176_);
v___x_3187_ = l_Cavlc_sense(v_c_3177_);
v___x_3188_ = l_Cavlc_sense(v_d_3178_);
v___x_3189_ = l_Cavlc_sense(v_e_3179_);
v___x_3190_ = l_Cavlc_sense(v_f_3180_);
v___x_3191_ = l_Cavlc_sense(v_g_3181_);
v___x_3192_ = l_Cavlc_sense(v_h_3182_);
v___x_3193_ = l_Cavlc_sense(v_i_3183_);
v___x_3194_ = l_Cavlc_sense(v_j_3184_);
v_v10_3195_ = l_Cavlc_tile10(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v11_3196_ = l_Cavlc_tile11(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v12_3197_ = l_Cavlc_tile12(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v13_3198_ = l_Cavlc_tile13(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v14_3199_ = l_Cavlc_tile14(v___x_3191_, v___x_3190_, v_v10_3195_, v_v11_3196_, v_v12_3197_, v_v13_3198_);
v_v15_3200_ = l_Cavlc_tile15(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3192_, v___x_3189_);
v_v16_3201_ = l_Cavlc_tile16(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v17_3202_ = l_Cavlc_tile17(v___x_3191_, v___x_3192_, v_v15_3200_, v___x_3190_, v_v16_3201_, v___x_3189_);
v_v18_3203_ = l_Cavlc_tile18(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3193_, v___x_3194_, v___x_3190_);
v_v19_3204_ = l_Cavlc_tile19(v___x_3185_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_, v___x_3190_);
v_v20_3205_ = l_Cavlc_tile20(v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_, v___x_3191_);
v_v21_3206_ = l_Cavlc_tile21(v___x_3191_, v___x_3188_, v___x_3186_, v_v18_3203_, v_v19_3204_, v_v20_3205_);
v_v22_3207_ = l_Cavlc_tile22(v___x_3191_, v_v15_3200_, v_v17_3202_, v___x_3190_, v___x_3192_, v_v21_3206_);
v_v23_3208_ = l_Cavlc_tile23(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v24_3209_ = l_Cavlc_tile24(v___x_3192_, v___x_3189_, v___x_3188_, v___x_3185_, v___x_3187_, v_v23_3208_);
v_v25_3210_ = l_Cavlc_tile25(v___x_3194_, v___x_3191_, v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_);
v_v26_3211_ = l_Cavlc_tile26(v___x_3190_, v___x_3191_, v_v22_3207_, v_v24_3209_, v_v10_3195_, v_v25_3210_);
v_v27_3212_ = l_Cavlc_tile27(v_v14_3199_, v___x_3189_, v___x_3192_, v___x_3193_, v_v15_3200_, v_v26_3211_);
v_v28_3213_ = l_Cavlc_tile28(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v29_3214_ = l_Cavlc_tile29(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v30_3215_ = l_Cavlc_tile30(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v31_3216_ = l_Cavlc_tile31(v___x_3191_, v___x_3190_, v_v28_3213_, v_v13_3198_, v_v29_3214_, v_v30_3215_);
v_v32_3217_ = l_Cavlc_tile32(v___x_3186_, v___x_3187_, v___x_3193_, v___x_3194_, v___x_3190_, v___x_3191_);
v_v33_3218_ = l_Cavlc_tile33(v___x_3191_, v___x_3190_, v___x_3188_, v___x_3185_, v_v32_3217_, v_v28_3213_);
v_v34_3219_ = l_Cavlc_tile34(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v35_3220_ = l_Cavlc_tile35(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3193_, v___x_3194_);
v_v36_3221_ = l_Cavlc_tile36(v___x_3191_, v___x_3192_, v___x_3190_, v_v34_3219_, v_v35_3220_, v_v10_3195_);
v_v37_3222_ = l_Cavlc_tile37(v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_, v___x_3192_, v___x_3189_);
v_v38_3223_ = l_Cavlc_tile38(v___x_3190_, v_v24_3209_, v_v36_3221_, v_v13_3198_, v_v37_3222_, v_v10_3195_);
v_v39_3224_ = l_Cavlc_tile39(v___x_3194_, v___x_3191_, v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_);
v_v40_3225_ = l_Cavlc_tile40(v_v15_3200_, v_v17_3202_, v_v33_3218_, v_v38_3223_, v___x_3186_, v_v39_3224_);
v_v41_3226_ = l_Cavlc_tile41(v___x_3189_, v___x_3192_, v_v31_3216_, v___x_3194_, v_v22_3207_, v_v40_3225_);
v_v42_3227_ = l_Cavlc_tile42(v___x_3194_, v___x_3191_, v___x_3185_, v___x_3186_, v___x_3187_, v___x_3188_);
v_v43_3228_ = l_Cavlc_tile43(v___x_3193_, v___x_3190_, v_v42_3227_, v_v39_3224_, v_v25_3210_, v___x_3185_);
v_v44_3229_ = l_Cavlc_tile44(v___x_3185_, v___x_3186_, v_v17_3202_, v_v22_3207_, v_v37_3222_, v_v43_3228_);
v_v45_3230_ = l_Cavlc_tile45(v___x_3188_, v_v33_3218_, v___x_3191_, v_v15_3200_, v_v17_3202_, v_v20_3205_);
v_v46_3231_ = l_Cavlc_tile46(v___x_3191_, v___x_3190_, v___x_3185_, v___x_3186_, v___x_3187_, v_v37_3222_);
v_v47_3232_ = l_Cavlc_tile47(v___x_3188_, v___x_3191_, v___x_3187_, v___x_3190_, v_v24_3209_, v_v46_3231_);
v_v48_3233_ = l_Cavlc_tile48(v___x_3191_, v___x_3190_, v_v24_3209_, v_v36_3221_, v_v13_3198_, v_v37_3222_);
v_v49_3234_ = l_Cavlc_tile49(v_v23_3208_, v_v24_3209_, v_v37_3222_, v___x_3191_, v_v38_3223_, v_v48_3233_);
v_v50_3235_ = l_Cavlc_tile50(v___x_3191_, v_v24_3209_, v_v10_3195_, v_v23_3208_, v_v37_3222_, v_v49_3234_);
v_v51_3236_ = l_Cavlc_tile51(v___x_3191_, v___x_3187_, v___x_3190_, v_v24_3209_, v_v37_3222_, v___x_3186_);
v___x_3237_ = 1ULL;
v___x_3238_ = l_Cavlc_emit(v_v27_3212_, v___x_3237_);
v___x_3239_ = 2ULL;
v___x_3240_ = l_Cavlc_emit(v_v41_3226_, v___x_3239_);
v___x_3241_ = lean_uint64_add(v___x_3238_, v___x_3240_);
v___x_3242_ = 4ULL;
v___x_3243_ = l_Cavlc_emit(v_v44_3229_, v___x_3242_);
v___x_3244_ = 8ULL;
v___x_3245_ = l_Cavlc_emit(v_v45_3230_, v___x_3244_);
v___x_3246_ = lean_uint64_add(v___x_3243_, v___x_3245_);
v___x_3247_ = lean_uint64_add(v___x_3241_, v___x_3246_);
v___x_3248_ = 16ULL;
v___x_3249_ = l_Cavlc_emit(v_v46_3231_, v___x_3248_);
v___x_3250_ = 32ULL;
v___x_3251_ = l_Cavlc_emit(v_v47_3232_, v___x_3250_);
v___x_3252_ = lean_uint64_add(v___x_3249_, v___x_3251_);
v___x_3253_ = 64ULL;
v___x_3254_ = l_Cavlc_emit(v_v22_3207_, v___x_3253_);
v___x_3255_ = 128ULL;
v___x_3256_ = l_Cavlc_emit(v_v48_3233_, v___x_3255_);
v___x_3257_ = lean_uint64_add(v___x_3254_, v___x_3256_);
v___x_3258_ = lean_uint64_add(v___x_3252_, v___x_3257_);
v___x_3259_ = lean_uint64_add(v___x_3247_, v___x_3258_);
v___x_3260_ = 256ULL;
v___x_3261_ = l_Cavlc_emit(v_v49_3234_, v___x_3260_);
v___x_3262_ = 512ULL;
v___x_3263_ = l_Cavlc_emit(v_v50_3235_, v___x_3262_);
v___x_3264_ = lean_uint64_add(v___x_3261_, v___x_3263_);
v___x_3265_ = 1024ULL;
v___x_3266_ = l_Cavlc_emit(v_v51_3236_, v___x_3265_);
v___x_3267_ = lean_uint64_add(v___x_3264_, v___x_3266_);
v___x_3268_ = lean_uint64_add(v___x_3259_, v___x_3267_);
return v___x_3268_;
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
