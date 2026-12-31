/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
 * https://copull.ai | https://github.com/copull-ai/proofs
 *
 * The four fixed-width primitives below replace the runtime header.
 * The external linkage token is the only change to the extracted definition.
 * Source: proof/ExportConeSlicerCore.lean, ConeReplay.exportConeStepKernel.
 */
/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */
#include <stdint.h>

static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b)
{
    return a + b;
}

static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b)
{
    return a * b;
}

static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b)
{
    return a << (b & UINT64_C(63));
}

static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b)
{
    return (uint8_t)(a < b);
}

#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
#define COPULL_Q_l_ConeReplay_exportConeStepKernel
COPULL_Q_l_ConeReplay_exportConeStepKernel uint64_t l_ConeReplay_exportConeStepKernel(uint64_t v_w_50_, uint64_t v_m_51_, uint64_t v_k_52_, uint64_t v_d_53_, uint64_t v_s_54_, uint64_t v_t_55_, uint64_t v_e_56_);
COPULL_Q_l_ConeReplay_exportConeStepKernel uint64_t l_ConeReplay_exportConeStepKernel(uint64_t v_w_50_, uint64_t v_m_51_, uint64_t v_k_52_, uint64_t v_d_53_, uint64_t v_s_54_, uint64_t v_t_55_, uint64_t v_e_56_){
_start:
{
uint64_t v___x_57_; uint8_t v___x_58_; 
v___x_57_ = 4294967296ULL;
v___x_58_ = lean_uint64_dec_lt(v_t_55_, v___x_57_);
if (v___x_58_ == 0)
{
uint64_t v___x_59_; 
v___x_59_ = 0ULL;
return v___x_59_;
}
else
{
uint8_t v___x_60_; 
v___x_60_ = lean_uint64_dec_lt(v_t_55_, v_s_54_);
if (v___x_60_ == 0)
{
uint64_t v___x_61_; uint8_t v___x_62_; 
v___x_61_ = 1073741824ULL;
v___x_62_ = lean_uint64_dec_lt(v_e_56_, v___x_61_);
if (v___x_62_ == 0)
{
uint64_t v___x_63_; 
v___x_63_ = 0ULL;
return v___x_63_;
}
else
{
uint8_t v___x_64_; 
v___x_64_ = lean_uint64_dec_lt(v_s_54_, v_e_56_);
if (v___x_64_ == 0)
{
uint64_t v___x_65_; uint64_t v___y_67_; uint64_t v___x_102_; uint64_t v___x_103_; uint64_t v___x_104_; uint64_t v___x_105_; uint64_t v_prior_106_; uint8_t v___x_107_; 
v___x_65_ = 1ULL;
v___x_102_ = lean_uint64_add(v_e_56_, v___x_65_);
v___x_103_ = 16ULL;
v___x_104_ = lean_uint64_shift_left(v___x_102_, v___x_103_);
v___x_105_ = lean_uint64_shift_left(v___x_104_, v___x_103_);
v_prior_106_ = lean_uint64_add(v___x_105_, v_s_54_);
v___x_107_ = lean_uint64_dec_lt(v_w_50_, v_prior_106_);
if (v___x_107_ == 0)
{
uint8_t v___x_108_; 
v___x_108_ = lean_uint64_dec_lt(v_prior_106_, v_w_50_);
if (v___x_108_ == 0)
{
uint64_t v___x_109_; uint8_t v___x_110_; 
v___x_109_ = 2ULL;
v___x_110_ = lean_uint64_dec_lt(v_m_51_, v___x_109_);
if (v___x_110_ == 0)
{
uint64_t v___x_111_; 
v___x_111_ = 0ULL;
return v___x_111_;
}
else
{
uint8_t v___x_112_; 
v___x_112_ = lean_uint64_dec_lt(v_k_52_, v___x_109_);
if (v___x_112_ == 0)
{
goto v___jp_94_;
}
else
{
uint8_t v___x_113_; 
v___x_113_ = lean_uint64_dec_lt(v_d_53_, v_s_54_);
if (v___x_113_ == 0)
{
uint8_t v___x_114_; 
v___x_114_ = lean_uint64_dec_lt(v_s_54_, v_d_53_);
if (v___x_114_ == 0)
{
goto v___jp_80_;
}
else
{
goto v___jp_94_;
}
}
else
{
goto v___jp_94_;
}
}
}
}
else
{
uint64_t v___x_115_; 
v___x_115_ = 0ULL;
return v___x_115_;
}
}
else
{
uint64_t v___x_116_; 
v___x_116_ = 0ULL;
return v___x_116_;
}
v___jp_66_:
{
uint64_t v_cursor_68_; uint8_t v___x_69_; 
v_cursor_68_ = lean_uint64_add(v_s_54_, v___y_67_);
v___x_69_ = lean_uint64_dec_lt(v_t_55_, v_cursor_68_);
if (v___x_69_ == 0)
{
uint64_t v___x_70_; uint64_t v_count_71_; uint8_t v___x_72_; 
v___x_70_ = lean_uint64_mul(v___y_67_, v_k_52_);
v_count_71_ = lean_uint64_add(v_e_56_, v___x_70_);
v___x_72_ = lean_uint64_dec_lt(v_count_71_, v___x_61_);
if (v___x_72_ == 0)
{
uint64_t v___x_73_; 
v___x_73_ = 0ULL;
return v___x_73_;
}
else
{
uint64_t v___x_74_; uint64_t v___x_75_; uint64_t v___x_76_; uint64_t v___x_77_; uint64_t v___x_78_; 
v___x_74_ = lean_uint64_add(v_count_71_, v___x_65_);
v___x_75_ = 16ULL;
v___x_76_ = lean_uint64_shift_left(v___x_74_, v___x_75_);
v___x_77_ = lean_uint64_shift_left(v___x_76_, v___x_75_);
v___x_78_ = lean_uint64_add(v___x_77_, v_cursor_68_);
return v___x_78_;
}
}
else
{
uint64_t v___x_79_; 
v___x_79_ = 0ULL;
return v___x_79_;
}
}
v___jp_80_:
{
uint64_t v___x_81_; uint8_t v___x_82_; 
v___x_81_ = 2ULL;
v___x_82_ = lean_uint64_dec_lt(v_k_52_, v___x_81_);
if (v___x_82_ == 0)
{
uint64_t v___x_83_; 
v___x_83_ = 0ULL;
v___y_67_ = v___x_83_;
goto v___jp_66_;
}
else
{
v___y_67_ = v_m_51_;
goto v___jp_66_;
}
}
v___jp_84_:
{
uint64_t v___x_85_; uint8_t v___x_86_; 
v___x_85_ = 0ULL;
v___x_86_ = lean_uint64_dec_lt(v___x_85_, v_m_51_);
if (v___x_86_ == 0)
{
return v___x_85_;
}
else
{
uint64_t v___x_87_; uint8_t v___x_88_; 
v___x_87_ = 2ULL;
v___x_88_ = lean_uint64_dec_lt(v___x_87_, v_k_52_);
if (v___x_88_ == 0)
{
return v___x_85_;
}
else
{
uint64_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 4ULL;
v___x_90_ = lean_uint64_dec_lt(v_k_52_, v___x_89_);
if (v___x_90_ == 0)
{
return v___x_85_;
}
else
{
uint8_t v___x_91_; 
v___x_91_ = lean_uint64_dec_lt(v_d_53_, v_e_56_);
if (v___x_91_ == 0)
{
uint8_t v___x_92_; 
v___x_92_ = lean_uint64_dec_lt(v_e_56_, v_d_53_);
if (v___x_92_ == 0)
{
uint8_t v___x_93_; 
v___x_93_ = lean_uint64_dec_lt(v_s_54_, v_t_55_);
if (v___x_93_ == 0)
{
goto v___jp_80_;
}
else
{
return v___x_85_;
}
}
else
{
return v___x_85_;
}
}
else
{
return v___x_85_;
}
}
}
}
}
v___jp_94_:
{
uint64_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 0ULL;
v___x_96_ = lean_uint64_dec_lt(v___x_95_, v_m_51_);
if (v___x_96_ == 0)
{
goto v___jp_84_;
}
else
{
uint8_t v___x_97_; 
v___x_97_ = lean_uint64_dec_lt(v___x_65_, v_k_52_);
if (v___x_97_ == 0)
{
goto v___jp_84_;
}
else
{
uint64_t v___x_98_; uint8_t v___x_99_; 
v___x_98_ = 3ULL;
v___x_99_ = lean_uint64_dec_lt(v_k_52_, v___x_98_);
if (v___x_99_ == 0)
{
goto v___jp_84_;
}
else
{
uint8_t v___x_100_; 
v___x_100_ = lean_uint64_dec_lt(v_d_53_, v_s_54_);
if (v___x_100_ == 0)
{
goto v___jp_84_;
}
else
{
uint8_t v___x_101_; 
v___x_101_ = lean_uint64_dec_lt(v_s_54_, v_t_55_);
if (v___x_101_ == 0)
{
goto v___jp_84_;
}
else
{
goto v___jp_80_;
}
}
}
}
}
}
}
else
{
uint64_t v___x_117_; 
v___x_117_ = 0ULL;
return v___x_117_;
}
}
}
else
{
uint64_t v___x_118_; 
v___x_118_ = 0ULL;
return v___x_118_;
}
}
}
}
#undef COPULL_Q_l_ConeReplay_exportConeStepKernel
#if defined(__GNUC__) || defined(__clang__)
#pragma GCC diagnostic pop
#endif
