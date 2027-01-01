/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Unsigned primitives for the unmodified Lean 4.36.0 scalar below.
 */
#include <stdint.h>
#define LEAN_EXPORT
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) {
    return a + b;
}
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) {
    return a * b;
}
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) {
    return (uint8_t)(a < b);
}
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) {
    return a << (b & UINT64_C(63));
}
/* Keep the generated entry label even when it has no incoming edge. */
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Qae_stamp(uint64_t v_m_251_, uint64_t v_q_252_, uint64_t v_b_253_, uint64_t v_h_254_, uint64_t v_c_255_, uint64_t v_gap_256_, uint64_t v_i_257_, uint64_t v_j_258_, uint64_t v_u_259_, uint64_t v_v_260_){
_start:
{
uint64_t v___x_261_; uint8_t v___x_262_; 
v___x_261_ = 0ULL;
v___x_262_ = lean_uint64_dec_lt(v___x_261_, v_m_251_);
if (v___x_262_ == 0)
{
return v___x_261_;
}
else
{
uint64_t v___x_263_; uint8_t v___x_264_; 
v___x_263_ = 1001ULL;
v___x_264_ = lean_uint64_dec_lt(v_m_251_, v___x_263_);
if (v___x_264_ == 0)
{
return v___x_261_;
}
else
{
uint64_t v___x_265_; uint8_t v___x_266_; 
v___x_265_ = 65536ULL;
v___x_266_ = lean_uint64_dec_lt(v_q_252_, v___x_265_);
if (v___x_266_ == 0)
{
return v___x_261_;
}
else
{
uint8_t v___x_267_; 
v___x_267_ = lean_uint64_dec_lt(v_b_253_, v___x_265_);
if (v___x_267_ == 0)
{
return v___x_261_;
}
else
{
uint8_t v___x_268_; 
v___x_268_ = lean_uint64_dec_lt(v_h_254_, v___x_265_);
if (v___x_268_ == 0)
{
return v___x_261_;
}
else
{
uint8_t v___x_269_; 
v___x_269_ = lean_uint64_dec_lt(v_c_255_, v___x_265_);
if (v___x_269_ == 0)
{
return v___x_261_;
}
else
{
uint64_t v___x_270_; uint8_t v___x_271_; 
v___x_270_ = 4294967296000ULL;
v___x_271_ = lean_uint64_dec_lt(v_gap_256_, v___x_270_);
if (v___x_271_ == 0)
{
return v___x_261_;
}
else
{
uint8_t v___x_272_; 
v___x_272_ = lean_uint64_dec_lt(v_m_251_, v_i_257_);
if (v___x_272_ == 0)
{
uint8_t v___x_273_; 
v___x_273_ = lean_uint64_dec_lt(v_m_251_, v_j_258_);
if (v___x_273_ == 0)
{
uint8_t v___x_274_; 
v___x_274_ = lean_uint64_dec_lt(v_u_259_, v___x_265_);
if (v___x_274_ == 0)
{
return v___x_261_;
}
else
{
uint8_t v___x_275_; 
v___x_275_ = lean_uint64_dec_lt(v_v_260_, v___x_265_);
if (v___x_275_ == 0)
{
return v___x_261_;
}
else
{
uint64_t v___x_276_; uint64_t v___x_277_; uint64_t v_d_278_; uint64_t v___x_279_; uint64_t v_paid_280_; uint64_t v___x_281_; uint64_t v___x_282_; uint64_t v___x_283_; uint64_t v___x_284_; uint64_t v_used_285_; uint64_t v___x_286_; uint64_t v___x_287_; uint8_t v___x_288_; 
v___x_276_ = 1ULL;
v___x_277_ = lean_uint64_shift_left(v_m_251_, v___x_276_);
v_d_278_ = lean_uint64_add(v___x_277_, v___x_276_);
v___x_279_ = lean_uint64_mul(v_d_278_, v_d_278_);
v_paid_280_ = lean_uint64_mul(v___x_279_, v_q_252_);
v___x_281_ = 16ULL;
v___x_282_ = lean_uint64_shift_left(v_h_254_, v___x_281_);
v___x_283_ = lean_uint64_add(v_b_253_, v___x_282_);
v___x_284_ = lean_uint64_mul(v_m_251_, v___x_283_);
v_used_285_ = lean_uint64_add(v___x_284_, v_gap_256_);
v___x_286_ = lean_uint64_shift_left(v_i_257_, v___x_276_);
v___x_287_ = lean_uint64_add(v___x_286_, v___x_276_);
v___x_288_ = lean_uint64_dec_lt(v_used_285_, v_paid_280_);
if (v___x_288_ == 0)
{
uint8_t v___x_289_; 
v___x_289_ = lean_uint64_dec_lt(v_paid_280_, v_used_285_);
if (v___x_289_ == 0)
{
uint64_t v_width_290_; uint64_t v_lo_291_; uint8_t v___x_292_; 
v_width_290_ = lean_uint64_shift_left(v_m_251_, v___x_281_);
v_lo_291_ = lean_uint64_mul(v_width_290_, v_c_255_);
v___x_292_ = lean_uint64_dec_lt(v_gap_256_, v_lo_291_);
if (v___x_292_ == 0)
{
uint64_t v___x_293_; uint8_t v___x_294_; 
v___x_293_ = lean_uint64_add(v_lo_291_, v_width_290_);
v___x_294_ = lean_uint64_dec_lt(v_gap_256_, v___x_293_);
if (v___x_294_ == 0)
{
return v___x_261_;
}
else
{
uint64_t v___x_295_; uint64_t v___x_296_; uint64_t v_lhs_297_; uint64_t v___x_298_; uint64_t v_rhs_299_; uint8_t v___x_300_; 
v___x_295_ = lean_uint64_shift_left(v_j_258_, v___x_276_);
v___x_296_ = lean_uint64_add(v___x_295_, v___x_276_);
v_lhs_297_ = lean_uint64_mul(v___x_287_, v_u_259_);
v___x_298_ = lean_uint64_mul(v___x_296_, v_v_260_);
v_rhs_299_ = lean_uint64_add(v___x_298_, v___x_276_);
v___x_300_ = lean_uint64_dec_lt(v_lhs_297_, v_rhs_299_);
if (v___x_300_ == 0)
{
uint8_t v___x_301_; 
v___x_301_ = lean_uint64_dec_lt(v_rhs_299_, v_lhs_297_);
if (v___x_301_ == 0)
{
uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v___x_307_; 
v___x_302_ = lean_uint64_shift_left(v_u_259_, v___x_281_);
v___x_303_ = lean_uint64_add(v_c_255_, v___x_302_);
v___x_304_ = lean_uint64_shift_left(v___x_303_, v___x_281_);
v___x_305_ = lean_uint64_add(v_b_253_, v___x_304_);
v___x_306_ = lean_uint64_shift_left(v___x_305_, v___x_281_);
v___x_307_ = lean_uint64_add(v_q_252_, v___x_306_);
return v___x_307_;
}
else
{
return v___x_261_;
}
}
else
{
return v___x_261_;
}
}
}
else
{
return v___x_261_;
}
}
else
{
return v___x_261_;
}
}
else
{
return v___x_261_;
}
}
}
}
else
{
return v___x_261_;
}
}
else
{
return v___x_261_;
}
}
}
}
}
}
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
