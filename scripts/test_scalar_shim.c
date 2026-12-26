/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* https://github.com/copull-ai/proofs */
#include "../pure-math/c99/scalar_shim.h"

/* Exercise the complete conversion path even if a particular slice does
   not use these helpers. The 32-bit test links without a C runtime. */
static const volatile uint64_t sample = UINT64_C(0x8000000180000001);
int main(void) {
    const uint64_t high = sample;
    const uint64_t x = lean_cstr_to_nat("0x80000001_80000001");
    if (sizeof(lean_obj_res) != 8u || x != high) return 1;
    if (lean_int64_of_int(lean_nat_to_int(lean_box(high))) != high) return 2;
    if (lean_uint64_of_nat(lean_uint64_to_nat(high)) != high) return 3;
    if (lean_int64_of_int(lean_int_neg(x)) != UINT64_C(0x7ffffffe7fffffff)) return 4;
    if (lean_nat_shiftr(x, 32u) != UINT64_C(0x80000001)) return 5;
    if (lean_nat_shiftr(x, 64u) || lean_nat_shiftr(x, UINT64_C(0x100000001))) return 6;
    if (lean_int32_of_int(x) != UINT32_C(0x80000001)) return 7;
    if (lean_int64_of_int(lean_unsigned_to_nat(0x80000000u)) != UINT64_C(0x80000000)) return 8;
    if (lean_cstr_to_nat("18446744073709551615") != UINT64_MAX) return 9;
    if (lean_int_neg(UINT64_C(1) << 63) != (UINT64_C(1) << 63)) return 10;
    if (lean_int64_shift_right(x, 63u) != UINT64_MAX) return 11;
    if (lean_uint64_to_usize(high) != (size_t)high) return 12;
    return 0;
}
