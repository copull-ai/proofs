// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
#ifndef RAMP_STEP_HPP
#define RAMP_STEP_HPP
#include <stdint.h>

namespace ramp {
/// Return the next code. The caller owns the one-word state.
[[nodiscard]] constexpr uint32_t step(uint32_t previous, uint32_t target,
                                      uint32_t allow_rise, uint32_t allow_fall) noexcept {
    if (previous < target) {
        return allow_rise != 0u ? previous + 1u : previous;
    }
    if (target < previous) {
        return allow_fall != 0u ? previous - 1u : previous;
    }
    return previous;
}
}  // namespace ramp
#endif
