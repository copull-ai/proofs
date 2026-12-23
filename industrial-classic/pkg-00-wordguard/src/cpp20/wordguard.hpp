// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
#ifndef WORDGUARD_HPP
#define WORDGUARD_HPP

#include <stddef.h>
#include <stdint.h>

namespace wordguard {

[[nodiscard]] constexpr uint32_t equal_mask(uint32_t a, uint32_t b) noexcept {
    const uint32_t d = a ^ b;
    const uint32_t low = (d | (d >> 16)) & 65535u;
    const uint32_t half = static_cast<uint32_t>(low - 1u) >> 16;
    return half | (half << 16);
}

[[nodiscard]] constexpr uint32_t choose(uint32_t a, uint32_t b,
                                       uint32_t x, uint32_t y) noexcept {
    return y ^ ((x ^ y) & equal_mask(a, b));
}

// This is the value produced by erasure. It leaves caller storage unchanged.
[[nodiscard]] constexpr uint32_t erase_word(uint32_t) noexcept {
    return 0u;
}

// Both ranges must be readable for n words. They may overlap.
[[nodiscard]] constexpr uint32_t scan(uint32_t x, uint32_t y, const uint32_t *a,
                                      const uint32_t *b, size_t n) noexcept {
    uint32_t state = x;
    for (size_t i = 0; i < n; ++i) {
        state = choose(a[i], b[i], state, y);
    }
    return state;
}

// Write exactly n writable words. A null pointer is valid only for n == 0.
inline void wipe(volatile uint32_t *p, size_t n) noexcept {
    for (size_t i = 0; i < n; ++i) {
        p[i] = 0u;
    }
}

}  // namespace wordguard
#endif
