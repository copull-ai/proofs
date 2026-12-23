// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
#ifndef SHA256_STREAM_HPP
#define SHA256_STREAM_HPP
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

namespace sha2 {
static_assert(CHAR_BIT == 8 && UINT_MAX <= 0xffffffffu);

class sha256 {
    inline static constexpr uint32_t iv[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    inline static constexpr uint32_t constants[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
        0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
        0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
        0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
        0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
        0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
        0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
        0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
        0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    uint32_t hash[8]{};
    uint32_t lo = 0, hi = 0;
    uint8_t bytes[64]{};

    template<unsigned int N>
    static constexpr uint32_t right(uint32_t x) noexcept {
        static_assert(0 < N && N < 32);
        return (x >> N) | (x << (32u - N));
    }

    static constexpr void store(uint8_t *dst, uint32_t x) noexcept {
        dst[0] = static_cast<uint8_t>(x >> 24);
        dst[1] = static_cast<uint8_t>(x >> 16);
        dst[2] = static_cast<uint8_t>(x >> 8);
        dst[3] = static_cast<uint8_t>(x);
    }

    constexpr void compress() noexcept {
        uint32_t w[16]{};
        for (unsigned int p = 0; p < 16; ++p) {
            unsigned int k = p << 2;
            w[p] = (uint32_t(bytes[k]) << 24) | (uint32_t(bytes[k+1]) << 16)
                 | (uint32_t(bytes[k+2]) << 8) | uint32_t(bytes[k+3]);
        }
        uint32_t a = hash[0], b = hash[1], c = hash[2], d = hash[3];
        uint32_t e = hash[4], f = hash[5], g = hash[6], h = hash[7];
        for (unsigned int t = 0; t < 64; ++t) {
            const unsigned int j = t & 15u;
            if (t >= 16) {
                const auto x = w[(t - 15u) & 15u];
                const auto y = w[(t - 2u) & 15u];
                w[j] += (right<7>(x) ^ right<18>(x) ^ (x >> 3))
                      + w[(t - 7u) & 15u]
                      + (right<17>(y) ^ right<19>(y) ^ (y >> 10));
            }
            const auto upper = right<6>(e) ^ right<11>(e) ^ right<25>(e);
            const auto lower = right<2>(a) ^ right<13>(a) ^ right<22>(a);
            const auto t1 = h + upper + ((e & f) ^ (~e & g)) + constants[t] + w[j];
            const auto t2 = lower + ((a & b) ^ (a & c) ^ (b & c));
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        hash[0] += a; hash[1] += b; hash[2] += c; hash[3] += d;
        hash[4] += e; hash[5] += f; hash[6] += g; hash[7] += h;
    }

public:
    constexpr sha256() noexcept { reset(); }

    constexpr void reset() noexcept {
        for (unsigned int i = 0; i < 8; ++i) hash[i] = iv[i];
        lo = hi = 0;
    }

    // Supply n readable bytes outside this object. Allow a null pointer for zero.
    // Maxima are 2^32 - 1 bytes per piece and 2^61 - 1 in total.
    // Rejected updates leave the stream unchanged.
    [[nodiscard]] constexpr bool update(const uint8_t *src, size_t n) noexcept {
        if ((n && !src) || hi > 0x1fffffffu) return false;
#if SIZE_MAX > 0xffffffffu
        if (n > 0xffffffffu) return false;
#endif
        const auto next = lo + static_cast<uint32_t>(n);
        const auto top = hi + static_cast<uint32_t>(next < lo);
        if (top > 0x1fffffffu) return false;
        auto used = static_cast<unsigned int>(lo & 63u);
        lo = next;
        hi = top;
        for (size_t i = 0; i < n; ++i) {
            bytes[used++] = src[i];
            if (used == 64) {
                compress();
                used = 0;
            }
        }
        return true;
    }

    // Supply 32 writable bytes outside this object. Null or a second call
    // returns false without writing. Call reset before starting a new stream.
    [[nodiscard]] constexpr bool finish(uint8_t *dst) noexcept {
        if (!dst || hi > 0x1fffffffu) return false;
        auto used = static_cast<unsigned int>(lo & 63u);
        bytes[used++] = 128;
        if (used > 56) {
            while (used < 64) bytes[used++] = 0;
            compress();
            used = 0;
        }
        while (used < 56) bytes[used++] = 0;
        store(bytes + 56, (hi << 3) | (lo >> 29));
        store(bytes + 60, lo << 3);
        compress();
        for (unsigned int i = 0; i < 8; ++i) store(dst + (i << 2), hash[i]);
        hi = 0x80000000u;
        return true;
    }
};
}
#endif
