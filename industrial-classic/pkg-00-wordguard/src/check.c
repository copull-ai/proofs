/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Host value and range checks shared by the C99 and C++20 builds. */
#include <inttypes.h>
#include <stdio.h>
#ifdef __cplusplus
#include "cpp20/wordguard.hpp"
#define WG_MASK wordguard::equal_mask
#define WG_CHOOSE wordguard::choose
#define WG_ERASE wordguard::erase_word
#define WG_SCAN wordguard::scan
#define WG_WIPE wordguard::wipe
static_assert(WG_MASK(UINT32_MAX, UINT32_MAX) == UINT32_MAX);
static_assert(WG_CHOOSE(0, 1, 17, 73) == 73);
static_assert(WG_SCAN(17, 73, nullptr, nullptr, 0) == 17);
#else
#include "c99/wordguard.h"
#define WG_MASK wg_equal_mask
#define WG_CHOOSE wg_choose
#define WG_ERASE wg_erase_word
#define WG_SCAN wg_scan
#define WG_WIPE wg_wipe
#endif

int main(void) {
    uint32_t a, b, x, y;
    unsigned row = 0;
    WG_WIPE(NULL, 0);
    if (WG_SCAN(17, 73, NULL, NULL, 0) != 17) return 1;
    for (;;) {
        const int got = scanf("%" SCNx32 "%" SCNx32 "%" SCNx32 "%" SCNx32, &a, &b, &x, &y);
        if (got == EOF) break;
        if (got != 4) return 2;
        const uint32_t left[4] = {a, b, x, y};
        uint32_t right[4] = {a, b, x, y};
        const unsigned k = row % 5u;
        if (k < 4) right[k] ^= (uint32_t)1 << (row % 32u);
        for (size_t n = 0; n <= 4; ++n) {
            if (WG_SCAN(x, y, left, right, n) != (k < n ? y : x)) return 3;
            if (WG_SCAN(x, y, left, left, n) != x) return 4;
            const uint32_t before[6] = {0x13579bdfu, a, b, x, y, 0x2468ace0u};
            uint32_t buffer[6];
            for (size_t j = 0; j < 6; ++j) buffer[j] = before[j];
            WG_WIPE(buffer + 1, n);
            for (size_t j = 0; j < 6; ++j) {
                if (buffer[j] != (j > 0 && j <= n ? 0u : before[j])) return 5;
            }
        }
        printf("%08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n",
               WG_MASK(a, b), WG_CHOOSE(a, b, x, y), WG_ERASE(x));
        ++row;
    }
    return row == 0 || ferror(stdin) || ferror(stdout);
}
