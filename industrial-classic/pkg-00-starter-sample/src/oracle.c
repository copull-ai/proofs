/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Reference calculation in exact integers for a one-count rate limiter. */

#include <stddef.h>
#include <stdint.h>

#define RAMP_TOP  INT64_C(4294967295)
#define RAMP_BIAS INT64_C(2147483648)

int ramp_unsigned(int64_t value, uint32_t *out) {
    if (value < 0 || value > RAMP_TOP) {
        return 0;
    }
    if (out != NULL) {
        *out = (uint32_t)value;
    }
    return 1;
}

int ramp_encode(int64_t value, uint32_t *out) {
    if (value < -RAMP_BIAS || value >= RAMP_BIAS) {
        return 0;
    }
    if (out != NULL) {
        *out = (uint32_t)(value + RAMP_BIAS);
    }
    return 1;
}

int ramp_decode(int64_t code, int64_t *out) {
    uint32_t u = 0u;
    if (!ramp_unsigned(code, &u)) {
        return 0;
    }
    if (out != NULL) {
        *out = (int64_t)u - RAMP_BIAS;
    }
    return 1;
}

int ramp_step(int64_t previous, int64_t target, int64_t rise, int64_t fall, uint32_t *out) {
    uint32_t xu = 0u, tu = 0u, ru = 0u, fu = 0u;
    int64_t x, low, high, clipped;
    if (!ramp_unsigned(previous, &xu) || !ramp_unsigned(target, &tu) ||
        !ramp_unsigned(rise, &ru) || !ramp_unsigned(fall, &fu)) {
        return 0;
    }
    x = (int64_t)xu;
    low = x - (fu > 0u ? 1 : 0);
    high = x + (ru > 0u ? 1 : 0);
    clipped = (int64_t)tu;
    if (clipped < low) clipped = low;
    if (clipped > high) clipped = high;
    if (out != NULL) {
        *out = (uint32_t)clipped;
    }
    return 1;
}

int ramp_signed_step(int64_t previous, int64_t target, int64_t rise, int64_t fall, int64_t *out) {
    uint32_t ep = 0u, et = 0u, stepped = 0u;
    if (!ramp_encode(previous, &ep) || !ramp_encode(target, &et)) {
        return 0;
    }
    if (!ramp_step((int64_t)ep, (int64_t)et, rise, fall, &stepped)) {
        return 0;
    }
    return ramp_decode((int64_t)stepped, out);
}

typedef void (*ramp_row_cb)(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t y, void *ctx);

void ramp_boundary_rows(ramp_row_cb cb, void *ctx) {
    static const uint32_t points[9] = {
        0u, 1u, 0xffffu, 0x10000u,
        0x7fffffffu, 0x80000000u, 0x80000001u,
        0xfffffffeu, 0xffffffffu
    };
    static const uint32_t rises[2] = { 0u, 1u };
    static const uint32_t falls[2] = { 0u, 0xffffffffu };
    static const int64_t spoints[6] = {
        -RAMP_BIAS, -32768, -1, 0, 32767, RAMP_BIAS - 1
    };
    size_t ia, ib, ic, id;
    unsigned i, start, direction, mask;

    for (ia = 0u; ia < 9u; ++ia) {
        for (ib = 0u; ib < 9u; ++ib) {
            for (ic = 0u; ic < 2u; ++ic) {
                for (id = 0u; id < 2u; ++id) {
                    uint32_t y = 0u;
                    (void)ramp_step(points[ia], points[ib], rises[ic], falls[id], &y);
                    cb(points[ia], points[ib], rises[ic], falls[id], y, ctx);
                }
            }
        }
    }

    for (i = 0u; i < 32u; ++i) {
        uint32_t bit = UINT32_C(1) << i;
        uint32_t rows[6][4];
        size_t r;
        rows[0][0] = bit - 1u; rows[0][1] = bit;        rows[0][2] = bit; rows[0][3] = 0u;
        rows[1][0] = bit;      rows[1][1] = bit - 1u;   rows[1][2] = 0u;  rows[1][3] = bit;
        rows[2][0] = 0u;       rows[2][1] = 0xffffffffu; rows[2][2] = bit; rows[2][3] = 0u;
        rows[3][0] = 0xffffffffu; rows[3][1] = 0u;      rows[3][2] = 0u;  rows[3][3] = bit;
        rows[4][0] = bit;      rows[4][1] = bit | 1u;   rows[4][2] = 0u;  rows[4][3] = bit;
        rows[5][0] = 0xffffffffu ^ bit; rows[5][1] = 0xffffffffu ^ bit; rows[5][2] = bit; rows[5][3] = bit;
        for (r = 0u; r < 6u; ++r) {
            uint32_t y = 0u;
            (void)ramp_step(rows[r][0], rows[r][1], rows[r][2], rows[r][3], &y);
            cb(rows[r][0], rows[r][1], rows[r][2], rows[r][3], y, ctx);
        }
    }

    for (start = 0u; start < 32u; start += 4u) {
        for (direction = 0u; direction < 2u; ++direction) {
            for (mask = 0u; mask < 8u; ++mask) {
                uint32_t x = (uint32_t)(0x12345678u + start + mask);
                uint32_t y_tgt = direction ? 0u : 0xffffffffu;
                uint32_t c = (mask & 3u) << start;
                uint32_t d = (mask & 4u) << start;
                uint32_t y = 0u;
                (void)ramp_step(x, y_tgt, c, d, &y);
                cb(x, y_tgt, c, d, y, ctx);
            }
        }
    }

    for (ia = 0u; ia < 6u; ++ia) {
        for (ib = 0u; ib < 6u; ++ib) {
            uint32_t ea = 0u, eb = 0u, ey = 0u;
            int64_t sy = 0;
            (void)ramp_encode(spoints[ia], &ea);
            (void)ramp_encode(spoints[ib], &eb);
            (void)ramp_signed_step(spoints[ia], spoints[ib], 2, 0x80000000u, &sy);
            (void)ramp_encode(sy, &ey);
            cb(ea, eb, 2u, 0x80000000u, ey, ctx);
        }
    }
}
