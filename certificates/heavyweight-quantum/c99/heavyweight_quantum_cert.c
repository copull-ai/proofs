/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 *
 * SelectSwap. Exhaust both finite menus, including infeasible layouts.
 * Test the generated update against a separate minimum at every prefix.
 * The layout model and the scope of the result are in the adjacent README.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_SelectSwap_kernel(uint64_t v_old_1_, uint64_t v_hi_2_, uint64_t v_lo_3_, uint64_t v_q_4_){
_start:
{
uint64_t v___x_5_; uint8_t v___x_6_; 
v___x_5_ = 20001ULL;
v___x_6_ = lean_uint64_dec_lt(v_q_4_, v___x_5_);
if (v___x_6_ == 0)
{
return v_old_1_;
}
else
{
uint64_t v___x_7_; uint8_t v___x_8_; 
v___x_7_ = 65536ULL;
v___x_8_ = lean_uint64_dec_lt(v_lo_3_, v___x_7_);
if (v___x_8_ == 0)
{
return v_old_1_;
}
else
{
uint64_t v___x_9_; uint8_t v___x_10_; 
v___x_9_ = 281474976710656ULL;
v___x_10_ = lean_uint64_dec_lt(v_hi_2_, v___x_9_);
if (v___x_10_ == 0)
{
return v_old_1_;
}
else
{
uint64_t v___x_11_; uint64_t v___x_12_; uint64_t v___x_13_; uint64_t v_now_14_; uint8_t v___x_15_; 
v___x_11_ = 65535ULL;
v___x_12_ = lean_uint64_mul(v___x_11_, v_hi_2_);
v___x_13_ = lean_uint64_add(v___x_12_, v_hi_2_);
v_now_14_ = lean_uint64_add(v___x_13_, v_lo_3_);
v___x_15_ = lean_uint64_dec_lt(v_now_14_, v_old_1_);
if (v___x_15_ == 0)
{
return v_old_1_;
}
else
{
return v_now_14_;
}
}
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

typedef struct {
    unsigned address, rows, bits, copies, live;
} Table;

typedef struct {
    const char *name;
    Table tables[3];
    unsigned fixed, base, count, feasible, preferred_width;
    uint64_t minimum, runner_up;
} Menu;

static const Menu menus[] = {
    {"loose", {{10,1024,32,1,32}, {16,56384,18,2,18}, {16,56374,956,2,18}},
     116032,177,20480,2817,17351,498976,500000},
    {"tight", {{11,2048,38,1,38}, {17,70592,22,2,22}, {17,70582,1062,2,20}},
     129744,189,25432,2513,19563,594976,597104}
};

static void check(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "SelectSwap check failed (%s)\n", why);
        exit(EXIT_FAILURE);
    }
}

typedef struct {
    uint64_t cost, width;
} Layout;

/* A digit encodes 2 * split + flag. For the two fixed tables of triples,
   the largest power is 2^17 and every intermediate fits in 64 bits. */
static Layout decode(const Menu *menu, unsigned rank) {
    Layout out = {menu->fixed, menu->base};
    unsigned k;
    for (k = 0; k < 3; ++k) {
        const Table *t = &menu->tables[k];
        unsigned digit = rank % (2u * t->address);
        unsigned split = digit / 2u, flag = digit % 2u;
        unsigned depth = t->address - split - 1u;
        uint64_t span = UINT64_C(1) << split;
        uint64_t swaps = (span - 1u) * t->bits, unary = 0;
        unsigned active = depth + (unsigned)(split != 0u && !flag);
        unsigned j;
        rank /= 2u * t->address;
        for (j = 0; j < depth; ++j) {
            span *= 2u;
            unary += (t->rows + span - 1u) / span;
        }
        out.cost += 8u * t->copies * (2u * unary + (2u - flag) * swaps);
        out.width += t->bits + (1u + flag) * swaps + (active > t->live ? active : t->live);
    }
    check(rank == 0u, "layout rank");
    return out;
}

static void sweep(const Menu *menu, int reverse) {
    const unsigned outer = 2u * menu->tables[0].address;
    const unsigned inner = 2u * menu->tables[1].address;
    const unsigned count = outer * inner * 2u * menu->tables[2].address;
    /* (3,true), (6,true), (3,true) are the preferred picks. */
    const Layout witness = decode(menu, 7u + outer * (13u + inner * 7u));
    unsigned i, feasible = 0;
    uint64_t best = UINT64_MAX, second = UINT64_MAX, state = UINT64_MAX;
    check(count == menu->count, "domain");
    check(witness.cost == menu->minimum && witness.width == menu->preferred_width &&
          witness.width <= 20000u, "preferred layout");
    for (i = 0; i < count; ++i) {
        const Layout x = decode(menu, reverse ? count - 1u - i : i);
        state = l_SelectSwap_kernel(state, x.cost >> 16, x.cost & UINT64_C(65535), x.width);
        if (x.width <= 20000u) {
            ++feasible;
            if (x.cost < best) {
                second = best;
                best = x.cost;
            } else if (x.cost > best && x.cost < second) {
                second = x.cost;
            }
        }
        check(state == best, "prefix minimum");
    }
    check(feasible == menu->feasible, "feasible count");
    check(best == menu->minimum && second == menu->runner_up, "two distinct prices");
    if (!reverse)
        printf("{\"menu\":\"%s\",\"layouts\":%u,\"feasible\":%u,\"minimum\":%" PRIu64
               ",\"preferred_width\":%" PRIu64 ",\"next_price\":%" PRIu64 "}\n",
               menu->name, count, feasible, best, witness.width, second);
}

static void boundaries(void) {
    const uint64_t limit = UINT64_C(1) << 48;
    check(l_SelectSwap_kernel(UINT64_MAX, limit - 1u, 65534u, 20000u) == UINT64_MAX - 1u,
          "last improvement");
    check(l_SelectSwap_kernel(10u, limit, 0u, 1u) == 10u, "high field overflow");
    check(l_SelectSwap_kernel(800000u, 0u, 65536u, 1u) == 800000u, "low field overflow");
    check(l_SelectSwap_kernel(800000u, 9u, 5152u, 20001u) == 800000u, "width overflow");
    check(l_SelectSwap_kernel(800000u, 9u, 5152u, 20000u) == 594976u, "width boundary");
    check(l_SelectSwap_kernel(1u, 0u, 0u, 0u) == 0u, "zero offer");
    check(l_SelectSwap_kernel(0u, 0u, 1u, 0u) == 0u, "zero state");
}

int main(int argc, char **argv) {
    size_t i;
    (void)argv;
    if (argc != 1) {
        fputs("Run without arguments.\n", stderr);
        return EXIT_FAILURE;
    }
    boundaries();
    for (i = 0; i < sizeof menus / sizeof menus[0]; ++i) {
        sweep(&menus[i], 0);
        sweep(&menus[i], 1);
    }
    return fflush(stdout) == 0 && !ferror(stdout) ? EXIT_SUCCESS : EXIT_FAILURE;
}
