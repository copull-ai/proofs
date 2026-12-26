/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* An exact check of the integer inequalities in AffineLimit.md.
 * No solver, gate, floating-point operation or input file is used.
 */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>

typedef struct {
    int64_t first, last, b, c, e, price, prefix;
    int split;
    int64_t left_margin, right_margin;
} Cut;

static const Cut cuts[4] = {
    {6007, 12000, -12851947, 915352, 10926, 1001023903, 0, 11,
     INT64_C(5430808704), INT64_C(11375802440246)},
    {6007, 12000, -12851947, 915352, 4223, 1000856454, 321425, 17,
     INT64_C(54168566153), INT64_C(11456436887909)},
    {12000, 34000, -32092426, 2285714, 68130, 1002715696, 0, 0,
     INT64_C(44359138577952), INT64_C(114683193627216)},
    {34000, 125000, -102695764, 7314286, 697647, 1021280683, 0, 0,
     INT64_C(181233980900393), INT64_C(398963151089887)}
};

static const int64_t radii[2][32] = {
    {
        1001211407, 1001159513, 1001110964, 1001065762,
        1001023906, 1000985397, 1000950236, 1000918422,
        1000889956, 1000864838, 1000843069, 1000824648,
        1000809577, 1000797854, 1000789481, 1000784457,
        1000782782, 1000784456, 1000789480, 1000797853,
        1000809575, 1000824647, 1000843067, 1000864836,
        1000889954, 1000918419, 1000950233, 1000985394,
        1001023903, 1001065759, 1001110961, 1001159509
    },
    {
        1001418878, 1001353613, 1001291691, 1001233113,
        1001177879, 1001125989, 1001077445, 1001032247,
        1000990395, 1000951889, 1000916731, 1000884920,
        1000856456, 1000831340, 1000809573, 1000791154,
        1000776084, 1000764362, 1000755990, 1000750966,
        1000749291, 1000750966, 1000755989, 1000764361,
        1000776083, 1000791153, 1000809571, 1000831338,
        1000856454, 1000884917, 1000916728, 1000951886
    }
};

static int64_t square(int64_t x)
{
    return x * x;
}

/* Here all radicands are positive and below 4.84 times 10^18.
 * Every midpoint is at most 2.2 times 10^9.
 */
static int64_t upper_root(int64_t n)
{
    int64_t lo = 0, hi = INT64_C(2200000000);
    if (n <= 0 || n > square(hi)) {
        return -1;
    }
    while (lo + 1 < hi) {
        const int64_t mid = (lo + hi) / 2;
        if (square(mid) < n) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return hi;
}

static int ceiling(int64_t n, int64_t d, int64_t q)
{
    return (q - 1) * d < n && n <= q * d;
}

/* For t <= 125000 the absolute endpoint coordinates after scaling
 * are bounded by 70 million, 1008 million and 1855 million.
 */
static int64_t endpoint(int64_t t, int sign)
{
    const int64_t ux = 14000000, uy = -800 * t, uz = 373920000;
    const int64_t my = 25600 * t;
    const int64_t x = 128 * (31 * ux / 800);
    const int64_t y = 128 * ((31 * uy + sign * my) / 800);
    const int64_t z = 128 * (31 * uz / 800);
    return upper_root(square(x) + square(y) + square(z));
}

static int64_t cap(int64_t t)
{
    const int64_t m = endpoint(t,-1), p = endpoint(t,1);
    if (m < 0 || p < 0) {
        return -1;
    }
    return (10001 * (m + p) + 99199) / 99200;
}

static int64_t scalar(const Cut *cut, int64_t t)
{
    const int64_t ux = 14000000, uy = -800 * t, uz = 373920000;
    const int64_t my = 25600 * t;
    return 37441164 * ux + cut->b * uy + 1000000000 * uz + cut->c * my;
}

static int64_t extremum(const Cut *cut, int k, int64_t z)
{
    if (!cut->split) {
        return z < 0 ? 25000000 : 8000000;
    }
    if (z < 0) {
        return k < 5 ? 20000000 : 22471911;
    }
    return k < cut->split ? 8602151 : 9090910;
}

static int64_t margin(const Cut *cut, int64_t adjust, int64_t t)
{
    return scalar(cut,t) + adjust - cut->price * cap(t);
}

/* Absolute entries in each support vector are below 38 million,
 * 330 million and 1022 million, respectively. All prices are positive,
 * below 1.03 billion. Even a crude bound of 2.2 billion on each
 * absolute residual times 25 million for 32 steps fits int64_t.
 */
static int verify_cut(int index)
{
    const Cut *cut = &cuts[index];
    int64_t adjust = -150000000 * cut->prefix;
    int64_t left, right;
    int k;
    if (cut->prefix < 0 || cut->price <= 0 ||
        (cut->prefix && cut->split != 17)) {
        return 0;
    }
    for (k = 0; k < 32; ++k) {
        const int w = 2 * k - 31;
        const int64_t n = square(37441164) + square(cut->b + w * cut->c)
                         + square(1000000000 + w * cut->e);
        const int64_t r = upper_root(n);
        const int64_t z = cut->price + (k < 12 ? cut->prefix : 0) - r;
        if (r <= 0 || n > square(r) || n <= square(r - 1) ||
            (index < 2 && r != radii[index][k])) {
            return 0;
        }
        adjust += z * extremum(cut,k,z);
    }
    if (cap(cut->first) <= 0 || cap(cut->last) >= 450000000 ||
        cap(cut->first) > cap(cut->last)) {
        return 0;
    }
    left = margin(cut,adjust,cut->first);
    right = margin(cut,adjust,cut->last);
    printf("cut=%d t=[%" PRId64 ",%" PRId64 "] H=[%" PRId64 ",%" PRId64
           "] margin=[%" PRId64 ",%" PRId64 "]\n", index + 1, cut->first,
           cut->last, cap(cut->first), cap(cut->last), left, right);
    if (!index && margin(cut,adjust,6006) != -INT64_C(7262258133)) {
        return 0;
    }
    return left == cut->left_margin && right == cut->right_margin &&
           left > 0 && right > 0;
}

int main(void)
{
    int i;
    if (!ceiling(800000000,93,8602151) || !ceiling(800000000,88,9090910) ||
        !ceiling(2000000000,89,22471911) || 18 * 8602151 <= 150000000 ||
        4 * 25000000 > 150000000 || endpoint(6007,-1) != 1856574747 ||
        endpoint(6007,1) != 1855942862 || cap(6007) != 374283152 ||
        cuts[0].first != 6007 || cuts[0].first != cuts[1].first ||
        cuts[0].last != cuts[1].last || cuts[0].last != cuts[2].first ||
        cuts[2].last != cuts[3].first || cuts[3].last != 125000 ||
        cuts[0].split != 11 || cuts[1].split != 17 ||
        cuts[2].split || cuts[3].split ||
        square(966) * (square(1400) + square(10000) + square(37392)) <=
        square(1000) * square(37392)) {
        return 1;
    }
    for (i = 0; i < 4; ++i) {
        if (!verify_cut(i)) {
            return 1;
        }
    }
    puts("PASS 4 cuts, 128 support radii, 8 endpoint margins, tilt and control");
    return ferror(stdout) ? 1 : 0;
}
