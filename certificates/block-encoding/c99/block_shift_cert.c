/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 */
#include <stddef.h>
#include <stdint.h>

/* One scalar function from Lean 4.36.0, with fixed-width operations. */
#define LEAN_EXPORT static inline
static inline uint8_t lean_uint64_dec_lt(uint64_t a, uint64_t b) { return (uint8_t)(a < b); }
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Encoding_pulse(uint64_t v_a_792_, uint64_t v_b_793_, uint64_t v_f_794_, uint64_t v_g_795_, uint64_t v_z_796_, uint64_t v_p_797_, uint64_t v_u_798_, uint64_t v_t_799_){
_start:
{
uint64_t v___y_801_; uint64_t v___y_802_; uint64_t v___y_803_; uint64_t v___y_804_; uint64_t v___y_805_; uint64_t v___y_806_; uint64_t v___y_807_; uint64_t v___y_808_; uint64_t v___x_872_; uint64_t v___y_874_; uint64_t v___y_875_; uint64_t v___y_876_; uint64_t v___y_877_; uint64_t v___y_878_; uint64_t v___y_879_; uint64_t v___y_880_; uint64_t v___y_884_; uint64_t v___y_885_; uint64_t v___y_886_; uint64_t v___y_887_; uint64_t v___y_888_; uint64_t v___y_889_; uint64_t v___y_893_; uint64_t v___y_894_; uint64_t v___y_895_; uint64_t v___y_896_; uint64_t v___y_897_; uint64_t v___y_901_; uint64_t v___y_902_; uint64_t v___y_903_; uint64_t v___y_904_; uint64_t v___y_908_; uint64_t v___y_909_; uint64_t v___y_910_; uint64_t v___y_914_; uint64_t v___y_915_; uint64_t v___y_919_; uint8_t v___x_922_; 
v___x_872_ = 1ULL;
v___x_922_ = lean_uint64_dec_lt(v_a_792_, v___x_872_);
if (v___x_922_ == 0)
{
v___y_919_ = v___x_872_;
goto v___jp_918_;
}
else
{
uint64_t v___x_923_; 
v___x_923_ = 0ULL;
v___y_919_ = v___x_923_;
goto v___jp_918_;
}
v___jp_800_:
{
uint64_t v_m_809_; uint64_t v___x_810_; uint64_t v___x_811_; uint64_t v___x_812_; uint64_t v___x_813_; uint64_t v___x_814_; uint64_t v_abfg_815_; uint64_t v___x_816_; uint64_t v___x_817_; uint64_t v___x_818_; uint64_t v_l_819_; uint64_t v___x_820_; uint64_t v___x_821_; uint64_t v___x_822_; uint64_t v_r_823_; uint64_t v___x_824_; uint64_t v___x_825_; uint64_t v___x_826_; uint64_t v___x_827_; uint64_t v_w_828_; uint64_t v___x_829_; uint64_t v___x_830_; uint64_t v___x_831_; uint64_t v_flip_832_; uint64_t v___x_833_; uint64_t v___x_834_; uint64_t v___x_835_; uint64_t v_v_836_; uint64_t v___x_837_; uint64_t v___x_838_; uint64_t v___x_839_; uint64_t v___x_840_; uint64_t v_phase_841_; uint64_t v___x_842_; uint64_t v___x_843_; uint64_t v___x_844_; uint64_t v_back_845_; uint64_t v___x_846_; uint64_t v___x_847_; uint64_t v___x_848_; uint64_t v_ea_849_; uint64_t v___x_850_; uint64_t v___x_851_; uint64_t v___x_852_; uint64_t v_eb_853_; uint64_t v___x_854_; uint64_t v___x_855_; uint64_t v___x_856_; uint64_t v_da_857_; uint64_t v___x_858_; uint64_t v___x_859_; uint64_t v___x_860_; uint64_t v_db_861_; uint64_t v___x_862_; uint64_t v___x_863_; uint64_t v___x_864_; uint64_t v___x_865_; uint64_t v___x_866_; uint64_t v___x_867_; uint64_t v___x_868_; uint64_t v___x_869_; uint64_t v___x_870_; uint64_t v___x_871_; 
v_m_809_ = 18446744073709551614ULL;
v___x_810_ = lean_uint64_mul(v___y_804_, v___y_805_);
v___x_811_ = lean_uint64_mul(v___y_801_, v___y_803_);
v___x_812_ = lean_uint64_add(v___x_810_, v___x_811_);
v___x_813_ = lean_uint64_mul(v___x_810_, v___x_811_);
v___x_814_ = lean_uint64_mul(v_m_809_, v___x_813_);
v_abfg_815_ = lean_uint64_add(v___x_812_, v___x_814_);
v___x_816_ = lean_uint64_add(v___y_804_, v___y_803_);
v___x_817_ = lean_uint64_mul(v___y_804_, v___y_803_);
v___x_818_ = lean_uint64_mul(v_m_809_, v___x_817_);
v_l_819_ = lean_uint64_add(v___x_816_, v___x_818_);
v___x_820_ = lean_uint64_add(v___y_805_, v___y_801_);
v___x_821_ = lean_uint64_mul(v___y_805_, v___y_801_);
v___x_822_ = lean_uint64_mul(v_m_809_, v___x_821_);
v_r_823_ = lean_uint64_add(v___x_820_, v___x_822_);
v___x_824_ = lean_uint64_mul(v_l_819_, v_r_823_);
v___x_825_ = lean_uint64_add(v___y_808_, v___x_824_);
v___x_826_ = lean_uint64_mul(v___y_808_, v___x_824_);
v___x_827_ = lean_uint64_mul(v_m_809_, v___x_826_);
v_w_828_ = lean_uint64_add(v___x_825_, v___x_827_);
v___x_829_ = lean_uint64_add(v_w_828_, v_abfg_815_);
v___x_830_ = lean_uint64_mul(v_w_828_, v_abfg_815_);
v___x_831_ = lean_uint64_mul(v_m_809_, v___x_830_);
v_flip_832_ = lean_uint64_add(v___x_829_, v___x_831_);
v___x_833_ = lean_uint64_add(v___y_806_, v_flip_832_);
v___x_834_ = lean_uint64_mul(v___y_806_, v_flip_832_);
v___x_835_ = lean_uint64_mul(v_m_809_, v___x_834_);
v_v_836_ = lean_uint64_add(v___x_833_, v___x_835_);
v___x_837_ = lean_uint64_mul(v___y_802_, v_v_836_);
v___x_838_ = lean_uint64_add(v___y_807_, v___x_837_);
v___x_839_ = lean_uint64_mul(v___y_807_, v___x_837_);
v___x_840_ = lean_uint64_mul(v_m_809_, v___x_839_);
v_phase_841_ = lean_uint64_add(v___x_838_, v___x_840_);
v___x_842_ = lean_uint64_add(v_w_828_, v___x_824_);
v___x_843_ = lean_uint64_mul(v_w_828_, v___x_824_);
v___x_844_ = lean_uint64_mul(v_m_809_, v___x_843_);
v_back_845_ = lean_uint64_add(v___x_842_, v___x_844_);
v___x_846_ = lean_uint64_add(v_l_819_, v___y_803_);
v___x_847_ = lean_uint64_mul(v_l_819_, v___y_803_);
v___x_848_ = lean_uint64_mul(v_m_809_, v___x_847_);
v_ea_849_ = lean_uint64_add(v___x_846_, v___x_848_);
v___x_850_ = lean_uint64_add(v_r_823_, v___y_801_);
v___x_851_ = lean_uint64_mul(v_r_823_, v___y_801_);
v___x_852_ = lean_uint64_mul(v_m_809_, v___x_851_);
v_eb_853_ = lean_uint64_add(v___x_850_, v___x_852_);
v___x_854_ = lean_uint64_add(v_ea_849_, v___y_804_);
v___x_855_ = lean_uint64_mul(v_ea_849_, v___y_804_);
v___x_856_ = lean_uint64_mul(v_m_809_, v___x_855_);
v_da_857_ = lean_uint64_add(v___x_854_, v___x_856_);
v___x_858_ = lean_uint64_add(v_eb_853_, v___y_805_);
v___x_859_ = lean_uint64_mul(v_eb_853_, v___y_805_);
v___x_860_ = lean_uint64_mul(v_m_809_, v___x_859_);
v_db_861_ = lean_uint64_add(v___x_858_, v___x_860_);
v___x_862_ = 65537ULL;
v___x_863_ = 3ULL;
v___x_864_ = lean_uint64_mul(v___x_863_, v_db_861_);
v___x_865_ = lean_uint64_add(v_da_857_, v___x_864_);
v___x_866_ = lean_uint64_mul(v___x_862_, v___x_865_);
v___x_867_ = lean_uint64_add(v_back_845_, v___x_866_);
v___x_868_ = lean_uint64_mul(v___x_862_, v___x_867_);
v___x_869_ = lean_uint64_add(v_phase_841_, v___x_868_);
v___x_870_ = lean_uint64_mul(v___x_862_, v___x_869_);
v___x_871_ = lean_uint64_add(v_v_836_, v___x_870_);
return v___x_871_;
}
v___jp_873_:
{
uint8_t v___x_881_; 
v___x_881_ = lean_uint64_dec_lt(v_t_799_, v___x_872_);
if (v___x_881_ == 0)
{
v___y_801_ = v___y_874_;
v___y_802_ = v___y_875_;
v___y_803_ = v___y_876_;
v___y_804_ = v___y_877_;
v___y_805_ = v___y_878_;
v___y_806_ = v___y_880_;
v___y_807_ = v___y_879_;
v___y_808_ = v___x_872_;
goto v___jp_800_;
}
else
{
uint64_t v___x_882_; 
v___x_882_ = 0ULL;
v___y_801_ = v___y_874_;
v___y_802_ = v___y_875_;
v___y_803_ = v___y_876_;
v___y_804_ = v___y_877_;
v___y_805_ = v___y_878_;
v___y_806_ = v___y_880_;
v___y_807_ = v___y_879_;
v___y_808_ = v___x_882_;
goto v___jp_800_;
}
}
v___jp_883_:
{
uint8_t v___x_890_; 
v___x_890_ = lean_uint64_dec_lt(v_u_798_, v___x_872_);
if (v___x_890_ == 0)
{
v___y_874_ = v___y_884_;
v___y_875_ = v___y_885_;
v___y_876_ = v___y_886_;
v___y_877_ = v___y_887_;
v___y_878_ = v___y_888_;
v___y_879_ = v___y_889_;
v___y_880_ = v___x_872_;
goto v___jp_873_;
}
else
{
uint64_t v___x_891_; 
v___x_891_ = 0ULL;
v___y_874_ = v___y_884_;
v___y_875_ = v___y_885_;
v___y_876_ = v___y_886_;
v___y_877_ = v___y_887_;
v___y_878_ = v___y_888_;
v___y_879_ = v___y_889_;
v___y_880_ = v___x_891_;
goto v___jp_873_;
}
}
v___jp_892_:
{
uint8_t v___x_898_; 
v___x_898_ = lean_uint64_dec_lt(v_p_797_, v___x_872_);
if (v___x_898_ == 0)
{
v___y_884_ = v___y_893_;
v___y_885_ = v___y_897_;
v___y_886_ = v___y_894_;
v___y_887_ = v___y_895_;
v___y_888_ = v___y_896_;
v___y_889_ = v___x_872_;
goto v___jp_883_;
}
else
{
uint64_t v___x_899_; 
v___x_899_ = 0ULL;
v___y_884_ = v___y_893_;
v___y_885_ = v___y_897_;
v___y_886_ = v___y_894_;
v___y_887_ = v___y_895_;
v___y_888_ = v___y_896_;
v___y_889_ = v___x_899_;
goto v___jp_883_;
}
}
v___jp_900_:
{
uint8_t v___x_905_; 
v___x_905_ = lean_uint64_dec_lt(v_z_796_, v___x_872_);
if (v___x_905_ == 0)
{
v___y_893_ = v___y_901_;
v___y_894_ = v___y_904_;
v___y_895_ = v___y_902_;
v___y_896_ = v___y_903_;
v___y_897_ = v___x_872_;
goto v___jp_892_;
}
else
{
uint64_t v___x_906_; 
v___x_906_ = 0ULL;
v___y_893_ = v___y_901_;
v___y_894_ = v___y_904_;
v___y_895_ = v___y_902_;
v___y_896_ = v___y_903_;
v___y_897_ = v___x_906_;
goto v___jp_892_;
}
}
v___jp_907_:
{
uint8_t v___x_911_; 
v___x_911_ = lean_uint64_dec_lt(v_g_795_, v___x_872_);
if (v___x_911_ == 0)
{
v___y_901_ = v___y_910_;
v___y_902_ = v___y_908_;
v___y_903_ = v___y_909_;
v___y_904_ = v___x_872_;
goto v___jp_900_;
}
else
{
uint64_t v___x_912_; 
v___x_912_ = 0ULL;
v___y_901_ = v___y_910_;
v___y_902_ = v___y_908_;
v___y_903_ = v___y_909_;
v___y_904_ = v___x_912_;
goto v___jp_900_;
}
}
v___jp_913_:
{
uint8_t v___x_916_; 
v___x_916_ = lean_uint64_dec_lt(v_f_794_, v___x_872_);
if (v___x_916_ == 0)
{
v___y_908_ = v___y_914_;
v___y_909_ = v___y_915_;
v___y_910_ = v___x_872_;
goto v___jp_907_;
}
else
{
uint64_t v___x_917_; 
v___x_917_ = 0ULL;
v___y_908_ = v___y_914_;
v___y_909_ = v___y_915_;
v___y_910_ = v___x_917_;
goto v___jp_907_;
}
}
v___jp_918_:
{
uint8_t v___x_920_; 
v___x_920_ = lean_uint64_dec_lt(v_b_793_, v___x_872_);
if (v___x_920_ == 0)
{
v___y_914_ = v___y_919_;
v___y_915_ = v___x_872_;
goto v___jp_913_;
}
else
{
uint64_t v___x_921_; 
v___x_921_ = 0ULL;
v___y_914_ = v___y_919_;
v___y_915_ = v___x_921_;
goto v___jp_913_;
}
}
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

/* Four modes. Index 4p+q stands for a dagger at p followed by annihilation at q. */
enum { modes = 4, labels = 16, states = 16 };

typedef struct {
    int c;
    int h[labels];
    int g[labels][labels];
} Hamiltonian;

static unsigned population(unsigned bits) {
    unsigned n = 0u;
    while (bits != 0u) {
        bits &= bits - 1u;
        ++n;
    }
    return n;
}

static int apply(unsigned i, unsigned state, unsigned *out) {
    const unsigned p = 1u << (i / modes), q = 1u << (i % modes);
    const unsigned rest = state & ~q;
    if ((state & q) == 0u || (rest & p) != 0u) return 0;
    *out = rest | p;
    return (population(rest & (q - 1u)) + population(rest & (p - 1u))) % 2u ? -1 : 1;
}

/* Evaluate a column of 2H by acting on an occupation basis vector. */
static void column(const Hamiltonian *h, unsigned state, int out[states]) {
    unsigned i, j;
    for (i = 0u; i < states; ++i) out[i] = 0;
    out[state] = 2*h->c;
    for (j = 0u; j < labels; ++j) {
        unsigned mid = 0u;
        const int right = apply(j, state, &mid);
        if (right == 0) continue;
        out[mid] += 2*h->h[j]*right;
        for (i = 0u; i < labels; ++i) {
            unsigned row = 0u;
            const int left = apply(i, mid, &row);
            out[row] += h->g[i][j]*right*left;
        }
    }
}

static int diagonal(unsigned i, unsigned n) {
    return i / n == i % n;
}

static int entry(unsigned i, unsigned j, unsigned n) {
    const unsigned u = i / n + i % n, v = j / n + j % n;
    return (int)(((u + 3u)*(v + 3u) + u + v) % 13u) - 6;
}

static void shift(const Hamiltonian *h, Hamiltonian *s, const int x[labels],
                  int n, int b, int f) {
    unsigned i, j;
    s->c = h->c - b*n - f*n*n;
    for (i = 0u; i < labels; ++i) {
        const int di = diagonal(i, modes);
        s->h[i] = h->h[i] - n*x[i] + b*di;
        for (j = 0u; j < labels; ++j) {
            const int dj = diagonal(j, modes);
            s->g[i][j] = h->g[i][j] + x[i]*dj + di*x[j] + 2*f*di*dj;
        }
    }
}

static void example(Hamiltonian *h) {
    unsigned i, j;
    h->c = -3;
    for (i = 0u; i < labels; ++i) {
        h->h[i] = entry(i, 2u, modes);
        for (j = 0u; j < labels; ++j) h->g[i][j] = entry(i, j, modes);
    }
}

static int sector(void) {
    Hamiltonian h, s;
    unsigned i, state, test;
    example(&h);
    for (state = 0u; state < states; ++state) {
        int base[states];
        const int n = (int)population(state);
        column(&h, state, base);
        for (test = 0u; test < labels + 2u; ++test) {
            int after[states], x[labels] = {0};
            const int b = test == labels ? 1 : 0;
            const int f = test == labels + 1u ? 1 : 0;
            if (test < labels) x[test] = 1;
            shift(&h, &s, x, n, b, f);
            column(&s, state, after);
            for (i = 0u; i < states; ++i) if (after[i] != base[i]) return 1;
        }
    }
    return 0;
}

/* Check every row on an integral symmetric tensor. All entries have magnitude
   at most six and n is at most 54. Keep the common denominator 2*n*n. */
static int mean_field(unsigned n, int64_t f) {
    int64_t u[54*54], x[54*54], trace = 0;
    const int64_t size = (int64_t)n;
    unsigned i, r;
    for (i = 0u; i < n*n; ++i) {
        u[i] = 0;
        for (r = 0u; r < n; ++r) u[i] += entry(i, r*n + r, n);
        if (diagonal(i, n)) trace += u[i];
    }
    for (i = 0u; i < n*n; ++i)
        x[i] = diagonal(i, n)*(trace - f) - 2*size*u[i];
    for (i = 0u; i < n*n; ++i) {
        const int di = diagonal(i, n);
        int64_t sum = 0;
        for (r = 0u; r < n; ++r) {
            const unsigned j = r*n + r;
            sum += 2*size*size*entry(i, j, n) + x[i] + di*x[j] + 2*f*di;
        }
        if (sum != 0) return 2;
    }
    return 0;
}

/* Fit an unscaled tensor with a nonzero, trace-free residual. The diagonal
   trace of a is n*k. Thus x0 = a+k*d and the fitted column is x0-k*d. */
static int residual(unsigned n) {
    const int k = (int)n - 1;
    int a[54*54], x0[54*54], trace = 0;
    unsigned i, r;
    for (i = 0u; i < n*n; ++i) {
        a[i] = (int)(i / n + i % n);
        x0[i] = a[i] + k*diagonal(i, n);
        if (diagonal(i, n)) trace += x0[i];
    }
    if (trace != 2*k*(int)n) return 13;
    for (i = 0u; i < n*n; ++i) {
        const int di = diagonal(i, n);
        const int xi = x0[i] - k*di;
        int64_t field = 0, rest = 0;
        for (r = 0u; r < n; ++r) {
            const unsigned j = r*n + r;
            const int g = a[i] + di*a[j] + (a[i] - k)*(a[j] - k);
            field += g;
            rest += g - xi - di*(x0[j] - k);
        }
        if (field != (int)n*x0[i] || rest != 0) return 14;
    }
    return 0;
}

/* Each of the sixteen choices has the same magnitude after sign alignment. */
static int orbits(void) {
    const uint64_t weights[] = {0u, 1u, 37u, UINT64_MAX / 16u};
    unsigned distinct, k, i;
    for (distinct = 1u; distinct <= 16u; distinct *= 2u) {
        for (k = 0u; k < 4u; ++k) {
            uint64_t total = 0u, unique = 0u;
            const int64_t w = (int64_t)weights[k];
            for (i = 0u; i < 16u; ++i) {
                const unsigned label = i % distinct;
                const int sign = population(label) % 2u ? -1 : 1;
                const int64_t coeff = sign*w;
                const uint64_t mag = (uint64_t)(coeff < 0 ? -coeff : coeff);
                if (sign*coeff != w) return 3;
                total += mag;
                if (i < distinct) unique += mag;
            }
            if (total != unique*(16u / distinct)) return 4;
            if (total != 16u * weights[k]) return 5;
        }
    }
    return 0;
}

enum { width = 32, depth = 5 };

typedef struct {
    uint64_t word[width], kept[width];
    unsigned control[depth], hits, address, columns, items;
    const unsigned *sign;
} Lookup;

static uint64_t value(unsigned index, unsigned items) {
    return index < items ? UINT64_C(0x9e3779b97f4a7c15)*(index + 1u) : 0u;
}

static void leaf(Lookup *t, unsigned row) {
    unsigned i;
    ++t->hits;
    for (i = 0u; i < t->columns; ++i) {
        const unsigned j = row*t->columns + i;
        t->word[i] ^= t->sign ? t->sign[j] : value(j, t->items);
    }
}

/* Both branches reuse one control. The reverse traversal exchanges their order. */
static void visit(Lookup *t, unsigned active, unsigned first, unsigned span,
                  unsigned level, unsigned back) {
    if (span == 1u) {
        if (active) leaf(t, first);
    } else {
        const unsigned half = span / 2u;
        const unsigned b = (t->address & half) != 0u;
        unsigned *flag = &t->control[level];
        *flag ^= active & (b ^ back ^ 1u);
        visit(t, *flag, first + back*half, half, level + 1u, back);
        *flag ^= active;
        visit(t, *flag, first + (1u - back)*half, half, level + 1u, back);
        *flag ^= active & (b ^ back);
    }
}

static void layer(Lookup *t, unsigned half, unsigned low, unsigned back) {
    unsigned i;
    for (i = 0u; i < half; ++i) {
        uint64_t *a = &t->word[i], *b = &t->word[i + half], *k = &t->kept[i + half];
        *b ^= *a;
        if (back) *a ^= *k;
        if (low & half) *k ^= *b;
        if (!back) *a ^= *k;
        *b ^= *a;
    }
}

static int lookup(unsigned rows, unsigned columns, unsigned items, unsigned address,
                  const unsigned *sign, uint64_t *result) {
    Lookup t = {0};
    const unsigned low = address % columns;
    unsigned i, half;
    t.sign = sign;
    t.columns = columns;
    t.items = items;
    t.address = address / columns;
    visit(&t, 1u, 0u, rows, 0u, 0u);
    if (t.hits != 1u) return 7;
    for (i = 0u; i < depth; ++i) if (t.control[i] != 0u) return 8;
    for (half = columns / 2u; half != 0u; half /= 2u) layer(&t, half, low, 0u);
    if (t.word[0] != (sign ? sign[address] : value(address, items))) return 9;
    if (result) *result = t.word[0];
    for (half = 1u; half < columns; half *= 2u) layer(&t, half, low, 1u);
    visit(&t, 1u, 0u, rows, 0u, 1u);
    if (t.hits != 2u) return 10;
    for (i = 0u; i < depth; ++i) if (t.control[i] != 0u) return 11;
    for (i = 0u; i < width; ++i) if ((t.word[i] | t.kept[i]) != 0u) return 12;
    return 0;
}

/* Each word denotes its nonzero indicator. Exercise all 256 classes
   with four representatives, including a high bit and the largest word. */
static int pulses(void) {
    const uint64_t values[] = {1u, 2u, UINT64_C(0x8000000000000000), UINT64_MAX};
    unsigned i, j, dirty = 0u;
    for (i = 0u; i < 256u; ++i) {
        const unsigned a = i & 1u, b = (i >> 1) & 1u;
        const unsigned f = (i >> 2) & 1u, g = (i >> 3) & 1u;
        const unsigned z = (i >> 4) & 1u, p = (i >> 5) & 1u;
        const unsigned u = (i >> 6) & 1u, t = i >> 7;
        const unsigned v = u ^ t ^ (a & f) ^ (b & g);
        const unsigned phase = p ^ (z & v);
        const unsigned w = (a ^ g) & (b ^ f);
        const uint64_t expected = v + UINT64_C(65537)*(phase + UINT64_C(65537)*t);
        if ((w ^ (a & b) ^ (f & g)) != (v ^ u ^ t)) return 15;
        if (!t && w) ++dirty;
        for (j = 0u; j < 4u; ++j) {
            uint64_t q[8], word;
            unsigned k;
            for (k = 0u; k < 8u; ++k)
                q[k] = (i & (1u << k)) ? values[(k + j) % 4u] : 0u;
            word = l_Encoding_pulse(q[0], q[1], q[2], q[3], q[4], q[5], q[6], q[7]);
            if (word != expected) return 16;
            if ((word < UINT64_C(0x100020001)) != (!t)) return 17;
        }
    }
    return dirty == 32u ? 0 : 18;
}

/* In-place X and CNOT on four bits. Count 4 X and 12 distinct-wire CNOTs.
   A repeated control and target loses the input bit on half the states. */
static unsigned affine(unsigned v, unsigned gate) {
    const unsigned source = gate / modes, target = gate % modes;
    const unsigned b = source == modes ? 1u : (v >> source) & 1u;
    return v ^ (b << target);
}

static int networks(void) {
    unsigned g, v, collisions = 0u, path[16], k = 0u;
    for (g = 0u; g < 20u; ++g) {
        const unsigned self = g / modes == g % modes;
        if (!self) path[k++] = g;
        for (v = 0u; v < states; ++v) {
            const unsigned out = affine(affine(v, g), g);
            if (out != v) {
                if (!self) return 19;
                ++collisions;
            }
        }
    }
    if (k != 16u || collisions != 32u) return 20;
    for (v = 0u; v < states; ++v) {
        unsigned y = v;
        for (g = 0u; g < k; ++g) y = affine(y, path[g]);
        while (g != 0u) y = affine(y, path[--g]);
        if (y != v) return 21;
    }
    return 0;
}

/* Represent 16 times a real matrix as a signed sum of Z^z X^d.
   The transforms below use rows of a Walsh matrix with entries +1 and -1.
   The integer column h[u][v] has input u and output v. */
enum { terms = states * states };

typedef struct {
    int col[states][states];
    int64_t coefficient[terms];
    unsigned sign[terms];
    unsigned skip;
} Expansion;

static int character(unsigned z, unsigned v) {
    return (population(z & v) % 2u != 0u) ? -1 : 1;
}

static int64_t magnitude(int64_t v) {
    return v < 0 ? -v : v;
}

/* Choose two Pauli rows for each term. Cancel the phase from moving
   the first Z mask through the second X mask in the stored sign. */
static void masks(unsigned d, unsigned z, unsigned *r, unsigned *w) {
    *r = (d + 5u*z + 1u) % states;
    *w = (z + 3u*d + 7u) % states;
}

static void expand(const Hamiltonian *h, Expansion *e) {
    unsigned u, j;
    e->skip = terms;
    for (u = 0u; u < states; ++u) column(h, u, e->col[u]);
    for (j = 0u; j < terms; ++j) {
        const unsigned d = j / states, z = j % states;
        unsigned r, w;
        int64_t c = 0;
        for (u = 0u; u < states; ++u)
            c += (int64_t)character(z, u ^ d) * e->col[u][u ^ d];
        masks(d, z, &r, &w);
        e->coefficient[j] = c;
        e->sign[j] = (unsigned)(c < 0) ^ (population(w & (r ^ d)) % 2u);
        if (c != 0 && (e->skip == terms || magnitude(c) < magnitude(e->coefficient[e->skip])))
            e->skip = j;
    }
}

/* Choose a nontrivial representation of the X mask as Af + Bg over F2.
   Decode only the four clean packets and carry the sign across wires. */
static int row(unsigned d, unsigned z, unsigned *state, unsigned *phase) {
    unsigned i, out = 0u;
    for (i = 0u; i < modes; ++i) {
        const unsigned b = (z >> ((i + 1u) % modes)) & 1u;
        const unsigned g = (d >> ((i + 3u) % modes)) & 1u;
        const unsigned a = ((d >> i) & 1u) ^ (b & g);
        const unsigned f = 1u, u = (*state >> i) & 1u;
        const uint64_t q = l_Encoding_pulse(a, b, f, g, (z >> i) & 1u, *phase, u, 0u);
        if (q > 1u && q != 65537u && q != 65538u) return 22;
        *phase = (unsigned)(q >= 65537u);
        out |= (unsigned)(q - 65537u * *phase) << i;
    }
    *state = out;
    return 0;
}

/* The first register is read from the sign table. The other control
   data are the two masks determined by the term index. */
static int basis(const Expansion *e, unsigned u, const int original[states], int inside) {
    int64_t full[states] = {0}, cut[states] = {0}, price = 0, target = 0, error = 0;
    unsigned j;
    for (j = 0u; j < terms; ++j) {
        const unsigned d = j / states, z = j % states;
        const int64_t c = e->coefficient[j];
        unsigned v = u, r, w, p;
        uint64_t sign = 0u;
        int rc = lookup(states, states, terms, j, e->sign, &sign);
        if (rc != 0) return rc;
        p = (unsigned)sign;
        masks(d, z, &r, &w);
        if ((rc = row(r, w, &v, &p)) != 0) return rc;
        if ((rc = row(r ^ d, w ^ z, &v, &p)) != 0) return rc;
        if (v != (u ^ d) || p != ((unsigned)(c < 0) ^ (population(z & v) % 2u))) return 23;
        full[v] += p ? -magnitude(c) : magnitude(c);
        if (j != e->skip) {
            cut[v] += p ? -magnitude(c) : magnitude(c);
            price += magnitude(c);
        }
    }
    for (j = 0u; j < states; ++j) {
        const int64_t h = (int64_t)states * original[j];
        if (full[j] != (int64_t)states * e->col[u][j]) return 24;
        if (inside && (h != full[j] || h - cut[j] != full[j] - cut[j])) return 25;
        target += magnitude(h);
        error += magnitude(full[j] - cut[j]);
    }
    if (error == 0 || error != magnitude(e->coefficient[e->skip])) return 26;
    /* The signs of the physical column form an L1 dual test. Each
       signed permutation column has absolute pairing at most one. */
    if (inside && target - error > price) return 27;
    return 0;
}

static int bridge(void) {
    Hamiltonian h, s;
    Expansion e;
    int x[labels];
    unsigned n, u, i, outside = 0u;
    example(&h);
    for (i = 0u; i < labels; ++i) x[i] = entry(i, 1u, modes);
    for (n = 0u; n <= modes; ++n) {
        shift(&h, &s, x, (int)n, -3, 1);
        expand(&s, &e);
        if (e.skip == terms) return 28;
        for (u = 0u; u < states; ++u) {
            int original[states], rc;
            const int inside = population(u) == n;
            column(&h, u, original);
            for (i = 0u; i < states; ++i)
                if (!inside && original[i] != e.col[u][i]) ++outside;
            if ((rc = basis(&e, u, original, inside)) != 0) return rc;
        }
    }
    return outside != 0u ? 0 : 29;
}

int main(void) {
    unsigned n, rows, cols, a;
    int rc = pulses();
    if (rc != 0) return rc;
    if ((rc = networks()) != 0) return rc;
    if ((rc = bridge()) != 0) return rc;
    rc = sector();
    if (rc != 0) return rc;
    for (n = 1u; n <= 54u; ++n) {
        if ((rc = mean_field(n, 0)) != 0) return rc;
        if ((rc = mean_field(n, -3)) != 0) return rc;
        if ((rc = residual(n)) != 0) return rc;
    }
    if ((rc = orbits()) != 0) return rc;
    for (rows = 1u; rows <= width; rows *= 2u) {
        for (cols = 1u; cols <= width; cols *= 2u) {
            const unsigned size = rows*cols;
            for (a = 0u; a < size; ++a) {
                if ((rc = lookup(rows, cols, size, a, NULL, NULL)) != 0) return rc;
                if ((rc = lookup(rows, cols, size - cols/2u - 1u, a, NULL, NULL)) != 0) return rc;
            }
        }
    }
    return 0;
}
