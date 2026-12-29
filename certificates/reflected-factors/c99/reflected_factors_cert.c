/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * SPDX-FileComment: https://github.com/copull-ai/proofs
 */
#include <stddef.h>
#include <stdint.h>

/* The scalar step uses arithmetic modulo 2^64. */
#define LEAN_EXPORT static inline
static inline uint64_t lean_uint64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t lean_uint64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t lean_uint64_shift_left(uint64_t a, uint64_t b) {
    return a << (b & UINT64_C(63));
}
#if defined(__GNUC__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-label"
#endif
LEAN_EXPORT uint64_t l_Reflected_chargeWord(uint64_t v_previous_455_, uint64_t v_outer_456_, uint64_t v_inactive_457_, uint64_t v_active_458_){
_start:
{
uint64_t v___x_459_; uint64_t v___x_460_; uint64_t v___x_461_; uint64_t v___x_462_; uint64_t v___x_463_; uint64_t v___x_464_; 
v___x_459_ = lean_uint64_mul(v_inactive_457_, v_active_458_);
v___x_460_ = lean_uint64_mul(v_outer_456_, v___x_459_);
v___x_461_ = 1ULL;
v___x_462_ = lean_uint64_shift_left(v___x_460_, v___x_461_);
v___x_463_ = lean_uint64_shift_left(v___x_462_, v___x_461_);
v___x_464_ = lean_uint64_add(v_previous_455_, v___x_463_);
return v___x_464_;
}
}
#if defined(__GNUC__)
#pragma GCC diagnostic pop
#endif
#undef LEAN_EXPORT

/* Sixteen base-65536 digits. An out-of-range result fails every comparison. */
enum { N = 16 };
typedef struct { uint16_t d[N]; unsigned overflow; } Wide;

static void deposit(Wide *out, unsigned i, uint64_t value) {
    while (value && i < N) {
        uint64_t t = out->d[i] + (value & UINT64_C(65535));
        out->d[i] = (uint16_t)t;
        value = (value >> 16) + (t >> 16);
        ++i;
    }
    if (value) out->overflow = 1u;
}

static Wide number(uint64_t a) {
    Wide r = {{0}, 0u};
    deposit(&r, 0u, a);
    return r;
}

static Wide add(Wide x, Wide y) {
    unsigned i;
    for (i = 0u; i < N; ++i) deposit(&x, i, y.d[i]);
    x.overflow |= y.overflow;
    return x;
}

static Wide times(Wide x, Wide y) {
    Wide r = {{0}, 0u};
    unsigned i, j;
    r.overflow = x.overflow | y.overflow;
    for (i = 0u; i < N; ++i) {
        if (!x.d[i]) continue;
        for (j = 0u; j < N; ++j)
            deposit(&r, i + j, (uint64_t)x.d[i] * y.d[j]);
    }
    return r;
}

static Wide scale(Wide x, uint64_t a) { return times(x, number(a)); }

static Wide decimal(const char *s) {
    Wide x = number(0u);
    if (!*s) x.overflow = 1u;
    while (*s) {
        if (*s < '0' || *s > '9') { x.overflow = 1u; break; }
        x = scale(x, 10u);
        deposit(&x, 0u, (unsigned)(*s - '0'));
        ++s;
    }
    return x;
}

static int compare(Wide x, Wide y) {
    unsigned i = N;
    if (x.overflow || y.overflow) return 2;
    while (i) {
        --i;
        if (x.d[i] != y.d[i]) return x.d[i] < y.d[i] ? -1 : 1;
    }
    return 0;
}

/* Place values add in a product of digits. Every call starts at zero.
 * The largest product returned is 4 * (65535)^3, below 2^50. */
static Wide charge(uint64_t p, uint64_t z, uint64_t a) {
    Wide out = number(0u);
    unsigned i, j, k;
    for (i = 0u; i < 4u; ++i)
        for (j = 0u; j < 4u; ++j)
            for (k = 0u; k < 4u; ++k) {
                uint64_t x = (uint16_t)(p >> (16u * i));
                uint64_t y = (uint16_t)(z >> (16u * j));
                uint64_t w = (uint16_t)(a >> (16u * k));
                uint64_t v = l_Reflected_chargeWord(0u, x, y, w);
                if (v >= (UINT64_C(1) << 50)) out.overflow = 1u;
                deposit(&out, i + j + k, v);
            }
    return out;
}

typedef struct { uint64_t p, z; } Term;
typedef struct {
    const Term *terms;
    size_t count;
    uint64_t linear, outer, inner, contrast, alpha_num, alpha_den, lower, gap;
    const char *numerator, *denominator;
} Claim;


/* 881 labels. Pairs (P,Z) with positive quadratic sign and 0 < Z < D. */
static const Term terms3[] = {
    {111433ULL, 131072u}, {15086281ULL, 72827u}, {364012ULL, 12896u},
    {19306563ULL, 18012u}, {10424357ULL, 29519u}, {443618ULL, 15250u},
    {8269272ULL, 4904u}, {10098649ULL, 49728u}, {425161ULL, 39502u},
    {10556169ULL, 74351u}, {663777ULL, 62257u}, {3159555ULL, 40583u},
    {1308173ULL, 73974u}, {11971841ULL, 98524u}, {10219493ULL, 69303u},
    {778540ULL, 87058u}, {357891ULL, 4007u}, {15770881ULL, 42304u},
    {6596680ULL, 21927u}, {5843434ULL, 66344u}, {468888ULL, 44639u},
    {536118ULL, 60103u}, {9997738ULL, 73188u}, {335415ULL, 31855u},
    {7655592ULL, 77369u}, {9128500ULL, 101706u}, {11201968ULL, 112240u},
    {755249ULL, 100527u}, {15633837ULL, 73991u}, {938939ULL, 62017u},
    {29839729ULL, 33120u}, {455978ULL, 25092u}, {728906ULL, 52025u},
    {28854873ULL, 99243u}, {1049445ULL, 94857u}, {5138924ULL, 55784u},
    {64135197ULL, 99840u}, {24491507ULL, 94656u}, {958622ULL, 89705u},
    {7042770ULL, 77765u}, {431319ULL, 258u}, {902703ULL, 58800u},
    {260113ULL, 8270u}, {413133ULL, 32111u}, {428774ULL, 55918u},
    {27234445ULL, 60211u}, {5954122ULL, 13375u}, {462922ULL, 34451u},
    {15372365ULL, 41432u}, {489114ULL, 19215u}, {11938149ULL, 31572u},
    {310526ULL, 21364u}, {905785ULL, 85046u}, {21938380ULL, 4083u},
    {13478552ULL, 22301u}, {353771ULL, 13153u}, {486153ULL, 59955u},
    {4044903ULL, 17167u}, {3169992ULL, 38143u}, {23339717ULL, 89626u},
    {2203805ULL, 41584u}, {23976464ULL, 8964u}, {1085885ULL, 93228u},
    {35353989ULL, 96171u}, {26220036ULL, 97739u}, {15657063ULL, 93543u},
    {56053679ULL, 94316u}, {1225436ULL, 91897u}, {1590010ULL, 90701u},
    {82119356ULL, 92650u}, {1305684ULL, 97721u}, {947280ULL, 93577u},
    {5492144ULL, 42421u}, {890386ULL, 86154u}, {481973ULL, 32458u},
    {28632911ULL, 39074u}, {1212406ULL, 82482u}, {22498481ULL, 82821u},
    {743831ULL, 77086u}, {3392228ULL, 18800u}, {12184413ULL, 86687u},
    {233343ULL, 38085u}, {1008855ULL, 27463u}, {337304ULL, 10050u},
    {767391ULL, 64081u}, {1702765ULL, 21205u}, {2597205ULL, 69732u},
    {820389ULL, 84473u}, {1786234ULL, 96121u}, {48723306ULL, 99743u},
    {379365ULL, 4634u}, {16079453ULL, 15418u}, {6629372ULL, 48286u},
    {28924732ULL, 89800u}, {26401754ULL, 36302u}, {504411ULL, 30812u},
    {386947ULL, 44088u}, {13072661ULL, 53412u}, {25913769ULL, 62705u},
    {755904ULL, 58745u}, {437002ULL, 33408u},
};

static const Claim claim3 = {
    terms3, sizeof terms3 / sizeof terms3[0],
    UINT64_C(872362927), UINT64_C(4294967296), UINT64_C(262144),
    UINT64_C(194843326616619), UINT64_C(7861852904830171), UINT64_C(140737488355328),
    UINT64_C(52843795980570), UINT64_C(3018028730845),
    "108825640970636936960", "295147905179352825856"
};

/* 1103 labels. Pairs (P,Z) with positive quadratic sign and 0 < Z < D. */
static const Term terms4[] = {
    {1511585ULL, 2097152u}, {1092182877ULL, 1439765u}, {29425502ULL, 1302470u},
    {420267136ULL, 260763u}, {24851001ULL, 983583u}, {28632556ULL, 1395387u},
    {246460591ULL, 1556264u}, {11526174874ULL, 1561853u}, {1239192607ULL, 1473622u},
    {618056145ULL, 364320u}, {21427151ULL, 265109u}, {45995486ULL, 1254828u},
    {43746202ULL, 1190090u}, {29720159ULL, 1291298u}, {27513163ULL, 1792017u},
    {13719768ULL, 960380u}, {26855699ULL, 1388078u}, {517283783ULL, 1416534u},
    {556683832ULL, 1180300u}, {17941758ULL, 918000u}, {435751702ULL, 913252u},
    {757852470ULL, 1838422u}, {859786696ULL, 1435807u}, {20846753ULL, 687788u},
    {40688504ULL, 865765u}, {1228778438ULL, 945497u}, {18275216ULL, 163401u},
    {14378743ULL, 266445u}, {32903258ULL, 1004675u}, {22858087ULL, 358464u},
    {24507586ULL, 415634u}, {27242234ULL, 1050777u}, {24015412ULL, 306672u},
    {8433130ULL, 204233u}, {1761768149ULL, 902520u}, {953436516ULL, 697444u},
    {494410447ULL, 943928u}, {856443742ULL, 1438319u}, {31631535ULL, 1445651u},
    {26384804ULL, 1225545u}, {19448389ULL, 198983u}, {15372884ULL, 282572u},
    {24869314ULL, 138798u}, {1023944941ULL, 159750u}, {642714053ULL, 840305u},
    {768299417ULL, 985254u}, {147277107ULL, 828550u}, {17338242ULL, 802974u},
    {1718088567ULL, 1482503u}, {825627360ULL, 1402145u}, {30099674ULL, 1421447u},
    {59837662ULL, 1357342u}, {21344991ULL, 879101u}, {1599612058ULL, 519016u},
    {36692402ULL, 492116u}, {14680070ULL, 1122737u}, {30541346ULL, 670073u},
    {1353475169ULL, 691622u}, {1017470743ULL, 1164844u}, {16468206ULL, 886732u},
    {436945149ULL, 341261u}, {105928060ULL, 10568u}, {23198570ULL, 928652u},
    {14913444ULL, 223090u}, {727302697ULL, 1280503u}, {505864369ULL, 1235768u},
    {8115098ULL, 383904u}, {17992975ULL, 997831u}, {343460296ULL, 1071391u},
    {637484387ULL, 1336570u}, {34569338ULL, 1346922u}, {650064078ULL, 1177751u},
    {475640542ULL, 380739u}, {28490705ULL, 898301u}, {770444826ULL, 713768u},
    {18430338ULL, 662568u}, {11065983ULL, 16343u}, {349213309ULL, 804131u},
    {214141057ULL, 318929u}, {1207716587ULL, 533188u}, {27543417ULL, 497746u},
    {155532021ULL, 236926u}, {19453349ULL, 962124u}, {12371441ULL, 860119u},
    {25516396ULL, 995529u}, {24569664ULL, 1085394u}, {28288711ULL, 791758u},
    {20773621ULL, 759034u}, {2368066518ULL, 1427247u}, {37112678ULL, 245206u},
    {1726662039ULL, 254766u}, {5878748ULL, 29568u}, {890984494ULL, 1439576u},
    {282457266ULL, 1128654u}, {27544210ULL, 1251445u}, {28246328ULL, 1286055u},
    {940027240ULL, 1562156u}, {944705342ULL, 1476558u}, {408644889ULL, 1088406u},
    {699939418ULL, 1221178u}, {20988240ULL, 687379u}, {4017277805ULL, 11640u},
    {16678894ULL, 8518u}, {26985199ULL, 790743u}, {1054238097ULL, 839417u},
    {22969400ULL, 640256u}, {10350738ULL, 103198u}, {18391447ULL, 689847u},
    {771855648ULL, 744023u}, {929477516ULL, 1039474u}, {444750144ULL, 617892u},
    {10559703ULL, 369304u}, {12974012ULL, 890886u}, {2410622274ULL, 1560879u},
    {55254026ULL, 1528476u}, {65935070ULL, 1485921u}, {2899783408ULL, 1509772u},
    {817557052ULL, 1364070u}, {19370805ULL, 853228u}, {197367135ULL, 793736u},
    {818862726ULL, 1489202u}, {34630206ULL, 1500335u},
};

static const Claim claim4 = {
    terms4, sizeof terms4 / sizeof terms4[0],
    UINT64_C(55386513876), UINT64_C(274877906944), UINT64_C(4194304),
    UINT64_C(194935326616619), UINT64_C(494218388760395), UINT64_C(8796093022208),
    UINT64_C(53174758501787), UINT64_C(3011367260254),
    "1772738465705812889686460", "4835703278458516698824704"
};

/* C = numerator / denominator. The contrast is already reduced by
 * the tolerance and expressed in units of 10^-13. Both published
 * bounds use 10^-12 units. Test adjacent grid points as well. */
static int dual(const Claim *q) {
    size_t i;
    uint64_t used = q->linear;
    Wide grid = scale(number(q->inner), q->inner);
    Wide cn = scale(grid, q->linear), cd = scale(grid, q->outer);
    Wide target, unit, lhs, rhs, step;
    if (!q->outer || !q->inner || !q->alpha_den || !q->gap ||
        q->linear > q->outer || q->lower == UINT64_MAX) return 1;
    for (i = 0u; i < q->count; ++i) {
        const uint64_t p = q->terms[i].p, z = q->terms[i].z;
        Wide v;
        if (!p || p > q->outer - used || !z || z >= q->inner) return 2;
        used += p;
        v = charge(p, z, q->inner - z);
        if (compare(v, scale(scale(scale(number(4u), p), z), q->inner - z))) return 3;
        cn = add(cn, v);
    }
    if (compare(cn, decimal(q->numerator)) || compare(cd, decimal(q->denominator))) return 4;
    target = scale(cd, q->contrast);
    unit = scale(cn, 10u);
    if (compare(scale(unit, q->lower), target) > 0 ||
        compare(target, scale(unit, q->lower + 1u)) != -1) return 5;
    lhs = scale(scale(cn, UINT64_C(10000000000000)), q->alpha_num);
    rhs = scale(target, q->alpha_den);
    if (compare(rhs, lhs) > 0) return 6;
    step = scale(unit, q->alpha_den);
    if (compare(add(rhs, scale(step, q->gap - 1u)), lhs) != -1 ||
        compare(lhs, add(rhs, scale(step, q->gap))) > 0) return 7;
    return 0;
}

/* Signed checks below use int64_t. The projection uses ternary
 * coordinates, the largest rotation denominator is 13 and the
 * reflection denominator is at most 32. All magnitudes are below 2^30. */
static int64_t tri(unsigned key, unsigned i) {
    const unsigned w[3] = {1u, 3u, 9u};
    return (int64_t)((key / w[i]) % 3u) - 1;
}

static int projection(unsigned u, unsigned x) {
    int64_t n = 0, m[3][3], a[3] = {0}, b[3] = {0}, v = 0;
    unsigned i, j;
    for (i = 0u; i < 3u; ++i) {
        n += tri(u, i) * tri(u, i);
        for (j = 0u; j < 3u; ++j) {
            m[i][j] = tri(x, i) * tri(u, j) + tri(u, i) * tri(x, j);
            a[j] += tri(u, i) * m[i][j];
            b[i] += m[i][j] * tri(u, j);
        }
    }
    for (i = 0u; i < 3u; ++i) v += tri(u, i) * b[i];
    for (i = 0u; i < 3u; ++i)
        for (j = 0u; j < 3u; ++j) {
            int64_t l = tri(u, i), r = tri(u, j);
            if (n*n*m[i][j] - n*(l*a[j] + b[i]*r) + v*l*r != 0) return 8;
        }
    return 0;
}

static int rotations(int64_t c, int64_t s, int64_t k) {
    unsigned i, j;
    if (c*c + s*s != k*k) return 9;
    for (i = 0u; i < 27u; ++i) {
        const int64_t a = tri(i, 0u), b = tri(i, 1u), e = tri(i, 2u);
        const int64_t x = c*a + s*b, y = c*b - s*a;
        for (j = 0u; j < 27u; ++j) {
            const int64_t h = tri(j, 0u), l = tri(j, 1u), f = tri(j, 2u);
            const int64_t m = c*h + s*l, t = c*l - s*h;
            const int64_t actual = s*s*(x+e)*(m+f) + (s*y+c*e)*(s*t+c*f);
            if (actual != k*k*(s*s*(a*h+b*l) + s*(b*f+e*l) + e*f)) return 10;
        }
    }
    return 0;
}

static int reflections(void) {
    int64_t k, z, d;
    for (k = 1; k <= 32; ++k)
        for (z = 0; z <= k; ++z)
            for (d = z-k; d <= k-z; ++d) {
                const int64_t plus = 2*(z-d)*(z-d) - k*k;
                const int64_t minus = 2*(z-d)*(z+d) - (2*z-k)*k;
                const int64_t diff = 2*(z+d)*(z+d) - k*k - plus;
                if (plus + minus != 4*z*z - 2*z*k - 4*z*d) return 11;
                if (2*z == k && plus + minus != -2*d*k) return 12;
                if (diff != 8*z*d || diff > 8*z*(k-z)) return 13;
                if (minus != 2*(z*z-d*d) - (2*z-k)*k) return 14;
            }
    return 0;
}

static int words(void) {
    const uint64_t v[] = {0u, 1u, 2u, 32768u, 65535u, 65536u,
                          (UINT64_C(1) << 60) - 1u, UINT64_MAX};
    unsigned i, j, k, l;
    for (i = 0u; i < 8u; ++i)
        for (j = 0u; j < 8u; ++j)
            for (k = 0u; k < 8u; ++k)
                for (l = 0u; l < 8u; ++l) {
                    const uint64_t t = v[j] * v[k] * v[l];
                    if (l_Reflected_chargeWord(v[i], v[j], v[k], v[l]) !=
                        v[i] + t + t + t + t) return 15;
                }
    return 0;
}

int main(void) {
    unsigned i, j;
    int rc = words();
    if (rc) return rc;
    for (i = 0u; i < 27u; ++i)
        for (j = 0u; j < 27u; ++j)
            if ((rc = projection(i, j)) != 0) return rc;
    if ((rc = rotations(3, 4, 5)) != 0) return rc;
    if ((rc = rotations(-3, 4, 5)) != 0) return rc;
    if ((rc = rotations(5, 12, 13)) != 0) return rc;
    if ((rc = rotations(0, 1, 1)) != 0) return rc;
    if ((rc = reflections()) != 0) return rc;
    if ((rc = dual(&claim3)) != 0) return rc + 20;
    if ((rc = dual(&claim4)) != 0) return rc + 40;
    return 0;
}
