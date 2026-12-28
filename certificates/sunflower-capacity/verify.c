/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
#include <stdint.h>
#include <stddef.h>
#include <limits.h>
#if __STDC_HOSTED__
#include <stdio.h>
#endif

#if UINT_MAX < 4294967295U
#error An unsigned integer must hold 32 bits
#endif

static const uint16_t set_H[] = {
    31u, 47u, 55u, 59u, 61u, 62u, 75u, 77u, 85u, 86u,
    90u, 99u, 102u, 108u, 113u, 120u, 135u, 142u, 147u, 153u,
    156u, 165u, 169u, 170u, 178u, 180u, 192u,
};
static const uint16_t set_Q[] = {
    127u, 223u, 233u, 254u, 285u, 375u, 379u, 431u, 443u, 446u,
    463u, 466u, 487u, 501u, 508u, 570u, 583u, 637u, 671u, 687u,
    701u, 731u, 750u, 755u, 757u, 758u, 815u, 823u, 859u, 862u,
    875u, 877u, 886u, 892u, 919u, 926u, 932u, 947u, 953u, 973u,
    974u, 981u, 985u, 995u, 1002u, 1016u,
};
static const uint16_t set_Y[] = {
    63u, 111u, 187u, 189u, 215u, 221u, 231u, 243u, 250u, 318u,
    335u, 343u, 350u, 365u, 377u, 378u, 407u, 411u, 429u, 437u,
    438u, 459u, 473u, 476u, 486u, 490u, 492u, 497u, 543u, 567u,
    605u, 606u, 619u, 622u, 627u, 633u, 679u, 683u, 694u, 700u,
    715u, 717u, 726u, 730u, 741u, 748u, 760u, 783u, 795u, 814u,
    821u, 825u, 828u, 851u, 853u, 869u, 870u, 882u, 903u, 909u,
    922u, 924u, 937u, 938u, 946u, 963u, 966u, 980u, 993u, 1008u,
};
static const uint16_t set_D[] = {
    116u, 142u, 291u, 657u, 840u,
};
static const uint16_t set_X[] = {
    14u, 35u, 52u, 84u, 100u, 112u, 134u, 138u, 140u, 145u,
    259u, 289u, 290u, 328u, 529u, 584u, 641u, 656u, 776u, 832u,
};
static const uint16_t set_V[] = {
    14u, 35u, 52u, 63u, 84u, 100u, 111u, 112u, 116u, 134u,
    138u, 140u, 142u, 145u, 187u, 189u, 215u, 221u, 231u, 243u,
    250u, 259u, 289u, 290u, 291u, 318u, 328u, 335u, 343u, 350u,
    365u, 377u, 378u, 407u, 411u, 429u, 437u, 438u, 459u, 473u,
    476u, 486u, 490u, 492u, 497u, 529u, 543u, 567u, 584u, 605u,
    606u, 619u, 622u, 627u, 633u, 641u, 656u, 657u, 679u, 683u,
    694u, 700u, 715u, 717u, 726u, 730u, 741u, 748u, 760u, 776u,
    783u, 795u, 814u, 821u, 825u, 828u, 832u, 840u, 851u, 853u,
    869u, 870u, 882u, 903u, 909u, 922u, 924u, 937u, 938u, 946u,
    963u, 966u, 980u, 993u, 1008u,
};
static const uint16_t cap_A[] = {
    14u, 16u, 23u, 25u, 32u, 34u, 46u, 47u, 48u, 51u,
    59u, 61u, 64u, 65u, 66u, 69u, 86u, 88u, 93u, 96u,
    102u, 105u, 109u, 110u, 126u, 136u, 137u, 144u, 167u, 169u,
    174u, 177u, 183u, 186u, 190u, 191u, 207u, 217u, 218u, 225u,
    248u, 250u, 255u, 258u, 264u, 267u, 271u, 272u, 288u, 298u,
    299u, 306u, 491u, 493u, 498u, 501u, 507u, 510u, 514u, 515u,
    531u, 541u, 542u, 549u, 1093u, 1094u, 1096u, 1097u, 1102u, 1106u,
    1120u, 1124u, 1129u, 1130u, 1132u, 1133u, 1135u, 1136u, 1137u, 1140u,
    1143u, 1152u, 1161u, 1174u, 1178u, 1188u, 1210u, 1214u, 1297u, 1298u,
    1299u, 1302u, 1305u, 1314u, 1323u, 1336u, 1340u, 1350u, 1372u, 1376u,
    1417u, 1418u, 1420u, 1421u, 1426u, 1430u, 1444u, 1448u, 1453u, 1454u,
    1456u, 1457u, 1822u, 1823u, 1825u, 1826u, 1831u, 1835u, 1849u, 1853u,
    1858u, 1859u, 1861u, 1862u, 1864u, 1865u, 1866u, 1869u, 1872u, 1881u,
    1890u, 1903u, 1907u, 1917u, 1939u, 1943u, 2026u, 2027u, 2028u, 2031u,
    2034u, 2043u, 2052u, 2065u, 2069u, 2079u, 2101u, 2105u, 2146u, 2147u,
    2149u, 2150u, 2155u, 2159u, 2173u, 2177u, 2182u, 2183u, 2185u, 2186u,
};
static const uint16_t cap_B[] = {
    338u, 340u, 347u, 349u, 356u, 358u, 370u, 371u, 372u, 375u,
    383u, 385u, 388u, 389u, 390u, 393u, 419u, 421u, 428u, 430u,
    437u, 439u, 451u, 452u, 453u, 456u, 464u, 466u, 469u, 470u,
    471u, 474u, 581u, 583u, 590u, 592u, 599u, 601u, 613u, 614u,
    615u, 618u, 626u, 628u, 631u, 632u, 633u, 636u, 662u, 664u,
    671u, 673u, 680u, 682u, 694u, 695u, 696u, 699u, 707u, 709u,
    712u, 713u, 714u, 717u, 743u, 745u, 752u, 754u, 761u, 763u,
    775u, 776u, 777u, 780u, 788u, 790u, 793u, 794u, 795u, 798u,
    815u, 817u, 820u, 821u, 829u, 830u, 840u, 843u, 855u, 867u,
    870u, 873u, 896u, 898u, 901u, 902u, 910u, 911u, 921u, 924u,
    936u, 948u, 951u, 954u, 977u, 979u, 982u, 983u, 991u, 992u,
    1002u, 1005u, 1017u, 1029u, 1032u, 1035u, 1220u, 1222u, 1225u, 1226u,
    1234u, 1235u, 1245u, 1248u, 1260u, 1272u, 1275u, 1278u, 1472u, 1474u,
    1481u, 1483u, 1490u, 1492u, 1504u, 1505u, 1506u, 1509u, 1517u, 1519u,
    1522u, 1523u, 1524u, 1527u, 1544u, 1546u, 1549u, 1550u, 1558u, 1559u,
    1569u, 1572u, 1584u, 1596u, 1599u, 1602u, 1625u, 1627u, 1630u, 1631u,
    1639u, 1640u, 1650u, 1653u, 1665u, 1677u, 1680u, 1683u, 1706u, 1708u,
    1711u, 1712u, 1720u, 1721u, 1731u, 1734u, 1746u, 1758u, 1761u, 1764u,
    1949u, 1951u, 1954u, 1955u, 1963u, 1964u, 1974u, 1977u, 1989u, 2001u,
    2004u, 2007u,
};
static const uint32_t literal_pairs[] = {
    183u, 366u, 479u, 507u, 509u, 639u, 732u, 751u, 763u, 831u,
    863u, 881u, 907u, 957u, 958u, 983u, 999u, 1005u, 1014u, 1018u,
    244736u, 490496u, 519168u, 521216u, 653312u, 781312u, 850944u, 881664u, 957440u, 979968u,
    980992u, 1002496u, 1029120u, 1038336u, 1042432u,
};
typedef struct {
    unsigned left, right;
    unsigned order[7], hops[7];
} wiring;

typedef struct {
    uint64_t p, q;
    uint64_t dimension;
    uint64_t vector[4];
} lower;

static const uint64_t precision = UINT64_C(100000000000);
static const wiring routes[] = {
    {6u, 0u, {0u, 1u, 2u, 3u, 5u, 4u, 6u},
     {33u, 33u, 33u, 33u, 30u, 33u, 33u}},
    {0u, 6u, {0u, 1u, 2u, 3u, 5u, 6u, 4u},
     {24u, 24u, 24u, 24u, 24u, 24u, 24u}},
    {0u, 6u, {0u, 1u, 2u, 3u, 5u, 6u, 4u},
     {21u, 21u, 21u, 21u, 21u, 21u, 21u}},
};
static const uint64_t basis[][4] = {
    {UINT64_C(65300110801), UINT64_C(29106638535), UINT64_C(54669860205), UINT64_C(53430676707)},
    {UINT64_C(64141331622), UINT64_C(40223445867), UINT64_C(57213259780), UINT64_C(35823445727)},
    {UINT64_C(51978277464), UINT64_C(30880591653), UINT64_C(73338395378), UINT64_C(51978277464)},
    {UINT64_C(46389570093), UINT64_C(33818966583), UINT64_C(72963373388), UINT64_C(53095541160)},
    {UINT64_C(41703268646), UINT64_C(36784603362), UINT64_C(66182466325), UINT64_C(58242070048)},
};
static const uint64_t middle[16] = {
    UINT64_C(70000000000), UINT64_C(10454703106), UINT64_C(0), UINT64_C(0),
    UINT64_C(3000000000), UINT64_C(70000000000), UINT64_C(0), UINT64_C(8000000000),
    UINT64_C(0), UINT64_C(2000000000), UINT64_C(70000000000), UINT64_C(3000000000),
    UINT64_C(2000000000), UINT64_C(0), UINT64_C(10454703106), UINT64_C(70000000000),
};
static const lower claim[] = {
    {UINT64_C(2227351553), UINT64_C(1000000000), UINT64_C(8208),
     {UINT64_C(1000000000), UINT64_C(891493861)}},
    {UINT64_C(79341755339), UINT64_C(1000000000), UINT64_C(1),
     {UINT64_C(1000000000000), UINT64_C(893545731971), UINT64_C(405954066543), UINT64_C(668410701579)}},
    {UINT64_C(15749384658), UINT64_C(10000000000), UINT64_C(592704),
     {UINT64_C(1000000000), UINT64_C(1584852756)}},
};

#define COUNT(x) (sizeof(x) / sizeof((x)[0]))
#define NEED(c) do { if (!(c)) return 0; } while (0)
#define RADIX UINT64_C(1000000000)
#define LETTERS 95u
#define QUEUE 12288u
#define BITS 10u
#define MAX_NODES (BITS * LETTERS + 2u)
#define DIGITS 1024u

#ifndef PETAL_EQ
static uint64_t eq_pairwise(uint64_t a, uint64_t b, uint64_t c)
{
    return (uint64_t)(((a & b) == (a & c)) && ((a & c) == (b & c)));
}
#define PETAL_EQ eq_pairwise
#endif

#ifndef PETAL_NEXT
static uint64_t possible(uint64_t a, uint64_t b, uint64_t c)
{
    uint64_t r = 0u;
    unsigned i;
    for (i = 0u; i < 8u; ++i) {
        unsigned x = i >> 2, y = (i >> 1) & 1u, z = i & 1u;
        if ((((a >> x) & (b >> y) & (c >> z)) & 1u) &&
            (x + y + z != 2u)) r |= UINT64_C(1) << i;
    }
    return r;
}
#define PETAL_NEXT possible
#endif

#ifndef PETAL_MAC
#define PETAL_MAC(x,y,z) ((uint64_t)(x) * (uint64_t)(y) + (uint64_t)(z))
#endif

static unsigned bit(uint32_t w, unsigned i)
{
    return (unsigned)((w >> i) & 1u);
}

static unsigned size_of_set(uint32_t w)
{
    unsigned n = 0u;
    while (w) {
        w &= w - 1u;
        ++n;
    }
    return n;
}

static int projected(unsigned x, unsigned y, unsigned z)
{
    unsigned v;
    if (x >= 5u || y >= 5u || z >= 5u) return 0;
    if (x == y && y == z) return 1;
    v = (1u << (2u*x)) + (1u << (2u*y)) + (1u << (2u*z));
    return v == 21u || v == 33u || v == 321u || v == 513u ||
           v == 36u || v == 288u || v == 528u || v == 576u;
}

typedef struct {
    uint16_t child[2];
    uint16_t item;
} vertex;

typedef struct {
    uint16_t i, j, k;
} triple;

typedef struct {
    vertex nodes[MAX_NODES];
    triple page[2][QUEUE];
} workspace;

static void clear_node(vertex *v)
{
    v->child[0] = 0u;
    v->child[1] = 0u;
    v->item = 0u;
}

static unsigned available(const vertex *v)
{
    return (unsigned)(v->child[0] != 0u) + 2u * (unsigned)(v->child[1] != 0u);
}

static int trie(const uint32_t *mask, unsigned n, unsigned bits, unsigned wanted,
                workspace *space)
{
    unsigned d, i, j, k, used = 1u, size = 1u, page = 0u, defects = 0u, direct = 0u;
    vertex *node = space->nodes;
    NEED(n && n <= LETTERS && bits <= BITS);
    clear_node(&node[1]);
    for (i = 0u; i < n; ++i) {
        uint16_t p = 1u;
        NEED(mask[i] < (UINT32_C(1) << bits));
        NEED(i == 0u || mask[i-1u] < mask[i]);
        for (d = bits; d != 0u; --d) {
            unsigned b = bit(mask[i], d-1u);
            if (!node[p].child[b]) {
                NEED(used + 1u < MAX_NODES);
                ++used;
                clear_node(&node[used]);
                node[p].child[b] = (uint16_t)used;
            }
            p = node[p].child[b];
        }
        node[p].item = (uint16_t)i;
    }
    space->page[0][0].i = 1u;
    space->page[0][0].j = 1u;
    space->page[0][0].k = 1u;
    for (d = 0u; d < bits; ++d) {
        unsigned count = 0u;
        for (i = 0u; i < size; ++i) {
            const triple *p = &space->page[page][i];
            const vertex *a = &node[p->i], *b = &node[p->j], *c = &node[p->k];
            uint64_t next = PETAL_NEXT(available(a), available(b), available(c));
            NEED((next & ~UINT64_C(151)) == 0u);
            for (j = 0u; j < 8u; ++j) {
                unsigned x = j >> 2, y = (j >> 1) & 1u, z = j & 1u;
                triple *q;
                if (((next >> j) & 1u) == 0u) continue;
                if ((p->i == p->j && x > y) || (p->j == p->k && y > z)) continue;
                NEED(count < QUEUE);
                q = &space->page[page^1u][count++];
                q->i = a->child[x];
                q->j = b->child[y];
                q->k = c->child[z];
                NEED(q->i && q->j && q->k);
            }
        }
        page ^= 1u;
        size = count;
    }
    for (i = 0u; i < size; ++i) {
        const triple *p = &space->page[page][i];
        unsigned a = node[p->i].item, b = node[p->j].item, c = node[p->k].item;
        NEED(a <= b && b <= c && c < n && PETAL_EQ(mask[a],mask[b],mask[c]) == 1u);
        if (a != c) ++defects;
    }
    for (i = 0u; i < n; ++i)
        for (j = i; j < n; ++j)
            for (k = j; k < n; ++k)
                if ((mask[i] & mask[j]) == (mask[j] & mask[k]) &&
                    (mask[j] & mask[k]) == (mask[i] & mask[k])) ++direct;
    return defects == wanted && size == n + defects && size == direct;
}

static int family(const uint16_t *f, size_t count, unsigned bits, unsigned wanted,
                  workspace *space)
{
    uint32_t buf[LETTERS];
    size_t i;
    NEED(count <= LETTERS);
    for (i = 0u; i < count; ++i) buf[i] = f[i];
    return trie(buf, (unsigned)count, bits, wanted, space);
}

static int binary_families(workspace *space)
{
    NEED(COUNT(set_H) == 27u);
    NEED(COUNT(set_Q) == 46u && COUNT(set_Y) == 70u && COUNT(set_D) == 5u);
    NEED(COUNT(set_X) == 20u && COUNT(set_V) == 95u);
    NEED(COUNT(literal_pairs) == 35u);
    NEED(COUNT(cap_A) == 160u && COUNT(cap_B) == 192u);
    NEED(family(set_H, COUNT(set_H), 8u, 0u, space));
    NEED(family(set_Q, COUNT(set_Q), 10u, 0u, space));
    NEED(family(set_Y, COUNT(set_Y), 10u, 0u, space));
    NEED(family(set_D, COUNT(set_D), 10u, 0u, space));
    NEED(family(set_X, COUNT(set_X), 10u, 20u, space));
    NEED(family(set_V, COUNT(set_V), 10u, 530u, space));
    return 1;
}

static unsigned third(unsigned x, unsigned y)
{
    unsigned place = 1u, z = 0u;
    while (place < 2187u) {
        z += place * ((6u - x%3u - y%3u) % 3u);
        place *= 3u;
        x /= 3u;
        y /= 3u;
    }
    return z;
}

static int ternary_caps(void)
{
    uint8_t tag[2187];
    unsigned i, j;
    for (i = 0u; i < 2187u; ++i) tag[i] = 0u;
    for (i = 0u; i < COUNT(cap_A); ++i) {
        unsigned x = cap_A[i];
        NEED(x < 2187u && !tag[x]);
        tag[x] = 1u;
    }
    for (i = 0u; i < COUNT(cap_B); ++i) {
        unsigned x = cap_B[i];
        NEED(x < 2187u && !tag[x]);
        tag[x] = 2u;
    }
    for (i = 0u; i < 2187u; ++i) {
        if (!tag[i]) continue;
        for (j = i; j < 2187u; ++j) {
            unsigned k;
            if (tag[i] != tag[j]) continue;
            k = third(i,j);
            NEED(i == j || tag[k] != tag[i]);
            NEED(tag[i] != 1u || tag[k] != 2u);
        }
    }
    return 1;
}

static int contains(const uint16_t *f, size_t n, unsigned x)
{
    size_t i;
    for (i = 0u; i < n; ++i) if (f[i] == x) return 1;
    return 0;
}

static int projections(void)
{
    unsigned lab[1024], colour[1024], numbers[5] = {0u}, classes[4] = {0u};
    unsigned i, j, k;
    for (i = 0u; i < 1024u; ++i) {
        lab[i] = 5u;
        colour[i] = 0u;
    }
    for (i = 0u; i < COUNT(set_Y); ++i) {
        unsigned a = set_Y[i];
        NEED(size_of_set(a) == 6u && lab[a] == 5u);
        lab[a] = 0u;
    }
    for (i = 0u; i < COUNT(set_D); ++i) {
        unsigned a = set_D[i];
        NEED(size_of_set(a) == 4u && lab[a] == 5u);
        lab[a] = i < 2u ? 1u : 3u;
    }
    for (i = 0u; i < COUNT(set_D); ++i)
        for (j = 0u; j < COUNT(set_D); ++j) {
            unsigned u;
            if (i == j) continue;
            u = (unsigned)set_D[i] & ~(unsigned)set_D[j];
            NEED(size_of_set(u) == 3u && lab[u] == 5u);
            NEED(contains(set_X,COUNT(set_X),u));
            lab[u] = i < 2u ? 2u : 4u;
            if (i >= 2u && j >= 2u) colour[u] = i-1u;
        }
    for (i = 0u; i < COUNT(set_V); ++i) {
        unsigned a = set_V[i];
        NEED(lab[a] < 5u);
        ++numbers[lab[a]];
        if (lab[a] == 4u) ++classes[colour[a]];
    }
    NEED(numbers[0] == 70u && numbers[1] == 2u && numbers[2] == 8u);
    NEED(numbers[3] == 3u && numbers[4] == 12u && classes[0] == 6u);
    for (i = 1u; i < 4u; ++i) NEED(classes[i] == 2u);
    for (i = 0u; i < COUNT(set_V); ++i)
        for (j = i; j < COUNT(set_V); ++j)
            for (k = j; k < COUNT(set_V); ++k) {
                unsigned a = set_V[i], b = set_V[j], c = set_V[k];
                unsigned x = lab[a], y = lab[b], z = lab[c];
                if (i == k || !PETAL_EQ(a,b,c)) continue;
                NEED(projected(x,y,z));
                if (x == y && y == z) {
                    unsigned p = colour[a], q = colour[b], r = colour[c];
                    NEED(x == 4u && p && q && r && p != q && p != r && q != r);
                }
            }
    return 1;
}

typedef struct {
    const uint16_t *letters;
    size_t length;
} alphabet;

static int possible_letters(const alphabet *a, const alphabet *b, const alphabet *c)
{
    size_t i, j, k;
    for (i = 0u; i < a->length; ++i)
        for (j = 0u; j < b->length; ++j)
            for (k = 0u; k < c->length; ++k)
                if (PETAL_EQ(a->letters[i],b->letters[j],c->letters[k])) return 1;
    return 0;
}

static int leaf_relations(void)
{
    alphabet pools[38];
    uint16_t single[36];
    unsigned tag[62][2], top[62], i, j, k;
    uint8_t allow[38][38][38];
    pools[0].letters = set_V;
    pools[0].length = COUNT(set_V);
    pools[1].letters = set_Q;
    pools[1].length = COUNT(set_Q);
    for (i = 0u; i < 27u; ++i) {
        top[i] = set_H[i] & 63u;
        tag[i][0] = bit(set_H[i],6u);
        tag[i][1] = bit(set_H[i],7u);
    }
    single[0] = 0u;
    for (i = 0u; i < 35u; ++i) {
        uint32_t v = literal_pairs[i];
        unsigned a = v & 1023u, b = v >> 10;
        NEED(b < 1024u && (a == 0u) != (b == 0u));
        for (j = 0u; j < i; ++j) NEED(v != literal_pairs[j]);
        single[i+1u] = (uint16_t)(a+b);
        tag[27u+i][0] = a ? i+3u : 2u;
        tag[27u+i][1] = b ? i+3u : 2u;
        top[27u+i] = 0u;
    }
    for (i = 0u; i < 36u; ++i) {
        pools[i+2u].letters = &single[i];
        pools[i+2u].length = 1u;
    }
    for (i = 0u; i < 38u; ++i)
        for (j = 0u; j < 38u; ++j)
            for (k = 0u; k < 38u; ++k)
                allow[i][j][k] = (uint8_t)possible_letters(&pools[i],&pools[j],&pools[k]);
    NEED(!allow[1][1][0]);
    for (i = 0u; i < 62u; ++i)
        for (j = i; j < 62u; ++j)
            for (k = j; k < 62u; ++k)
                if (i != k && PETAL_EQ(top[i],top[j],top[k]))
                    NEED(!allow[tag[i][0]][tag[j][0]][tag[k][0]] ||
                         !allow[tag[i][1]][tag[j][1]][tag[k][1]]);
    return 1;
}

typedef struct {
    unsigned used;
    uint32_t limb[DIGITS];
} natural;

static void from_word(natural *a, uint64_t x)
{
    a->used = 0u;
    while (x) {
        a->limb[a->used++] = (uint32_t)(x % RADIX);
        x /= RADIX;
    }
}

static void assign(natural *dst, const natural *src)
{
    unsigned i;
    dst->used = src->used;
    for (i = 0u; i < src->used; ++i) dst->limb[i] = src->limb[i];
}

static int order(const natural *a, const natural *b)
{
    unsigned i = a->used;
    if (i != b->used) return i < b->used ? -1 : 1;
    while (i) {
        --i;
        if (a->limb[i] != b->limb[i]) return a->limb[i] < b->limb[i] ? -1 : 1;
    }
    return 0;
}

static int accumulate(natural *a, const natural *b, uint32_t w)
{
    unsigned i;
    uint64_t c = 0u;
    if (!w) return 1;
    for (i = 0u; i < b->used || c; ++i) {
        NEED(i < DIGITS);
        if (i < b->used) c = PETAL_MAC(b->limb[i],w,c);
        if (i < a->used) c += a->limb[i];
        a->limb[i] = (uint32_t)(c % RADIX);
        c /= RADIX;
    }
    if (a->used < i) a->used = i;
    return 1;
}

static int scale(natural *a, uint32_t w)
{
    unsigned i;
    uint64_t c = 0u;
    if (!w) {
        a->used = 0u;
        return 1;
    }
    for (i = 0u; i < a->used; ++i) {
        c = PETAL_MAC(a->limb[i],w,c);
        a->limb[i] = (uint32_t)(c % RADIX);
        c /= RADIX;
    }
    while (c) {
        NEED(a->used < DIGITS);
        a->limb[a->used++] = (uint32_t)(c % RADIX);
        c /= RADIX;
    }
    return 1;
}

static int multiply(natural *z, const natural *a, const natural *b)
{
    unsigned i, j;
    NEED(z != a && z != b);
    if (!a->used || !b->used) {
        z->used = 0u;
        return 1;
    }
    NEED(a->used + b->used <= DIGITS);
    z->used = a->used + b->used;
    for (i = 0u; i < z->used; ++i) z->limb[i] = 0u;
    for (i = 0u; i < a->used; ++i) {
        uint64_t c = 0u;
        for (j = 0u; j < b->used; ++j) {
            uint64_t t = PETAL_MAC(a->limb[i],b->limb[j],c + z->limb[i+j]);
            z->limb[i+j] = (uint32_t)(t % RADIX);
            c = t / RADIX;
        }
        z->limb[i+b->used] = (uint32_t)c;
    }
    if (z->limb[z->used-1u] == 0u) --z->used;
    return 1;
}

static int repeat_factor(natural *a, const natural *b, unsigned k)
{
    natural z;
    NEED(a != b);
    while (k) {
        NEED(multiply(&z,a,b));
        assign(a,&z);
        --k;
    }
    return 1;
}

static unsigned port(uint32_t x, unsigned first, unsigned last)
{
    return 2u*bit(x,first) + (1u-bit(x,last));
}

static int remove_amount(natural *a, const natural *b)
{
    unsigned i;
    uint64_t borrow = 0u;
    NEED(a != b && order(a,b) >= 0);
    for (i = 0u; i < b->used || borrow; ++i) {
        uint64_t v = borrow;
        NEED(i < a->used);
        if (i < b->used) v += b->limb[i];
        borrow = (uint64_t)(v > a->limb[i]);
        a->limb[i] = (uint32_t)(a->limb[i]+borrow*RADIX-v);
    }
    while (a->used && a->limb[a->used-1u] == 0u) --a->used;
    return 1;
}

static int by_word(natural *a, uint64_t w)
{
    natural t;
    if (w <= UINT32_MAX) return scale(a,(uint32_t)w);
    from_word(&t,w);
    return repeat_factor(a,&t,1u);
}

static int by_power(natural *a, uint64_t w, unsigned n)
{
    natural t;
    from_word(&t,w);
    return repeat_factor(a,&t,n);
}

static int exact_floor(const natural *a, const natural *b, uint64_t q)
{
    natural v;
    NEED(b->used != 0u);
    assign(&v,b);
    NEED(by_word(&v,q) && order(&v,a) <= 0);
    NEED(accumulate(&v,b,1u));
    return order(a,&v) < 0;
}

static unsigned release_group(unsigned x)
{
    if (x == 192u) return 192u;
    return x < 64u && size_of_set(x) == 5u ? 255u ^ x : 0u;
}

static int compatible_ports(void)
{
    unsigned profile[9] = {0u};
    unsigned i, j, k;
    for (i = 0u; i < COUNT(set_H); ++i)
        for (j = i; j < COUNT(set_H); ++j)
            for (k = j; k < COUNT(set_H); ++k) {
                unsigned a = set_H[i], b = set_H[j], c = set_H[k];
                unsigned x = release_group(a), y = release_group(b), z = release_group(c);
                unsigned common = a & b & c;
                unsigned two = ((a & b) | (b & c) | (c & a)) & ~common;
                unsigned one = (a ^ b ^ c) & ~common;
                if (i == k) continue;
                if (one & x) two &= ~x;
                if (one & y) two &= ~y;
                if (one & z) two &= ~z;
                NEED(two != 0u && two <= 255u);
                ++profile[size_of_set(two)];
            }
    return profile[1] == 590u && profile[2] == 1066u && profile[3] == 1090u &&
           profile[4] == 575u && profile[5] == 246u && profile[6] == 60u;
}

typedef struct {
    unsigned src, dst, label;
} transition;

static const transition edges[] = {
    {0u,0u,0u}, {1u,1u,0u}, {2u,2u,0u}, {3u,3u,0u},
    {2u,1u,1u}, {3u,0u,1u}, {1u,3u,2u}, {1u,0u,3u},
    {2u,3u,3u}, {0u,1u,4u}, {3u,2u,4u}
};

static int closure(void)
{
    unsigned char live[4][4][4] = {{{0u}}};
    unsigned i, j, k, changed;
    for (i = 0u; i < 4u; ++i) live[i][i][i] = 1u;
    do {
        changed = 0u;
        for (i = 0u; i < COUNT(edges); ++i)
            for (j = 0u; j < COUNT(edges); ++j)
                for (k = 0u; k < COUNT(edges); ++k) {
                    const transition *a = edges+i, *b = edges+j, *c = edges+k;
                    if (!live[a->src][b->src][c->src]) continue;
                    if (!projected(a->label,b->label,c->label)) continue;
                    if (a->dst == b->dst && b->dst == c->dst) NEED(i == j && j == k);
                    if (!live[a->dst][b->dst][c->dst]) {
                        live[a->dst][b->dst][c->dst] = 1u;
                        changed = 1u;
                    }
                }
    } while (changed);
    return 1;
}

static int bridge(void)
{
    uint64_t amounts[5], cost[16] = {0u};
    unsigned i, j;
    const lower *v = claim+1;
    NEED(claim[0].q == UINT64_C(1000000000));
    NEED(v->q == claim[0].q && v->dimension == 1u && v->p);
    NEED(claim[0].p <= (UINT64_MAX-6u*v->q)/2u);
    amounts[0] = 70u*v->q;
    amounts[1] = 2u*v->q;
    amounts[2] = 8u*v->q;
    amounts[3] = 3u*v->q;
    amounts[4] = 6u*v->q + 2u*claim[0].p;
    for (i = 0u; i < COUNT(edges); ++i) {
        const transition *e = edges+i;
        unsigned t;
        NEED(e->src < 4u && e->dst < 4u && e->label < 5u);
        t = 4u*e->src + e->dst;
        NEED(cost[t] == 0u);
        cost[t] = amounts[e->label];
    }
    NEED(closure());
    for (i = 0u; i < 4u; ++i) {
        natural a, b;
        NEED(v->vector[i] != 0u);
        from_word(&a,0u);
        for (j = 0u; j < 4u; ++j) {
            unsigned t = 4u*i+j;
            NEED(cost[t] == middle[t]);
            from_word(&b,cost[t]);
            NEED(by_word(&b,v->vector[j]) && accumulate(&a,&b,1u));
        }
        from_word(&b,v->p);
        NEED(by_word(&b,v->vector[i]) && order(&a,&b) >= 0);
    }
    return 1;
}

static int normalized_entry(const natural *amount, const natural *den, unsigned layer,
                            unsigned length, uint64_t q)
{
    natural left, right;
    const lower *r = claim+layer;
    NEED(r->p && r->q && q);
    assign(&left,amount);
    assign(&right,den);
    NEED(by_word(&left,precision));
    NEED(by_power(&left,r->q,length) && by_power(&right,r->p,length));
    return exact_floor(&left,&right,q);
}

static int entries(void)
{
    natural caps[4], bottom[4], a, one, bottom_unit;
    unsigned i, j;
    from_word(&one,1u);
    from_word(&bottom_unit,claim[1].q);
    NEED(by_word(&bottom_unit,claim[1].q));
    for (i = 0u; i < 4u; ++i) caps[i].used = bottom[i].used = 0u;
    for (i = 0u; i < COUNT(set_H); ++i) {
        uint32_t x = set_H[i];
        from_word(&a,bit(x,6u) ? 1u : 2u);
        for (j = 0u; j < 5u; ++j) NEED(scale(&a,bit(x,j) ? 160u : 192u));
        NEED(accumulate(&caps[port(x,7u,5u)],&a,1u));
        from_word(&a,1u);
        for (j = 6u; j <= 7u; ++j) {
            if (bit(x,j)) {
                NEED(scale(&a,46u) && by_word(&a,claim[1].q));
            } else {
                NEED(by_word(&a,claim[1].p));
            }
        }
        NEED(accumulate(&bottom[port(x,0u,1u)],&a,1u));
    }
    NEED(accumulate(&bottom[1],&bottom_unit,(uint32_t)COUNT(literal_pairs)));
    for (i = 0u; i < 4u; ++i) {
        NEED(normalized_entry(&caps[i],&one,0u,36u,basis[0][i]));
        NEED(normalized_entry(&bottom[i],&bottom_unit,2u,24u,basis[2][i]));
    }
    return 1;
}

#define MAX_HOPS 36u
#define MAX_FORMS (4u*27u*27u)

#define SMALL_DIGITS ((20u*MAX_HOPS+8u)/9u)

typedef struct {
    unsigned used;
    uint32_t limb[SMALL_DIGITS];
} coefficient;

static int save_coefficient(coefficient *dst, const natural *a)
{
    unsigned i;
    NEED(a->used <= SMALL_DIGITS);
    dst->used = a->used;
    for (i = 0u; i < a->used; ++i) dst->limb[i] = a->limb[i];
    return 1;
}

static void load_coefficient(natural *a, const coefficient *src)
{
    unsigned i;
    a->used = src->used;
    for (i = 0u; i < src->used; ++i) a->limb[i] = src->limb[i];
}

typedef struct {
    unsigned length;
    coefficient cell[4][MAX_HOPS+2u];
} path_table;

typedef struct {
    unsigned count;
    unsigned char key[7];
    int coefficient[4];
} shape;

typedef struct {
    path_table poly[7];
    shape shapes[MAX_FORMS];
    unsigned filled, types;
} ledger;

static int scaled_sum(natural *z, const natural *a, uint64_t x,
                      const natural *b, uint64_t y)
{
    natural t;
    assign(z,a);
    assign(&t,b);
    NEED(by_word(z,x) && by_word(&t,y));
    return accumulate(z,&t,1u);
}

static int polynomials(path_table *p, const uint64_t m[4], unsigned length)
{
    natural a, b, x[MAX_HOPS+2u], y[MAX_HOPS+2u];
    unsigned j, t;
    NEED(length && length <= MAX_HOPS && length%3u == 0u);
    p->length = length;
    for (j = 0u; j < 2u; ++j) {
        unsigned k;
        for (k = 0u; k <= length+1u; ++k) x[k].used = y[k].used = 0u;
        if (j) from_word(&y[1],1u);
        else from_word(&x[0],1u);
        for (t = 1u; t <= length; ++t) {
            k = t+2u;
            while (k) {
                --k;
                NEED(scaled_sum(&a,&x[k],m[0],&y[k],m[1]));
                b.used = 0u;
                if (k) NEED(scaled_sum(&b,&x[k-1u],m[2],&y[k-1u],m[3]));
                assign(&x[k],&a);
                assign(&y[k],&b);
            }
        }
        for (k = 0u; k <= length+1u; ++k) {
            if (k) {
                NEED(accumulate(&x[k],&x[k-1u],1u));
                NEED(accumulate(&y[k],&y[k-1u],1u));
            }
            NEED(save_coefficient(&p->cell[j][k],&x[k]));
            NEED(save_coefficient(&p->cell[j+2u][k],&y[k]));
        }
    }
    return 1;
}

static void ordered_insert(unsigned char *a, unsigned n, unsigned char v)
{
    while (n && a[n-1u] > v) {
        a[n] = a[n-1u];
        --n;
    }
    a[n] = v;
}

static int add_shape(ledger *store, const unsigned char code[7], unsigned exceptions,
                     unsigned endpoint, int factor)
{
    unsigned char key[7];
    unsigned m = 7u-size_of_set(exceptions), i, j, l = 0u, r = 0u;
    shape *entry;
    NEED(exceptions < 128u && m >= 4u && endpoint < 4u);
    if (m == 6u) return 1;
    for (i = 0u; i < 7u; ++i) {
        if (bit(exceptions,i)) ordered_insert(key+m,r++,code[i]);
        else ordered_insert(key,l++,code[i]);
    }
    NEED(l == m && l+r == 7u);
    for (i = 0u; i < store->filled; ++i) {
        entry = store->shapes+i;
        if (entry->count != m) continue;
        for (j = 0u; j < 7u; ++j) if (entry->key[j] != key[j]) break;
        if (j == 7u) {
            entry->coefficient[endpoint] += factor;
            return 1;
        }
    }
    NEED(store->filled < MAX_FORMS);
    entry = store->shapes+store->filled++;
    entry->count = m;
    for (i = 0u; i < 7u; ++i) entry->key[i] = key[i];
    for (i = 0u; i < 4u; ++i) entry->coefficient[i] = i == endpoint ? factor : 0;
    return 1;
}

static int classify(ledger *store, const wiring *p, const uint64_t m[4],
                    unsigned *steps, int *max_width)
{
    unsigned use = 0u, type[7], i, j, k;
    NEED(p->left < 8u && p->right < 8u);
    store->types = 0u;
    store->filled = 0u;
    *steps = 0u;
    *max_width = 0;
    for (k = 0u; k < 7u; ++k) {
        unsigned n = p->hops[k];
        NEED(p->order[k] < 7u && n && n <= MAX_HOPS && n%3u == 0u);
        use |= 1u << p->order[k];
        for (i = 0u; i < store->types; ++i) if (store->poly[i].length == n) break;
        if (i == store->types) {
            NEED(i < 7u && polynomials(&store->poly[i],m,n));
            ++store->types;
        }
        type[k] = i;
        *steps += n;
        if ((int)(n/3u) > *max_width) *max_width = (int)(n/3u);
    }
    NEED(use == 127u);
    for (i = 0u; i < COUNT(set_H); ++i)
        for (j = 0u; j < COUNT(set_H); ++j) {
            unsigned x = set_H[i], y = set_H[j];
            unsigned cell = 2u*bit(x,p->left)+1u-bit(y,p->right), s = 0u, t = 0u;
            unsigned char code[7];
            for (k = 0u; k < 7u; ++k) {
                unsigned u = p->order[k];
                unsigned a = k+(unsigned)(k>=p->left), b = u+(unsigned)(u>=p->right);
                code[k] = (unsigned char)(4u*type[k]+2u*(1u-bit(x,a))+bit(y,b));
                if (bit(release_group(x),a)) s |= 1u << k;
                if (bit(release_group(y),b)) t |= 1u << k;
            }
            NEED(add_shape(store,code,0u,cell,1));
            if (s) NEED(add_shape(store,code,s,cell,1));
            if (t) {
                NEED(add_shape(store,code,t,cell,1));
                if (s&t) NEED(add_shape(store,code,s&t,cell,-1));
            }
        }
    return 1;
}

static int segment(natural *value, const ledger *store, const shape *s,
                   unsigned begin, unsigned end, int lo, int hi)
{
    natural factor, low;
    unsigned i;
    from_word(value,1u);
    for (i = begin; i < end; ++i) {
        unsigned k = s->key[i];
        const path_table *p = &store->poly[k/4u];
        const coefficient *prefix = p->cell[k%4u];
        int w = (int)(p->length/3u), l = lo+w, h = hi+2*w;
        if (l < 0) l = 0;
        if (h > 3*w+1) h = 3*w+1;
        if (l > h) {
            value->used = 0u;
            break;
        }
        load_coefficient(&factor,&prefix[h]);
        if (l) {
            load_coefficient(&low,&prefix[l-1]);
            NEED(remove_amount(&factor,&low));
        }
        NEED(repeat_factor(value,&factor,1u));
        if (!value->used) break;
    }
    return 1;
}

static int shape_sum(natural *value, const ledger *store, const shape *s, int w)
{
    int m, h;
    natural a, b, c, d, outside;
    unsigned n = s->count;
    value->used = 0u;
    if (n == 7u) {
        for (m = -w; m <= 2*w+1; ++m) {
            NEED(segment(&a,store,s,0u,n,m,m));
            NEED(segment(&b,store,s,0u,n,m+1,m));
            NEED(remove_amount(&a,&b));
            NEED(accumulate(value,&a,1u));
        }
        return 1;
    }

    for (m = -w; m <= w; ++m) {
        for (h = m+1; h <= w+1; ++h) {
            NEED(segment(&outside,store,s,0u,n,h,m));
            if (!outside.used) continue;
            NEED(segment(&a,store,s,n,7u,m,h));
            NEED(segment(&b,store,s,n,7u,m+1,h));
            NEED(segment(&c,store,s,n,7u,m,h-1));
            NEED(segment(&d,store,s,n,7u,m+1,h-1));
            NEED(remove_amount(&a,&b) && remove_amount(&c,&d));
            NEED(remove_amount(&a,&c));
            NEED(repeat_factor(&a,&outside,1u));
            NEED(accumulate(value,&a,1u));
        }
    }
    return 1;
}

static int joined(const wiring *p, const uint64_t m[4], const uint64_t expected[4],
                  uint64_t *dimension)
{
    ledger storage;
    unsigned i, j, steps;
    int w;
    natural pos[4], neg[4], v, denom;
    NEED(classify(&storage,p,m,&steps,&w));
    NEED(steps && *dimension <= UINT64_MAX/steps);
    *dimension *= steps;
    for (i = 0u; i < 4u; ++i) pos[i].used = neg[i].used = 0u;
    for (i = 0u; i < storage.filled; ++i) {
        const shape *s = &storage.shapes[i];
        NEED(shape_sum(&v,&storage,s,w));
        for (j = 0u; j < 4u; ++j) {
            int k = s->coefficient[j];
            if (k > 0) NEED(accumulate(&pos[j],&v,(uint32_t)k));
            if (k < 0) NEED(accumulate(&neg[j],&v,(uint32_t)(-k)));
        }
    }
    from_word(&denom,1u);
    NEED(by_power(&denom,precision,steps-1u));
    for (i = 0u; i < 4u; ++i) {
        NEED(remove_amount(&pos[i],&neg[i]));
        NEED(exact_floor(&pos[i],&denom,expected[i]));
    }
    return 1;
}

static int spectral_check(const uint64_t m[4], const lower *goal, uint64_t dim)
{
    natural x, y, score, floor;
    unsigned i;
    NEED(dim == goal->dimension && goal->vector[0] && goal->vector[1]);
    from_word(&x,goal->vector[0]);
    from_word(&y,goal->vector[1]);
    for (i = 0u; i < 2u; ++i) {
        NEED(scaled_sum(&score,&x,m[2u*i],&y,m[2u*i+1u]));
        from_word(&floor,goal->vector[i]);
        NEED(by_word(&floor,precision));
        NEED(remove_amount(&score,&floor) && score.used != 0u);

    }
    return 1;
}

int verify(void)
{
    workspace w;
    uint64_t d;
    if (claim[2].p != UINT64_C(15749384658) || claim[2].q != UINT64_C(10000000000)) return 8;
    if (!binary_families(&w)) return 1;
    if (!ternary_caps()) return 2;
    if (!projections()) return 3;
    if (!bridge()) return 4;
    if (!leaf_relations()) return 5;
    if (!precision || !compatible_ports()) return 6;
    if (!entries()) return 7;
    d = 36u;
    if (!joined(&routes[0],basis[0],basis[1],&d)) return 10;
    if (!spectral_check(basis[1],&claim[0],d)) return 11;
    d = 24u;
    if (!joined(&routes[1],basis[2],basis[3],&d)) return 12;
    if (!joined(&routes[2],basis[3],basis[4],&d)) return 13;
    if (!spectral_check(basis[4],&claim[2],d)) return 14;
    return 0;
}

int main(void)
{
    int status = verify();
    if (status) return status;
#if __STDC_HOSTED__
    if (puts("ACCEPT C49>=15749384658/10000000000") == EOF) return 15;
#endif
    return 0;
}
