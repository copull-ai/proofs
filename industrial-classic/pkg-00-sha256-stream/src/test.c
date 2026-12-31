/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Check SHA-256 streaming and padding in a fresh directory without network access.
 * Verifies AVR8 PROGMEM parity with portable C99, builds the C99 streaming host
 * test harness, and checks all 1,661 chunked NIST + boundary + deterministic PRNG
 * vectors against an independent SHA-256 oracle.
 */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

/* ==================== Independent Reference SHA-256 ==================== */

typedef struct {
    uint32_t h[8];
    uint64_t total;
    uint8_t buf[64];
} RefSha;

static const uint32_t REF_H0[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint32_t REF_K[64] = {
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

static uint32_t ref_rotr(uint32_t x, unsigned r) { return (x >> r) | (x << ((0u - r) & 31u)); }

static void ref_compress(RefSha *s, const uint8_t blk[64]) {
    uint32_t w[64];
    uint32_t a, b, c, d, e, f, g, h;
    unsigned i;
    for (i = 0u; i < 16u; ++i) {
        w[i] = ((uint32_t)blk[4u * i] << 24u) | ((uint32_t)blk[4u * i + 1u] << 16u) |
               ((uint32_t)blk[4u * i + 2u] << 8u) | (uint32_t)blk[4u * i + 3u];
    }
    for (i = 16u; i < 64u; ++i) {
        uint32_t s0 = ref_rotr(w[i - 15u], 7u) ^ ref_rotr(w[i - 15u], 18u) ^ (w[i - 15u] >> 3u);
        uint32_t s1 = ref_rotr(w[i - 2u], 17u) ^ ref_rotr(w[i - 2u], 19u) ^ (w[i - 2u] >> 10u);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }
    a = s->h[0]; b = s->h[1]; c = s->h[2]; d = s->h[3];
    e = s->h[4]; f = s->h[5]; g = s->h[6]; h = s->h[7];
    for (i = 0u; i < 64u; ++i) {
        uint32_t S1 = ref_rotr(e, 6u) ^ ref_rotr(e, 11u) ^ ref_rotr(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + REF_K[i] + w[i];
        uint32_t S0 = ref_rotr(a, 2u) ^ ref_rotr(a, 13u) ^ ref_rotr(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;
        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }
    s->h[0] += a; s->h[1] += b; s->h[2] += c; s->h[3] += d;
    s->h[4] += e; s->h[5] += f; s->h[6] += g; s->h[7] += h;
}

static void ref_sha256(const uint8_t *data, size_t n, uint8_t out[32]) {
    RefSha s;
    size_t i = 0u, rem;
    uint64_t bits = (uint64_t)n * 8u;
    memcpy(s.h, REF_H0, sizeof(REF_H0));
    s.total = (uint64_t)n;
    while (i + 64u <= n) {
        ref_compress(&s, data + i);
        i += 64u;
    }
    rem = n - i;
    memset(s.buf, 0, 64u);
    if (rem > 0u) memcpy(s.buf, data + i, rem);
    s.buf[rem] = 0x80u;
    if (rem >= 56u) {
        ref_compress(&s, s.buf);
        memset(s.buf, 0, 64u);
    }
    for (i = 0u; i < 8u; ++i) {
        s.buf[56u + i] = (uint8_t)(bits >> (56u - 8u * i));
    }
    ref_compress(&s, s.buf);
    for (i = 0u; i < 8u; ++i) {
        out[4u * i] = (uint8_t)(s.h[i] >> 24u);
        out[4u * i + 1u] = (uint8_t)(s.h[i] >> 16u);
        out[4u * i + 2u] = (uint8_t)(s.h[i] >> 8u);
        out[4u * i + 3u] = (uint8_t)s.h[i];
    }
}

static void to_hex(const uint8_t d[32], char hex[65]) {
    static const char H[] = "0123456789abcdef";
    unsigned i;
    for (i = 0u; i < 32u; ++i) {
        hex[2u * i] = H[(d[i] >> 4u) & 0xfu];
        hex[2u * i + 1u] = H[d[i] & 0xfu];
    }
    hex[64] = '\0';
}

/* ==================== MT19937 (Exact Seed 938579 Compatibility) ==================== */

typedef struct {
    uint32_t mt[624];
    int index;
} Mt19937;

static void mt_init_genrand(Mt19937 *m, uint32_t s) {
    int i;
    m->mt[0] = s;
    for (i = 1; i < 624; ++i) {
        m->mt[i] = (uint32_t)(1812433253u * (m->mt[i - 1] ^ (m->mt[i - 1] >> 30u)) + (uint32_t)i);
    }
    m->index = 624;
}

static void mt_init_by_array(Mt19937 *m, const uint32_t *key, int key_len) {
    int i = 1, j = 0, k = (624 > key_len) ? 624 : key_len;
    mt_init_genrand(m, 19650218u);
    for (; k > 0; --k) {
        m->mt[i] = (m->mt[i] ^ ((m->mt[i - 1] ^ (m->mt[i - 1] >> 30u)) * 1664525u)) + key[j] + (uint32_t)j;
        i++; j++;
        if (i >= 624) { m->mt[0] = m->mt[623]; i = 1; }
        if (j >= key_len) j = 0;
    }
    for (k = 623; k > 0; --k) {
        m->mt[i] = (m->mt[i] ^ ((m->mt[i - 1] ^ (m->mt[i - 1] >> 30u)) * 1566083941u)) - (uint32_t)i;
        i++;
        if (i >= 624) { m->mt[0] = m->mt[623]; i = 1; }
    }
    m->mt[0] = 0x80000000u;
}

static uint32_t mt_u32(Mt19937 *m) {
    uint32_t y;
    static const uint32_t mag01[2] = { 0u, 0x9908b0dfu };
    if (m->index >= 624) {
        int kk;
        for (kk = 0; kk < 624 - 397; ++kk) {
            y = (m->mt[kk] & 0x80000000u) | (m->mt[kk + 1] & 0x7fffffffu);
            m->mt[kk] = m->mt[kk + 397] ^ (y >> 1u) ^ mag01[y & 1u];
        }
        for (; kk < 623; ++kk) {
            y = (m->mt[kk] & 0x80000000u) | (m->mt[kk + 1] & 0x7fffffffu);
            m->mt[kk] = m->mt[kk + (397 - 624)] ^ (y >> 1u) ^ mag01[y & 1u];
        }
        y = (m->mt[623] & 0x80000000u) | (m->mt[0] & 0x7fffffffu);
        m->mt[623] = m->mt[396] ^ (y >> 1u) ^ mag01[y & 1u];
        m->index = 0;
    }
    y = m->mt[m->index++];
    y ^= (y >> 11u);
    y ^= (y << 7u) & 0x9d2c5680u;
    y ^= (y << 15u) & 0xefc60000u;
    y ^= (y >> 18u);
    return y;
}

static uint32_t mt_randbelow(Mt19937 *m, uint32_t n) {
    unsigned bits = 0u;
    uint32_t t = n, r;
    if (n == 0u) return 0u;
    while (t > 0u) { bits++; t >>= 1u; }
    for (;;) {
        r = mt_u32(m) >> ((32u - bits) & 31u);
        if (r < n) return r;
    }
}

static void mt_randbytes(Mt19937 *m, uint8_t *out, size_t n) {
    size_t i = 0u;
    while (i + 4u <= n) {
        uint32_t w = mt_u32(m);
        out[i] = (uint8_t)(w & 0xffu);
        out[i + 1u] = (uint8_t)((w >> 8u) & 0xffu);
        out[i + 2u] = (uint8_t)((w >> 16u) & 0xffu);
        out[i + 3u] = (uint8_t)((w >> 24u) & 0xffu);
        i += 4u;
    }
    if (i < n) {
        unsigned rem = (unsigned)(n - i);
        uint32_t w = mt_u32(m) >> (32u - 8u * rem);
        unsigned k;
        for (k = 0u; k < rem; ++k) {
            out[i + k] = (uint8_t)((w >> (8u * k)) & 0xffu);
        }
    }
}

/* ==================== Helpers & Subprocess ==================== */

static void require(int ok, const char *msg) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(2); }
}

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buf;

static void buf_append(Buf *b, const void *src, size_t n) {
    if (b->len + n > b->cap) {
        size_t ncap = b->cap ? b->cap * 2u : 65536u;
        while (ncap < b->len + n) ncap *= 2u;
        b->data = (uint8_t *)realloc(b->data, ncap);
        require(b->data != NULL, "oom");
        b->cap = ncap;
    }
    if (n > 0u) memcpy(b->data + b->len, src, n);
    b->len += n;
}

static void buf_u32le(Buf *b, uint32_t v) {
    uint8_t le[4];
    le[0] = (uint8_t)(v & 0xffu);
    le[1] = (uint8_t)((v >> 8u) & 0xffu);
    le[2] = (uint8_t)((v >> 16u) & 0xffu);
    le[3] = (uint8_t)((v >> 24u) & 0xffu);
    buf_append(b, le, 4u);
}

static char *read_text_file(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    size_t cap = 4096u, len = 0u;
    char *buf;
    require(fp != NULL, path);
    buf = (char *)malloc(cap + 1u);
    require(buf != NULL, "oom");
    for (;;) {
        size_t got;
        if (len + 4096u > cap) { cap *= 2u; buf = (char *)realloc(buf, cap + 1u); require(buf != NULL, "oom"); }
        got = fread(buf + len, 1u, cap - len, fp);
        len += got;
        if (got == 0u) break;
    }
    fclose(fp);
    buf[len] = '\0';
    if (out_len) *out_len = len;
    return buf;
}

static char *replace_exact(const char *src, const char *old_s, const char *new_s, size_t expect_cnt) {
    size_t olen = strlen(old_s), nlen = strlen(new_s), cnt = 0u;
    const char *p = src;
    char *out, *q;
    while ((p = strstr(p, old_s)) != NULL) { cnt++; p += olen; }
    require(cnt == expect_cnt, "avr8 flash parity mismatch");
    out = (char *)malloc(strlen(src) + cnt * nlen + 1u);
    require(out != NULL, "oom");
    p = src; q = out;
    for (;;) {
        const char *hit = strstr(p, old_s);
        if (!hit) { strcpy(q, p); break; }
        memcpy(q, p, (size_t)(hit - p));
        q += (hit - p);
        memcpy(q, new_s, nlen);
        q += nlen;
        p = hit + olen;
    }
    return out;
}

static void check_flash(const char *root) {
    char avr_p[PATH_MAX + 64], c99_p[PATH_MAX + 64];
    char *avr, *portable, *sep, *t1, *t2, *t3, *t4;
    const char *nl1, *nl2;
    size_t notice_len;

    snprintf(avr_p, sizeof(avr_p), "%s/src/avr8/sha256.c", root);
    snprintf(c99_p, sizeof(c99_p), "%s/src/c99/sha256.c", root);
    avr = read_text_file(avr_p, NULL);
    portable = read_text_file(c99_p, NULL);

    nl1 = strchr(portable, '\n'); require(nl1 != NULL, "portable notice");
    nl2 = strchr(nl1 + 1, '\n'); require(nl2 != NULL, "portable notice");
    notice_len = (size_t)((nl2 + 1) - portable);
    require(strlen(avr) >= notice_len && memcmp(avr, portable, notice_len) == 0, "avr8 notice");

    /* Match both memory access paths and the target restriction, including
       their order. Only these exact storage differences may be normalized. */
    sep = avr + notice_len;
    t1 = replace_exact(sep,
        "#include \"../c99/sha256.h\"\n"
        "#if defined(__AVR_ATmega328P__)\n"
        "#include <avr/pgmspace.h>\n"
        "#define TABLE_MEMORY PROGMEM\n"
        "#define READ_WORD(addr) pgm_read_dword(addr)\n"
        "#elif defined(__AVR__)\n"
        "#error \"This layout targets the ATmega328P\"\n"
        "#else\n"
        "/* The host replay reads the same tables through ordinary C pointers. */\n"
        "#define TABLE_MEMORY\n"
        "#define READ_WORD(addr) (*(addr))\n"
        "#endif\n", "#include \"sha256.h\"\n", 1u);
    t2 = replace_exact(t1, " TABLE_MEMORY =", " =", 2u); free(t1);
    t3 = replace_exact(t2, "READ_WORD(&round_word[j])", "round_word[j]", 1u); free(t2);
    t4 = replace_exact(t3, "READ_WORD(&initial[i])", "initial[i]", 1u); free(t3);

    require(strcmp(portable + notice_len, t4) == 0, "avr8 body differs from portable c99");
    free(t4); free(avr); free(portable);
}

/* ==================== Corpus Builder ==================== */

typedef struct {
    uint8_t *msg;
    size_t mlen;
    uint32_t *counts;
    size_t clen;
    uint8_t key_hash[32];
} CorpusRow;

typedef struct {
    CorpusRow *rows;
    size_t len;
    size_t cap;
} Corpus;

static void corpus_add(Corpus *c, const uint8_t *msg, size_t mlen, const uint32_t *counts, size_t clen) {
    size_t i;
    uint64_t sum = 0u;
    uint8_t kh[32];
    Buf kb = {NULL, 0u, 0u};

    require(clen > 0u, "empty counts");
    for (i = 0u; i < clen; ++i) {
        require(counts[i] <= 65536u, "chunk too large");
        sum += counts[i];
    }
    require(sum == (uint64_t)mlen, "chunk sum mismatch");

    buf_u32le(&kb, (uint32_t)mlen);
    buf_u32le(&kb, (uint32_t)clen);
    buf_append(&kb, msg, mlen);
    for (i = 0u; i < clen; ++i) buf_u32le(&kb, counts[i]);
    ref_sha256(kb.data, kb.len, kh);
    free(kb.data);

    for (i = 0u; i < c->len; ++i) {
        if (memcmp(c->rows[i].key_hash, kh, 32u) == 0 &&
            c->rows[i].mlen == mlen && c->rows[i].clen == clen &&
            (mlen == 0u || memcmp(c->rows[i].msg, msg, mlen) == 0) &&
            memcmp(c->rows[i].counts, counts, clen * sizeof(uint32_t)) == 0) {
            return;
        }
    }

    if (c->len == c->cap) {
        c->cap = c->cap ? c->cap * 2u : 2048u;
        c->rows = (CorpusRow *)realloc(c->rows, c->cap * sizeof(CorpusRow));
        require(c->rows != NULL, "oom");
    }
    c->rows[c->len].msg = (uint8_t *)malloc(mlen ? mlen : 1u);
    c->rows[c->len].counts = (uint32_t *)malloc(clen * sizeof(uint32_t));
    require(c->rows[c->len].msg != NULL && c->rows[c->len].counts != NULL, "oom");
    if (mlen > 0u) memcpy(c->rows[c->len].msg, msg, mlen);
    memcpy(c->rows[c->len].counts, counts, clen * sizeof(uint32_t));
    c->rows[c->len].mlen = mlen;
    c->rows[c->len].clen = clen;
    memcpy(c->rows[c->len].key_hash, kh, 32u);
    c->len++;
}

static void add_pieces(Corpus *c, const uint8_t *msg, size_t mlen, uint32_t cap) {
    size_t q = mlen / (size_t)cap;
    size_t r = mlen % (size_t)cap;
    uint32_t *cnts = (uint32_t *)malloc((q + 1u) * sizeof(uint32_t));
    size_t i;
    require(cnts != NULL, "oom");
    for (i = 0u; i < q; ++i) cnts[i] = cap;
    cnts[q] = (uint32_t)r;
    corpus_add(c, msg, mlen, cnts, q + 1u);
    free(cnts);
}

static void build_corpus(Buf *raw_out, Buf *dig_out, size_t *count_out) {
    static const char *const KNOWN_MSG[4] = {
        "",
        "abc",
        "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
    };
    static const char *const KNOWN_HEX[5] = {
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    };
    static const size_t CUT_LENS[15] = { 0,1,3,7,55,56,63,64,65,112,119,120,127,128,129 };
    static const size_t BIG_LENS[14] = { 255,256,257,511,512,513,1023,1024,1025,4096,65535,65536,65537,131072 };
    static const uint32_t BIG_CAPS[4] = { 55u, 64u, 255u, 65536u };

    Corpus c;
    uint8_t *million = (uint8_t *)malloc(1000000u);
    Mt19937 rng;
    uint32_t seed_arr[1] = { 938579u };
    size_t i, j, total_chunks = 0u;

    require(million != NULL, "oom");
    memset(&c, 0, sizeof(c));
    memset(million, 'a', 1000000u);

    /* 1. NIST vectors */
    for (i = 0u; i < 5u; ++i) {
        const uint8_t *msg = (i < 4u) ? (const uint8_t *)KNOWN_MSG[i] : million;
        size_t mlen = (i < 4u) ? strlen(KNOWN_MSG[i]) : 1000000u;
        uint8_t d[32];
        char hex[65];
        ref_sha256(msg, mlen, d);
        to_hex(d, hex);
        require(strcmp(hex, KNOWN_HEX[i]) == 0, "NIST SHA-256 self-check failed");
        add_pieces(&c, msg, mlen, 65536u);
        add_pieces(&c, msg, mlen, 63u);
    }
    free(million);

    /* 2. Lengths 0..139 */
    for (i = 0u; i < 140u; ++i) {
        uint8_t msg[140];
        uint32_t one = (uint32_t)i;
        uint32_t singles[142];
        int is_cut = 0;
        for (j = 0u; j < i; ++j) msg[j] = (uint8_t)((97u + j) & 255u);
        corpus_add(&c, msg, i, &one, 1u);
        singles[0] = 0u;
        for (j = 0u; j < i; ++j) singles[j + 1u] = 1u;
        singles[i + 1u] = 0u;
        corpus_add(&c, msg, i, singles, i + 2u);
        for (j = 0u; j < 15u; ++j) if (CUT_LENS[j] == i) is_cut = 1;
        if (is_cut) {
            for (j = 0u; j <= i; ++j) {
                uint32_t cut3[3];
                cut3[0] = (uint32_t)j;
                cut3[1] = 0u;
                cut3[2] = (uint32_t)(i - j);
                corpus_add(&c, msg, i, cut3, 3u);
            }
        }
    }

    /* 3. Large boundary lengths */
    for (i = 0u; i < 14u; ++i) {
        size_t n = BIG_LENS[i];
        uint8_t *msg = (uint8_t *)malloc(n);
        require(msg != NULL, "oom");
        for (j = 0u; j < n; ++j) msg[j] = (uint8_t)(j & 255u);
        for (j = 0u; j < 4u; ++j) add_pieces(&c, msg, n, BIG_CAPS[j]);
        free(msg);
    }

    /* 4. 256 deterministic PRNG messages (MT19937 seed 938579) */
    mt_init_by_array(&rng, seed_arr, 1);
    for (i = 0u; i < 256u; ++i) {
        uint32_t n = mt_randbelow(&rng, 4097u);
        uint8_t msg[4096];
        uint32_t counts[4098];
        size_t clen = 0u;
        uint32_t left = n;
        mt_randbytes(&rng, msg, n);
        counts[clen++] = 0u;
        while (left > 0u) {
            uint32_t lim = left < 511u ? left : 511u;
            uint32_t part = 1u + mt_randbelow(&rng, lim);
            counts[clen++] = part;
            left -= part;
        }
        corpus_add(&c, msg, n, counts, clen);
    }

    /* Serialize wire format and compute reference digests */
    memset(raw_out, 0, sizeof(*raw_out));
    memset(dig_out, 0, sizeof(*dig_out));
    buf_u32le(raw_out, (uint32_t)c.len);
    for (i = 0u; i < c.len; ++i) {
        uint8_t d[32];
        buf_u32le(raw_out, (uint32_t)c.rows[i].mlen);
        buf_u32le(raw_out, (uint32_t)c.rows[i].clen);
        buf_append(raw_out, c.rows[i].msg, c.rows[i].mlen);
        for (j = 0u; j < c.rows[i].clen; ++j) buf_u32le(raw_out, c.rows[i].counts[j]);
        ref_sha256(c.rows[i].msg, c.rows[i].mlen, d);
        buf_append(dig_out, d, 32u);
        total_chunks += c.rows[i].clen;
        free(c.rows[i].msg);
        free(c.rows[i].counts);
    }
    free(c.rows);
    require(c.len == 1661u && total_chunks == 45515u, "corpus count mismatch");
    *count_out = c.len;
}

static Buf run_proc(const char *cwd, char *const argv[], const uint8_t *in_data, size_t in_len) {
    int in_p[2], out_p[2], err_p[2];
    pid_t pid;
    Buf out = {NULL, 0u, 0u}, err = {NULL, 0u, 0u};
    size_t in_off = 0u;
    int status = 0;

    require(pipe(in_p) == 0 && pipe(out_p) == 0 && pipe(err_p) == 0, "pipe");
    pid = fork();
    require(pid >= 0, "fork");
    if (pid == 0) {
        dup2(in_p[0], STDIN_FILENO);
        dup2(out_p[1], STDOUT_FILENO);
        dup2(err_p[1], STDERR_FILENO);
        close(in_p[0]); close(in_p[1]);
        close(out_p[0]); close(out_p[1]);
        close(err_p[0]); close(err_p[1]);
        if (chdir(cwd) != 0) _exit(126);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(in_p[0]); close(out_p[1]); close(err_p[1]);
    fcntl(in_p[1], F_SETFL, O_NONBLOCK);
    if (in_len == 0u) { close(in_p[1]); in_p[1] = -1; }

    while (in_p[1] >= 0 || out_p[0] >= 0 || err_p[0] >= 0) {
        struct pollfd fds[3];
        int nfds = 0, idx_in = -1, idx_out = -1, idx_err = -1;
        if (in_p[1] >= 0) { idx_in = nfds; fds[nfds].fd = in_p[1]; fds[nfds].events = POLLOUT; nfds++; }
        if (out_p[0] >= 0) { idx_out = nfds; fds[nfds].fd = out_p[0]; fds[nfds].events = POLLIN; nfds++; }
        if (err_p[0] >= 0) { idx_err = nfds; fds[nfds].fd = err_p[0]; fds[nfds].events = POLLIN; nfds++; }
        if (poll(fds, (nfds_t)nfds, -1) < 0) { if (errno == EINTR) continue; break; }
        if (idx_in >= 0 && (fds[idx_in].revents & (POLLOUT | POLLERR | POLLHUP))) {
            ssize_t w = write(in_p[1], in_data + in_off, in_len - in_off);
            if (w > 0) {
                in_off += (size_t)w;
                if (in_off >= in_len) { close(in_p[1]); in_p[1] = -1; }
            } else if (w < 0 && errno != EAGAIN && errno != EINTR) {
                close(in_p[1]); in_p[1] = -1;
            }
        }
        if (idx_out >= 0 && (fds[idx_out].revents & (POLLIN | POLLHUP | POLLERR))) {
            char tmp[8192];
            ssize_t r = read(out_p[0], tmp, sizeof(tmp));
            if (r > 0) buf_append(&out, tmp, (size_t)r);
            else { close(out_p[0]); out_p[0] = -1; }
        }
        if (idx_err >= 0 && (fds[idx_err].revents & (POLLIN | POLLHUP | POLLERR))) {
            char tmp[4096];
            ssize_t r = read(err_p[0], tmp, sizeof(tmp));
            if (r > 0) buf_append(&err, tmp, (size_t)r);
            else { close(err_p[0]); err_p[0] = -1; }
        }
    }
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        if (err.len > 0u) fwrite(err.data, 1u, err.len, stderr);
        require(0, "subprocess failed");
    }
    free(err.data);
    return out;
}

static void rm_rf(const char *path) {
    struct stat st;
    if (lstat(path, &st) != 0) return;
    if (S_ISDIR(st.st_mode)) {
        DIR *d = opendir(path);
        if (d) {
            struct dirent *ent;
            while ((ent = readdir(d)) != NULL) {
                char child[PATH_MAX + 512];
                if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
                if (snprintf(child, sizeof(child), "%s/%s", path, ent->d_name) < (int)sizeof(child)) rm_rf(child);
            }
            closedir(d);
        }
        rmdir(path);
    } else unlink(path);
}

int main(int argc, char **argv) {
    const char *root = getenv("COPULL_EDITION_ROOT");
    int sanitize = 0, i;
    char tmp_tpl[] = "/tmp/copull-sha-XXXXXX", *work;
    char inc_dir[PATH_MAX + 64], sha_c[PATH_MAX + 64], host_c[PATH_MAX + 64];
    Buf raw, expected, actual;
    size_t count = 0u;
    uint8_t sum_d[32];
    char sum_hex[65];

    umask(0077);
    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--sanitize") == 0) sanitize = 1;
        else if (strcmp(argv[i], "--suite") == 0 && i + 1 < argc) {
            require(strcmp(argv[++i], "c99") == 0, "default portable check runs c99");
        } else {
            fprintf(stderr, "Usage: test [--suite c99] [--sanitize]\n");
            return 2;
        }
    }

    if (!root || !root[0]) root = ".";
    check_flash(root);
    build_corpus(&raw, &expected, &count);

    work = mkdtemp(tmp_tpl);
    require(work != NULL, "mkdtemp");
    snprintf(inc_dir, sizeof(inc_dir), "%s/src/c99", root);
    snprintf(sha_c, sizeof(sha_c), "%s/src/c99/sha256.c", root);
    snprintf(host_c, sizeof(host_c), "%s/src/check/host.c", root);

    {
        char *cmd[20];
        int n = 0;
        Buf comp;
        cmd[n++] = "gcc";
        cmd[n++] = "-O2";
        cmd[n++] = "-Wall";
        cmd[n++] = "-Wextra";
        cmd[n++] = "-Werror";
        if (sanitize) {
            cmd[n++] = "-fsanitize=address,undefined";
            cmd[n++] = "-fno-sanitize-recover=all";
            cmd[n++] = "-no-pie";
        }
        cmd[n++] = "-std=c99";
        cmd[n++] = "-Wconversion";
        cmd[n++] = "-Wpedantic";
        cmd[n++] = "-I";
        cmd[n++] = inc_dir;
        cmd[n++] = sha_c;
        cmd[n++] = host_c;
        cmd[n++] = "-o";
        cmd[n++] = "match";
        cmd[n] = NULL;
        comp = run_proc(work, cmd, NULL, 0u);
        free(comp.data);
    }

    {
        char *run_cmd[2] = { "./match", NULL };
        actual = run_proc(work, run_cmd, raw.data, raw.len);
    }

    require(actual.len == expected.len && memcmp(actual.data, expected.data, expected.len) == 0,
            "c99 digest mismatch");
    ref_sha256(actual.data, actual.len, sum_d);
    to_hex(sum_d, sum_hex);
    sum_hex[16] = '\0';

    printf("    EDITION       CASES  CHECK  SHA-256 / PREFIX\n");
    printf("    %-12s %2zu,%03zu  PASS  %s\n", "C99", count / 1000u, count % 1000u, sum_hex);

    free(raw.data);
    free(expected.data);
    free(actual.data);
    rm_rf(work);
    return 0;
}
