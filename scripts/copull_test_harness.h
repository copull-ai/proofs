/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Shared ISO C99 finite-experiment test harness (`copull_test_harness.h`).
 * Included by edition `src/test.c` after defining `static uint64_t call_kernel(...)`.
 * Replays boundary, corner, example, and SHA-256 PRNG vectors against
 * `copull_oracle`, plus exhaustive 256-point sweep on unary uint8_t ports, and
 * verifies exact agreement with `receipts/experiment.json`.
 */

#ifndef COPULL_TEST_HARNESS_H
#define COPULL_TEST_HARNESS_H

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t copull_oracle(const char *name, const uint64_t *args, size_t nargs);

#define COPULL_MAX_ARGS 8u
#define COPULL_PER_PORT 1024u

/* ==================== Portable SHA-256 (FIPS 180-4) ==================== */

typedef struct {
    uint32_t h[8];
    uint32_t lo, hi;
    uint8_t bytes[64];
} Sha256Ctx;

static const uint32_t SHA_INIT[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint32_t SHA_K[64] = {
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

static uint32_t sha_rotr(uint32_t x, unsigned r) {
    r &= 31u;
    return (x >> r) | (x << ((0u - r) & 31u));
}

static uint32_t sha_load_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) |
           ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
}

static void sha_store_be(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24u);
    p[1] = (uint8_t)(x >> 16u);
    p[2] = (uint8_t)(x >> 8u);
    p[3] = (uint8_t)x;
}

static void sha_compress(Sha256Ctx *ctx) {
    uint32_t w[16];
    uint32_t a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    unsigned j;
    for (j = 0u; j < 64u; ++j) {
        unsigned i = j & 15u;
        uint32_t t1, t2;
        if (j < 16u) {
            w[i] = sha_load_be(ctx->bytes + 4u * i);
        } else {
            uint32_t x = w[(i + 1u) & 15u];
            uint32_t y = w[(i + 14u) & 15u];
            uint32_t s0 = sha_rotr(x, 7u) ^ sha_rotr(x, 18u) ^ (x >> 3u);
            uint32_t s1 = sha_rotr(y, 17u) ^ sha_rotr(y, 19u) ^ (y >> 10u);
            w[i] += s0 + w[(i + 9u) & 15u] + s1;
        }
        t1 = h + (sha_rotr(e, 6u) ^ sha_rotr(e, 11u) ^ sha_rotr(e, 25u)) +
             ((e & f) ^ (~e & g)) + SHA_K[j] + w[i];
        t2 = (sha_rotr(a, 2u) ^ sha_rotr(a, 13u) ^ sha_rotr(a, 22u)) +
             ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    unsigned i;
    for (i = 0u; i < 8u; ++i) ctx->h[i] = SHA_INIT[i];
    ctx->lo = 0u;
    ctx->hi = 0u;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t n) {
    unsigned i = (unsigned)(ctx->lo & 63u);
    while (n > 0u) {
        size_t chunk = n > 0x10000000u ? 0x10000000u : n;
        uint32_t lo = ctx->lo + (uint32_t)chunk;
        ctx->hi += (uint32_t)(lo < ctx->lo);
        ctx->lo = lo;
        n -= chunk;
        while (chunk-- > 0u) {
            ctx->bytes[i++] = *data++;
            if (i == 64u) {
                sha_compress(ctx);
                i = 0u;
            }
        }
    }
}

static void sha256_final(Sha256Ctx *ctx, uint8_t digest[32]) {
    unsigned i = (unsigned)(ctx->lo & 63u);
    ctx->bytes[i++] = 0x80u;
    if (i > 56u) {
        while (i < 64u) ctx->bytes[i++] = 0u;
        sha_compress(ctx);
        i = 0u;
    }
    while (i < 56u) ctx->bytes[i++] = 0u;
    sha_store_be(ctx->bytes + 56u, (ctx->hi << 3u) | (ctx->lo >> 29u));
    sha_store_be(ctx->bytes + 60u, ctx->lo << 3u);
    sha_compress(ctx);
    for (i = 0u; i < 8u; ++i) sha_store_be(digest + 4u * i, ctx->h[i]);
}

static void sha256_hex(const uint8_t digest[32], char out[65]) {
    static const char HEX[] = "0123456789abcdef";
    unsigned i;
    for (i = 0u; i < 32u; ++i) {
        out[2u * i] = HEX[(digest[i] >> 4u) & 0xfu];
        out[2u * i + 1u] = HEX[digest[i] & 0xfu];
    }
    out[64] = '\0';
}

/* ==================== Minimal JSON Reader ==================== */

typedef enum { J_NULL, J_BOOL, J_UINT, J_STR, J_ARR, J_OBJ } JType;
typedef struct JVal JVal;
typedef struct { char *key; JVal *val; } JMember;
struct JVal {
    JType type;
    uint64_t uval;
    char *sval;
    JVal **items;
    size_t len;
    JMember *members;
};
typedef struct { const char *s; size_t pos, len; } JParser;

static void check(int ok, const char *err) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", err);
        exit(2);
    }
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    check(p != NULL, "oom");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    check(q != NULL, "oom");
    return q;
}

static void jfree(JVal *v) {
    size_t i;
    if (!v) return;
    if (v->type == J_STR) free(v->sval);
    else if (v->type == J_ARR) {
        for (i = 0u; i < v->len; ++i) jfree(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJ) {
        for (i = 0u; i < v->len; ++i) { free(v->members[i].key); jfree(v->members[i].val); }
        free(v->members);
    }
    free(v);
}

static void jskip(JParser *p) {
    while (p->pos < p->len && isspace((unsigned char)p->s[p->pos])) p->pos++;
}

static char *jstr_raw(JParser *p) {
    char *out = (char *)xmalloc(32u);
    size_t len = 0u, cap = 32u;
    check(p->pos < p->len && p->s[p->pos] == '"', "json string");
    p->pos++;
    while (p->pos < p->len) {
        char c = p->s[p->pos++];
        if (c == '"') { out[len] = '\0'; return out; }
        if (c == '\\') {
            check(p->pos < p->len, "json escape");
            c = p->s[p->pos++];
            if (c == 'n') c = '\n';
            else if (c == 'r') c = '\r';
            else if (c == 't') c = '\t';
        }
        if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); }
        out[len++] = c;
    }
    check(0, "unterminated json string");
    return NULL;
}

static JVal *jparse(JParser *p);

static JVal *jparse_arr(JParser *p) {
    JVal *v = (JVal *)xmalloc(sizeof(JVal));
    size_t cap = 0u;
    memset(v, 0, sizeof(*v));
    v->type = J_ARR;
    p->pos++;
    jskip(p);
    if (p->pos < p->len && p->s[p->pos] == ']') { p->pos++; return v; }
    for (;;) {
        if (v->len == cap) { cap = cap ? cap * 2u : 8u; v->items = (JVal **)xrealloc(v->items, cap * sizeof(JVal *)); }
        v->items[v->len++] = jparse(p);
        jskip(p);
        if (p->pos < p->len && p->s[p->pos] == ',') { p->pos++; continue; }
        check(p->pos < p->len && p->s[p->pos] == ']', "json array");
        p->pos++;
        return v;
    }
}

static JVal *jparse_obj(JParser *p) {
    JVal *v = (JVal *)xmalloc(sizeof(JVal));
    size_t cap = 0u;
    memset(v, 0, sizeof(*v));
    v->type = J_OBJ;
    p->pos++;
    jskip(p);
    if (p->pos < p->len && p->s[p->pos] == '}') { p->pos++; return v; }
    for (;;) {
        char *k;
        jskip(p);
        k = jstr_raw(p);
        jskip(p);
        check(p->pos < p->len && p->s[p->pos] == ':', "json colon");
        p->pos++;
        if (v->len == cap) { cap = cap ? cap * 2u : 8u; v->members = (JMember *)xrealloc(v->members, cap * sizeof(JMember)); }
        v->members[v->len].key = k;
        v->members[v->len].val = jparse(p);
        v->len++;
        jskip(p);
        if (p->pos < p->len && p->s[p->pos] == ',') { p->pos++; continue; }
        check(p->pos < p->len && p->s[p->pos] == '}', "json object");
        p->pos++;
        return v;
    }
}

static JVal *jparse(JParser *p) {
    char c;
    JVal *v;
    jskip(p);
    check(p->pos < p->len, "json eof");
    c = p->s[p->pos];
    if (c == '"') {
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_STR;
        v->sval = jstr_raw(p);
        return v;
    }
    if (c == '[') return jparse_arr(p);
    if (c == '{') return jparse_obj(p);
    if (isdigit((unsigned char)c)) {
        char num[64];
        size_t start = p->pos, nlen;
        char *endp = NULL;
        while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        nlen = p->pos - start;
        check(nlen > 0u && nlen < sizeof(num), "json uint");
        memcpy(num, p->s + start, nlen);
        num[nlen] = '\0';
        errno = 0;
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_UINT;
        v->uval = (uint64_t)strtoull(num, &endp, 10);
        check(errno == 0 && endp && *endp == '\0', "json uint range");
        return v;
    }
    check(0, "unexpected json token");
    return NULL;
}

static JVal *load_json_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    size_t cap = 4096u, len = 0u;
    char *buf;
    JParser p;
    JVal *v;
    check(fp != NULL, path);
    buf = (char *)xmalloc(cap + 1u);
    for (;;) {
        size_t got;
        if (len + 4096u > cap) { cap *= 2u; buf = (char *)xrealloc(buf, cap + 1u); }
        got = fread(buf + len, 1u, cap - len, fp);
        len += got;
        if (got == 0u) break;
    }
    fclose(fp);
    buf[len] = '\0';
    p.s = buf; p.pos = 0u; p.len = len;
    v = jparse(&p);
    jskip(&p);
    check(p.pos == p.len, "trailing json");
    free(buf);
    return v;
}

static const JVal *jget(const JVal *obj, const char *key) {
    size_t i;
    if (!obj || obj->type != J_OBJ) return NULL;
    for (i = 0u; i < obj->len; ++i) {
        if (strcmp(obj->members[i].key, key) == 0) return obj->members[i].val;
    }
    return NULL;
}

/* ==================== Vector Set (Exact Deduplication) ==================== */

typedef struct {
    uint64_t v[COPULL_MAX_ARGS];
    uint8_t used;
} TupleSlot;

typedef struct {
    TupleSlot *slots;
    size_t cap;
    size_t count;
    size_t nargs;
} TupleSet;

static uint64_t hash_tuple(const uint64_t *v, size_t n) {
    uint64_t h = UINT64_C(0x9e3779b97f4a7c15);
    size_t i;
    for (i = 0u; i < n; ++i) {
        uint64_t x = v[i] ^ (h * UINT64_C(0xbf58476d1ce4e5b9));
        x ^= x >> 30u;
        x *= UINT64_C(0xbf58476d1ce4e5b9);
        x ^= x >> 27u;
        x *= UINT64_C(0x94d049bb133111eb);
        h = x ^ (x >> 31u);
    }
    return h;
}

static void tset_init(TupleSet *s, size_t nargs) {
    s->cap = 8192u;
    s->count = 0u;
    s->nargs = nargs;
    s->slots = (TupleSlot *)calloc(s->cap, sizeof(TupleSlot));
    check(s->slots != NULL, "oom");
}

static int tset_insert(TupleSet *s, const uint64_t *v) {
    size_t mask, idx;
    if ((s->count + 1u) * 2u >= s->cap) {
        TupleSlot *old = s->slots;
        size_t ocap = s->cap, i;
        s->cap *= 2u;
        s->slots = (TupleSlot *)calloc(s->cap, sizeof(TupleSlot));
        check(s->slots != NULL, "oom");
        mask = s->cap - 1u;
        for (i = 0u; i < ocap; ++i) {
            if (old[i].used) {
                size_t j = (size_t)hash_tuple(old[i].v, s->nargs) & mask;
                while (s->slots[j].used) j = (j + 1u) & mask;
                s->slots[j] = old[i];
            }
        }
        free(old);
    }
    mask = s->cap - 1u;
    idx = (size_t)hash_tuple(v, s->nargs) & mask;
    while (s->slots[idx].used) {
        if (memcmp(s->slots[idx].v, v, s->nargs * sizeof(uint64_t)) == 0) return 0;
        idx = (idx + 1u) & mask;
    }
    s->slots[idx].used = 1u;
    memcpy(s->slots[idx].v, v, s->nargs * sizeof(uint64_t));
    s->count++;
    return 1;
}

static void tset_free(TupleSet *s) {
    free(s->slots);
    s->slots = NULL;
}

/* ==================== Experiment Replay ==================== */

typedef struct {
    const char *name;
    const JVal *decl;
    size_t count;
} EntryRun;

static int cmp_entry(const void *a, const void *b) {
    const EntryRun *ea = (const EntryRun *)a;
    const EntryRun *eb = (const EntryRun *)b;
    return strcmp(ea->name, eb->name);
}

static void test_row(Sha256Ctx *dig, TupleSet *seen, const char *name, const char *entry,
                     const uint64_t *mask, size_t n_in, const uint64_t *row) {
    size_t j;
    uint64_t got, expected;
    char line[512];
    int pos;

    if (!tset_insert(seen, row)) return;
    for (j = 0u; j < n_in; ++j) {
        check(row[j] <= mask[j], "domain");
    }
    got = call_kernel(entry, row, n_in);
    expected = copull_oracle(name, row, n_in);
    check(got == expected, "unexpected value");

    pos = snprintf(line, sizeof(line), "%s(", name);
    check(pos > 0 && (size_t)pos < sizeof(line), "format overflow");
    if (n_in == 1u) {
        int n = snprintf(line + pos, sizeof(line) - (size_t)pos, "%" PRIu64 ",)=%" PRIu64 "\n", row[0], got);
        check(n > 0 && (size_t)(pos + n) < sizeof(line), "format overflow");
        pos += n;
    } else {
        for (j = 0u; j < n_in; ++j) {
            int n = snprintf(line + pos, sizeof(line) - (size_t)pos, "%s%" PRIu64, j ? ", " : "", row[j]);
            check(n > 0 && (size_t)(pos + n) < sizeof(line), "format overflow");
            pos += n;
        }
        {
            int n = snprintf(line + pos, sizeof(line) - (size_t)pos, ")=%" PRIu64 "\n", got);
            check(n > 0 && (size_t)(pos + n) < sizeof(line), "format overflow");
            pos += n;
        }
    }
    sha256_update(dig, (const uint8_t *)line, (size_t)pos);
}

static size_t build_special(uint64_t m, uint64_t out[7]) {
    uint64_t raw[7];
    size_t n = 0u, i, j;
    raw[0] = 0u; raw[1] = 1u; raw[2] = 2u;
    raw[3] = m >> 1u; raw[4] = (m >> 1u) + 1u;
    raw[5] = m - 1u; raw[6] = m;
    for (i = 0u; i < 7u; ++i) {
        uint64_t x = raw[i];
        int dup = 0;
        for (j = 0u; j < n; ++j) {
            if (out[j] == x) { dup = 1; break; }
        }
        if (!dup) {
            size_t k = n++;
            while (k > 0u && out[k - 1u] > x) { out[k] = out[k - 1u]; k--; }
            out[k] = x;
        }
    }
    return n;
}

static void replay_one_entry(Sha256Ctx *dig, EntryRun *run) {
    const JVal *decl = run->decl;
    const JVal *entry_v = jget(decl, "entry");
    const JVal *inputs_v = jget(decl, "inputs");
    const JVal *examples_v = jget(decl, "examples");
    uint64_t mask[COPULL_MAX_ARGS];
    uint64_t opts[COPULL_MAX_ARGS][7];
    size_t n_opt[COPULL_MAX_ARGS];
    uint64_t row[COPULL_MAX_ARGS];
    size_t n_in, i, j, oi, m_sel;
    TupleSet seen;

    check(entry_v && entry_v->type == J_STR && inputs_v && inputs_v->type == J_ARR &&
          examples_v && examples_v->type == J_ARR, "api entry schema");
    n_in = inputs_v->len;
    check(n_in >= 1u && n_in <= COPULL_MAX_ARGS, "input arity");

    for (j = 0u; j < n_in; ++j) {
        uint64_t w;
        check(inputs_v->items[j]->type == J_UINT, "width");
        w = inputs_v->items[j]->uval;
        check(w == 8u || w == 16u || w == 32u || w == 64u, "unsupported width");
        mask[j] = (w == 64u) ? UINT64_MAX : ((UINT64_C(1) << w) - 1u);
        n_opt[j] = build_special(mask[j], opts[j]);
    }

    tset_init(&seen, n_in);

    /* 1. One boundary value at a time against {0, 1, max} background */
    for (i = 0u; i < n_in; ++i) {
        for (oi = 0u; oi < n_opt[i]; ++oi) {
            for (m_sel = 0u; m_sel < 3u; ++m_sel) {
                for (j = 0u; j < n_in; ++j) {
                    row[j] = (m_sel == 2u) ? mask[j] : (uint64_t)m_sel;
                }
                row[i] = opts[i][oi];
                test_row(dig, &seen, run->name, entry_v->sval, mask, n_in, row);
            }
        }
    }

    /* 2. All corners {0, max}^n for n <= 9 */
    if (n_in <= 9u) {
        size_t total_corners = (size_t)1u << n_in;
        for (i = 0u; i < total_corners; ++i) {
            for (j = 0u; j < n_in; ++j) {
                row[j] = ((i >> (n_in - 1u - j)) & 1u) ? mask[j] : 0u;
            }
            test_row(dig, &seen, run->name, entry_v->sval, mask, n_in, row);
        }
    }

    /* 3. Recorded examples from api.json */
    for (i = 0u; i < examples_v->len; ++i) {
        const JVal *ex = examples_v->items[i];
        check(ex->type == J_ARR && ex->len == n_in, "example arity");
        for (j = 0u; j < n_in; ++j) {
            check(ex->items[j]->type == J_UINT, "example int");
            row[j] = ex->items[j]->uval;
        }
        test_row(dig, &seen, run->name, entry_v->sval, mask, n_in, row);
    }

    /* 4. Deterministic SHA-256 PRNG vectors (per_port = 1024) */
    for (i = 0u; i < COPULL_PER_PORT; ++i) {
        for (j = 0u; j < n_in; ++j) {
            uint8_t msg[5];
            Sha256Ctx hctx;
            uint8_t hdig[32];
            uint64_t val = 0u;
            unsigned b;
            msg[0] = (uint8_t)j;
            msg[1] = (uint8_t)((i >> 24u) & 0xffu);
            msg[2] = (uint8_t)((i >> 16u) & 0xffu);
            msg[3] = (uint8_t)((i >> 8u) & 0xffu);
            msg[4] = (uint8_t)(i & 0xffu);
            sha256_init(&hctx);
            sha256_update(&hctx, msg, 5u);
            sha256_final(&hctx, hdig);
            for (b = 24u; b < 32u; ++b) {
                val = (val << 8u) | (uint64_t)hdig[b];
            }
            row[j] = val & mask[j];
        }
        test_row(dig, &seen, run->name, entry_v->sval, mask, n_in, row);
    }

    run->count = seen.count;

    /* 5. Exhaustive 256-point sweep for unary uint8_t ports */
    if (n_in == 1u && mask[0] == 255u) {
        uint64_t u8v;
        for (u8v = 0u; u8v < 256u; ++u8v) {
            row[0] = u8v;
            check(call_kernel(entry_v->sval, row, n_in) == copull_oracle(run->name, row, n_in),
                  "unary u8 mismatch");
        }
    }
    tset_free(&seen);
}

int main(void) {
    const char *root = getenv("COPULL_EDITION_ROOT");
    char api_path[PATH_MAX + 64], exp_path[PATH_MAX + 64];
    JVal *api, *exp_doc;
    EntryRun *runs;
    size_t n_runs, idx;
    Sha256Ctx dig;
    uint8_t digest[32];
    char hex[65];

    if (!root || !root[0]) root = ".";
    check(snprintf(api_path, sizeof(api_path), "%s/src/api.json", root) < (int)sizeof(api_path), "path");
    check(snprintf(exp_path, sizeof(exp_path), "%s/receipts/experiment.json", root) < (int)sizeof(exp_path), "path");

    api = load_json_file(api_path);
    check(api->type == J_OBJ && api->len > 0u, "empty api.json");
    n_runs = api->len;
    runs = (EntryRun *)xmalloc(n_runs * sizeof(EntryRun));
    for (idx = 0u; idx < n_runs; ++idx) {
        runs[idx].name = api->members[idx].key;
        runs[idx].decl = api->members[idx].val;
        runs[idx].count = 0u;
    }
    if (n_runs > 1u) qsort(runs, n_runs, sizeof(EntryRun), cmp_entry);

    sha256_init(&dig);
    for (idx = 0u; idx < n_runs; ++idx) {
        replay_one_entry(&dig, &runs[idx]);
    }

    sha256_final(&dig, digest);
    sha256_hex(digest, hex);

    /* Verify exact match with receipts/experiment.json */
    exp_doc = load_json_file(exp_path);
    {
        const JVal *ehost = jget(exp_doc, "host");
        const JVal *esha = jget(exp_doc, "experiment_sha256");
        const JVal *ecounts = jget(exp_doc, "counts");
        check(ehost && ehost->type == J_STR && strcmp(ehost->sval, "C99") == 0, "unexpected record");
        check(esha && esha->type == J_STR && strcmp(esha->sval, hex) == 0, "unexpected record");
        check(ecounts && ecounts->type == J_OBJ && ecounts->len == n_runs, "unexpected record");
        for (idx = 0u; idx < n_runs; ++idx) {
            const JVal *cv = jget(ecounts, runs[idx].name);
            check(cv && cv->type == J_UINT && cv->uval == (uint64_t)runs[idx].count, "unexpected record");
        }
    }

    /* Emit deterministic JSON matching canonical sorted-key output */
    printf("{\"counts\": {");
    for (idx = 0u; idx < n_runs; ++idx) {
        printf("%s\"%s\": %zu", idx ? ", " : "", runs[idx].name, runs[idx].count);
    }
    printf("}, \"experiment_sha256\": \"%s\", \"host\": \"C99\"}\n", hex);

    free(runs);
    jfree(api);
    jfree(exp_doc);
    return 0;
}

#endif /* COPULL_TEST_HARNESS_H */
