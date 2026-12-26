/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Licence: the terms in spec/ of the edition that contains this file. */
/*
 * Verify one local edition envelope, manifest, metadata, and bundled C99 test.
 * First authenticate the manifest SHA-256 via an independent channel.
 * Language level: ISO C99 + POSIX.1-2008. The scratch directory for the bundled test is
 * created under $TMPDIR (default /tmp).
 */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include <ctype.h>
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

static void sha256_final_hex(Sha256Ctx *ctx, char out_hex[65]) {
    static const char HEX[] = "0123456789abcdef";
    uint8_t digest[32];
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
    for (i = 0u; i < 32u; ++i) {
        out_hex[2u * i] = HEX[(digest[i] >> 4u) & 0xfu];
        out_hex[2u * i + 1u] = HEX[digest[i] & 0xfu];
    }
    out_hex[64] = '\0';
}

static void sha256_bytes_hex(const uint8_t *data, size_t n, char out_hex[65]) {
    Sha256Ctx ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, n);
    sha256_final_hex(&ctx, out_hex);
}

/* ==================== Core Helpers ==================== */

static void fail(const char *label) {
    fprintf(stderr, "STOP %s\n", label);
    exit(2);
}

static void check(int ok, const char *label) {
    if (!ok) fail(label);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    check(p != NULL, "MemoryError");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    check(q != NULL, "MemoryError");
    return q;
}

static char *xstrdup(const char *s) {
    size_t n = strlen(s) + 1u;
    char *p = (char *)xmalloc(n);
    memcpy(p, s, n);
    return p;
}

static uint8_t *read_file_all(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    size_t cap = 4096u, len = 0u;
    uint8_t *buf;
    if (!fp) return NULL;
    buf = (uint8_t *)xmalloc(cap + 1u);
    for (;;) {
        size_t got;
        if (len + 4096u > cap) {
            cap *= 2u;
            buf = (uint8_t *)xrealloc(buf, cap + 1u);
        }
        got = fread(buf + len, 1u, cap - len, fp);
        len += got;
        if (got == 0u) {
            if (ferror(fp)) { fclose(fp); free(buf); return NULL; }
            break;
        }
    }
    fclose(fp);
    buf[len] = '\0';
    if (out_len) *out_len = len;
    return buf;
}

static int file_exists_reg(const char *path) {
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

static void hash_file_hex(const char *path, char out_hex[65]) {
    FILE *fp = fopen(path, "rb");
    uint8_t buf[16384];
    Sha256Ctx ctx;
    size_t got;
    check(fp != NULL, "OSError");
    sha256_init(&ctx);
    while ((got = fread(buf, 1u, sizeof(buf), fp)) > 0u) {
        sha256_update(&ctx, buf, got);
    }
    check(!ferror(fp), "OSError");
    fclose(fp);
    sha256_final_hex(&ctx, out_hex);
}

/* ==================== Strict JSON Parser (Rejects Duplicate Keys) ==================== */

typedef enum { J_NULL, J_BOOL, J_INT, J_FLOAT, J_STR, J_ARR, J_OBJ } JType;

typedef struct JVal JVal;
typedef struct {
    char *key;
    JVal *val;
} JMember;

struct JVal {
    JType type;
    int bval;
    int64_t ival;
    char *sval;
    JVal **items;
    size_t len;
    JMember *members;
};

typedef struct {
    const char *s;
    size_t pos;
    size_t len;
} JParser;

static void jfree(JVal *v) {
    size_t i;
    if (!v) return;
    if (v->type == J_STR || v->type == J_FLOAT) {
        free(v->sval);
    } else if (v->type == J_ARR) {
        for (i = 0u; i < v->len; ++i) jfree(v->items[i]);
        free(v->items);
    } else if (v->type == J_OBJ) {
        for (i = 0u; i < v->len; ++i) {
            free(v->members[i].key);
            jfree(v->members[i].val);
        }
        free(v->members);
    }
    free(v);
}

static void jskip(JParser *p) {
    while (p->pos < p->len) {
        char c = p->s[p->pos];
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r') p->pos++;
        else break;
    }
}

static int hex_digit(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int parse_u4(JParser *p, uint32_t *out) {
    uint32_t v = 0u;
    int i;
    if (p->pos + 4u > p->len) return 0;
    for (i = 0; i < 4; ++i) {
        int d = hex_digit(p->s[p->pos++]);
        if (d < 0) return 0;
        v = (v << 4u) | (uint32_t)d;
    }
    *out = v;
    return 1;
}

static void append_utf8(char **buf, size_t *len, size_t *cap, uint32_t cp) {
    if (*len + 5u > *cap) {
        *cap = (*cap) ? (*cap) * 2u : 32u;
        *buf = (char *)xrealloc(*buf, *cap);
    }
    if (cp < 0x80u) {
        (*buf)[(*len)++] = (char)cp;
    } else if (cp < 0x800u) {
        (*buf)[(*len)++] = (char)(0xc0u | (cp >> 6u));
        (*buf)[(*len)++] = (char)(0x80u | (cp & 0x3fu));
    } else if (cp < 0x10000u) {
        (*buf)[(*len)++] = (char)(0xe0u | (cp >> 12u));
        (*buf)[(*len)++] = (char)(0x80u | ((cp >> 6u) & 0x3fu));
        (*buf)[(*len)++] = (char)(0x80u | (cp & 0x3fu));
    } else {
        (*buf)[(*len)++] = (char)(0xf0u | ((cp >> 18u) & 0x07u));
        (*buf)[(*len)++] = (char)(0x80u | ((cp >> 12u) & 0x3fu));
        (*buf)[(*len)++] = (char)(0x80u | ((cp >> 6u) & 0x3fu));
        (*buf)[(*len)++] = (char)(0x80u | (cp & 0x3fu));
    }
}

static char *jparse_string_raw(JParser *p) {
    char *out = (char *)xmalloc(32u);
    size_t len = 0u, cap = 32u;
    if (p->pos >= p->len || p->s[p->pos] != '"') { free(out); return NULL; }
    p->pos++;
    while (p->pos < p->len) {
        unsigned char c = (unsigned char)p->s[p->pos++];
        if (c == '"') { out[len] = '\0'; return out; }
        if (c < 0x20u) { free(out); return NULL; }
        if (c == '\\') {
            char e;
            if (p->pos >= p->len) { free(out); return NULL; }
            e = p->s[p->pos++];
            if (e == '"' || e == '\\' || e == '/') {
                if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); }
                out[len++] = e;
            } else if (e == 'b') { if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); } out[len++] = '\b'; }
            else if (e == 'f') { if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); } out[len++] = '\f'; }
            else if (e == 'n') { if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); } out[len++] = '\n'; }
            else if (e == 'r') { if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); } out[len++] = '\r'; }
            else if (e == 't') { if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); } out[len++] = '\t'; }
            else if (e == 'u') {
                uint32_t u1 = 0u, cp;
                if (!parse_u4(p, &u1)) { free(out); return NULL; }
                cp = u1;
                if (u1 >= 0xd800u && u1 <= 0xdbffu) {
                    uint32_t u2 = 0u;
                    if (p->pos + 2u <= p->len && p->s[p->pos] == '\\' && p->s[p->pos + 1u] == 'u') {
                        p->pos += 2u;
                        if (!parse_u4(p, &u2) || u2 < 0xdc00u || u2 > 0xdfffu) { free(out); return NULL; }
                        cp = 0x10000u + (((u1 - 0xd800u) << 10u) | (u2 - 0xdc00u));
                    }
                }
                append_utf8(&out, &len, &cap, cp);
            } else { free(out); return NULL; }
        } else {
            if (len + 2u > cap) { cap *= 2u; out = (char *)xrealloc(out, cap); }
            out[len++] = (char)c;
        }
    }
    free(out);
    return NULL;
}

static JVal *jparse_value(JParser *p, int depth);

static JVal *jparse_array(JParser *p, int depth) {
    JVal *v = (JVal *)xmalloc(sizeof(JVal));
    size_t cap = 0u;
    memset(v, 0, sizeof(*v));
    v->type = J_ARR;
    p->pos++;
    jskip(p);
    if (p->pos < p->len && p->s[p->pos] == ']') { p->pos++; return v; }
    for (;;) {
        JVal *item = jparse_value(p, depth + 1);
        if (!item) { jfree(v); return NULL; }
        if (v->len == cap) {
            cap = cap ? cap * 2u : 8u;
            v->items = (JVal **)xrealloc(v->items, cap * sizeof(JVal *));
        }
        v->items[v->len++] = item;
        jskip(p);
        if (p->pos < p->len && p->s[p->pos] == ',') { p->pos++; jskip(p); continue; }
        if (p->pos < p->len && p->s[p->pos] == ']') { p->pos++; return v; }
        jfree(v);
        return NULL;
    }
}

static JVal *jparse_object(JParser *p, int depth) {
    JVal *v = (JVal *)xmalloc(sizeof(JVal));
    size_t cap = 0u;
    memset(v, 0, sizeof(*v));
    v->type = J_OBJ;
    p->pos++;
    jskip(p);
    if (p->pos < p->len && p->s[p->pos] == '}') { p->pos++; return v; }
    for (;;) {
        char *key;
        JVal *val;
        size_t i;
        jskip(p);
        key = jparse_string_raw(p);
        if (!key) { jfree(v); return NULL; }
        for (i = 0u; i < v->len; ++i) {
            if (strcmp(v->members[i].key, key) == 0) {
                free(key);
                jfree(v);
                fail("duplicate JSON key");
            }
        }
        jskip(p);
        if (p->pos >= p->len || p->s[p->pos] != ':') { free(key); jfree(v); return NULL; }
        p->pos++;
        val = jparse_value(p, depth + 1);
        if (!val) { free(key); jfree(v); return NULL; }
        if (v->len == cap) {
            cap = cap ? cap * 2u : 8u;
            v->members = (JMember *)xrealloc(v->members, cap * sizeof(JMember));
        }
        v->members[v->len].key = key;
        v->members[v->len].val = val;
        v->len++;
        jskip(p);
        if (p->pos < p->len && p->s[p->pos] == ',') { p->pos++; continue; }
        if (p->pos < p->len && p->s[p->pos] == '}') { p->pos++; return v; }
        jfree(v);
        return NULL;
    }
}

static JVal *jparse_value(JParser *p, int depth) {
    char c;
    JVal *v;
    if (depth > 128) return NULL;
    jskip(p);
    if (p->pos >= p->len) return NULL;
    c = p->s[p->pos];
    if (c == '"') {
        char *s = jparse_string_raw(p);
        if (!s) return NULL;
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_STR;
        v->sval = s;
        return v;
    }
    if (c == '[') return jparse_array(p, depth);
    if (c == '{') return jparse_object(p, depth);
    if (c == 't' && p->pos + 4u <= p->len && memcmp(p->s + p->pos, "true", 4u) == 0) {
        p->pos += 4u;
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_BOOL;
        v->bval = 1;
        return v;
    }
    if (c == 'f' && p->pos + 5u <= p->len && memcmp(p->s + p->pos, "false", 5u) == 0) {
        p->pos += 5u;
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_BOOL;
        v->bval = 0;
        return v;
    }
    if (c == 'n' && p->pos + 4u <= p->len && memcmp(p->s + p->pos, "null", 4u) == 0) {
        p->pos += 4u;
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_NULL;
        return v;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
        size_t start = p->pos;
        int is_float = 0;
        if (p->s[p->pos] == '-') p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
        if (p->s[p->pos] == '0') p->pos++;
        else while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        if (p->pos < p->len && p->s[p->pos] == '.') {
            is_float = 1;
            p->pos++;
            if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
            while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        }
        if (p->pos < p->len && (p->s[p->pos] == 'e' || p->s[p->pos] == 'E')) {
            is_float = 1;
            p->pos++;
            if (p->pos < p->len && (p->s[p->pos] == '+' || p->s[p->pos] == '-')) p->pos++;
            if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
            while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        }
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        if (is_float) {
            v->type = J_FLOAT;
            v->sval = (char *)xmalloc(p->pos - start + 1u);
            memcpy(v->sval, p->s + start, p->pos - start);
            v->sval[p->pos - start] = '\0';
        } else {
            char numbuf[64];
            char *endp = NULL;
            size_t nlen = p->pos - start;
            if (nlen >= sizeof(numbuf)) { free(v); return NULL; }
            memcpy(numbuf, p->s + start, nlen);
            numbuf[nlen] = '\0';
            errno = 0;
            v->type = J_INT;
            v->ival = (int64_t)strtoll(numbuf, &endp, 10);
            if (errno != 0 || !endp || *endp != '\0') { free(v); return NULL; }
        }
        return v;
    }
    return NULL;
}

static JVal *read_json(const char *root, const char *rel) {
    char path[PATH_MAX + 512];
    size_t len = 0u;
    uint8_t *raw;
    JParser p;
    JVal *v;
    check(snprintf(path, sizeof(path), "%s/%s", root, rel) < (int)sizeof(path), "path too long");
    raw = read_file_all(path, &len);
    check(raw != NULL, "missing JSON file");
    p.s = (const char *)raw;
    p.pos = 0u;
    p.len = len;
    v = jparse_value(&p, 0);
    if (v) {
        jskip(&p);
        if (p.pos != p.len) { jfree(v); v = NULL; }
    }
    free(raw);
    check(v != NULL, "invalid JSON");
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

static const char *jreq_str(const JVal *obj, const char *key, const char *label) {
    const JVal *v = jget(obj, key);
    check(v && v->type == J_STR, label);
    return v->sval;
}

static int64_t jreq_int(const JVal *obj, const char *key, const char *label) {
    const JVal *v = jget(obj, key);
    check(v && v->type == J_INT, label);
    return v->ival;
}

static int jreq_bool(const JVal *obj, const char *key, const char *label) {
    const JVal *v = jget(obj, key);
    check(v && v->type == J_BOOL, label);
    return v->bval;
}

static int has_exact_keys(const JVal *obj, const char *const *keys, size_t n) {
    size_t i;
    if (!obj || obj->type != J_OBJ || obj->len != n) return 0;
    for (i = 0u; i < n; ++i) {
        if (!jget(obj, keys[i])) return 0;
    }
    return 1;
}

/* ==================== Validators ==================== */

static int is_hex64(const char *s) {
    size_t i;
    if (!s || strlen(s) != 64u) return 0;
    for (i = 0u; i < 64u; ++i) {
        char c = s[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return 0;
    }
    return 1;
}

static int is_component(const char *s) {
    size_t i, n;
    if (!s || !s[0]) return 0;
    n = strlen(s);
    if (n > 120u || s[n - 1u] == '.') return 0;
    if (!(isalnum((unsigned char)s[0]) || s[0] == '_')) return 0;
    for (i = 1u; i < n; ++i) {
        unsigned char c = (unsigned char)s[i];
        if (!(isalnum(c) || c == '_' || c == '+' || c == '.' || c == '-')) return 0;
    }
    return 1;
}

static int is_id_str(const char *s) {
    size_t i, n;
    if (!s) return 0;
    n = strlen(s);
    if (n < 2u || n > 62u) return 0;
    if (!((s[0] >= 'a' && s[0] <= 'z') || (s[0] >= '0' && s[0] <= '9'))) return 0;
    for (i = 1u; i < n; ++i) {
        char c = s[i];
        if (!((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '-')) return 0;
    }
    return 1;
}

static int is_semver(const char *s) {
    int part;
    if (!s) return 0;
    for (part = 0; part < 3; ++part) {
        int digits = 0;
        while (*s >= '0' && *s <= '9') { s++; digits++; }
        if (digits == 0) return 0;
        if (part < 2) {
            if (*s != '.') return 0;
            s++;
        }
    }
    return *s == '\0';
}

static int in_set(const char *s, const char *const *set, size_t n) {
    size_t i;
    for (i = 0u; i < n; ++i) {
        if (strcmp(s, set[i]) == 0) return 1;
    }
    return 0;
}

static int is_nonblank_str(const char *s) {
    if (!s) return 0;
    while (*s) {
        if (!isspace((unsigned char)*s)) return 1;
        s++;
    }
    return 0;
}

static void check_strings_i18n(const JVal *d) {
    static const char *const LANGS[3] = { "ja", "de", "en" };
    size_t i;
    check(has_exact_keys(d, LANGS, 3u), "missing translation");
    for (i = 0u; i < 3u; ++i) {
        const JVal *v = jget(d, LANGS[i]);
        check(v && v->type == J_STR && is_nonblank_str(v->sval), "missing translation");
    }
}

/* ==================== Inventory & Directory Walk ==================== */

typedef struct {
    char *rel;
    char sha[65];
} IndexEntry;

typedef struct {
    IndexEntry *items;
    size_t len;
    size_t cap;
    char **seen_ci;
    size_t seen_len;
    size_t seen_cap;
} FileIndex;

static void idx_free(FileIndex *idx) {
    size_t i;
    for (i = 0u; i < idx->len; ++i) free(idx->items[i].rel);
    free(idx->items);
    for (i = 0u; i < idx->seen_len; ++i) free(idx->seen_ci[i]);
    free(idx->seen_ci);
    memset(idx, 0, sizeof(*idx));
}

static const char *idx_find(const FileIndex *idx, const char *rel) {
    size_t lo = 0u, hi = idx->len;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        int c = strcmp(idx->items[mid].rel, rel);
        if (c == 0) return idx->items[mid].sha;
        if (c < 0) lo = mid + 1u;
        else hi = mid;
    }
    return NULL;
}

static int cmp_idx(const void *a, const void *b) {
    const IndexEntry *ea = (const IndexEntry *)a;
    const IndexEntry *eb = (const IndexEntry *)b;
    return strcmp(ea->rel, eb->rel);
}

static void record_seen_ci(FileIndex *idx, const char *rel) {
    size_t n = strlen(rel), i;
    char *low = (char *)xmalloc(n + 1u);
    for (i = 0u; i < n; ++i) low[i] = (char)tolower((unsigned char)rel[i]);
    low[n] = '\0';
    for (i = 0u; i < idx->seen_len; ++i) {
        if (strcmp(idx->seen_ci[i], low) == 0) {
            free(low);
            fail("name collision or invalid name");
        }
    }
    if (idx->seen_len == idx->seen_cap) {
        idx->seen_cap = idx->seen_cap ? idx->seen_cap * 2u : 64u;
        idx->seen_ci = (char **)xrealloc(idx->seen_ci, idx->seen_cap * sizeof(char *));
    }
    idx->seen_ci[idx->seen_len++] = low;
}

static int is_managed_area(const char *top) {
    return strcmp(top, "spec") == 0 || strcmp(top, "src") == 0 ||
           strcmp(top, "proof") == 0 || strcmp(top, "receipts") == 0;
}

static void walk_dir(FileIndex *idx, const char *root, const char *rel_dir, const char *top_area, int depth) {
    char dpath[PATH_MAX + 512];
    DIR *d;
    struct dirent *ent;
    int count = 0;

    if (rel_dir[0] == '\0') {
        check(snprintf(dpath, sizeof(dpath), "%s", root) < (int)sizeof(dpath), "package path");
    } else {
        check(snprintf(dpath, sizeof(dpath), "%s/%s", root, rel_dir) < (int)sizeof(dpath), "package path");
    }
    d = opendir(dpath);
    check(d != NULL, "package path");

    while ((ent = readdir(d)) != NULL) {
        char rel[512];
        char full[PATH_MAX + 512];
        struct stat st;
        const char *area;
        int n1;

        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
        count++;
        check(is_component(ent->d_name) && depth + 1 <= 14, "name collision or invalid name");
        if (rel_dir[0] == '\0') {
            n1 = snprintf(rel, sizeof(rel), "%s", ent->d_name);
            area = ent->d_name;
        } else {
            n1 = snprintf(rel, sizeof(rel), "%s/%s", rel_dir, ent->d_name);
            area = top_area;
        }
        check(n1 > 0 && n1 <= 340 && (size_t)n1 < sizeof(rel), "name collision or invalid name");
        record_seen_ci(idx, rel);
        check(snprintf(full, sizeof(full), "%s/%s", root, rel) < (int)sizeof(full), "package path");
        check(lstat(full, &st) == 0, "OSError");
        check((st.st_mode & 07000u) == 0u && !S_ISLNK(st.st_mode), "unsafe link or mode");

        if (S_ISDIR(st.st_mode)) {
            check(is_managed_area(area), "empty or unknown directory");
            walk_dir(idx, root, rel, area, depth + 1);
        } else {
            check(S_ISREG(st.st_mode) && st.st_nlink == 1u && st.st_size > 0 &&
                  ((is_managed_area(area) && depth >= 1) || strcmp(rel, "verify.sh") == 0),
                  "unmanaged entry");
            if (strcmp(rel, "receipts/SHA256SUMS") != 0) {
                if (idx->len == idx->cap) {
                    idx->cap = idx->cap ? idx->cap * 2u : 64u;
                    idx->items = (IndexEntry *)xrealloc(idx->items, idx->cap * sizeof(IndexEntry));
                }
                idx->items[idx->len].rel = xstrdup(rel);
                hash_file_hex(full, idx->items[idx->len].sha);
                idx->len++;
            }
        }
    }
    closedir(d);
    if (depth > 0) {
        check(count > 0, "empty or unknown directory");
    }
}

/* ==================== Archival Originals Validation ==================== */

static int ends_with_lean_ci(const char *s) {
    size_t n = strlen(s);
    if (n < 5u) return 0;
    return tolower((unsigned char)s[n - 5u]) == '.' &&
           tolower((unsigned char)s[n - 4u]) == 'l' &&
           tolower((unsigned char)s[n - 3u]) == 'e' &&
           tolower((unsigned char)s[n - 2u]) == 'a' &&
           tolower((unsigned char)s[n - 1u]) == 'n';
}

static void check_originals(const char *root, const FileIndex *idx, const JVal *sheet, const JVal *proof) {
    static const char *const ENTRY_KEYS[2] = { "active", "priority" };
    JVal *rec = read_json(root, "receipts/originals.json");
    const char *orig_sha = idx_find(idx, "receipts/originals.json");
    const JVal *images, *gate, *p_axioms, *r_axioms, *p_subj;
    char expect_id[32];
    int64_t num, sum_const = 0;
    size_t i, lean_in_idx = 0u;

    check(orig_sha != NULL, "historical scope");
    check(strcmp(jreq_str(proof, "originals", "historical scope"), orig_sha) == 0 &&
          jreq_bool(proof, "independent_review", "historical scope") == 0 &&
          strcmp(jreq_str(sheet, "tier", "historical scope"), "research") == 0 &&
          strcmp(jreq_str(sheet, "status", "historical scope"), "tested") == 0,
          "historical scope");

    num = jreq_int(rec, "number", "readback identity");
    check(num > 0 && num <= 30, "readback identity");
    snprintf(expect_id, sizeof(expect_id), "lab-m%02d", (int)num);
    p_axioms = jget(proof, "axioms");
    r_axioms = jget(rec, "axioms");
    check(strcmp(jreq_str(rec, "schema", "readback identity"), "trism-originals/1") == 0 &&
          strcmp(jreq_str(sheet, "id", "readback identity"), expect_id) == 0 &&
          strcmp(jreq_str(rec, "lean", "readback identity"), "4.36.0") == 0 &&
          strcmp(jreq_str(proof, "lean", "readback identity"), "4.36.0") == 0 &&
          jreq_int(rec, "imports", "readback identity") == 0 &&
          jreq_bool(rec, "gate_rerun", "readback identity") == 0 &&
          p_axioms && p_axioms->type == J_ARR && p_axioms->len == 0u &&
          r_axioms && r_axioms->type == J_ARR && r_axioms->len == 0u &&
          is_hex64(jreq_str(rec, "readback", "readback identity")) &&
          is_hex64(jreq_str(rec, "source_table", "readback identity")),
          "readback identity");

    images = jget(rec, "images");
    check(images && images->type == J_ARR &&
          (int64_t)images->len == jreq_int(proof, "original_count", "source count") &&
          images->len >= 1u && images->len <= 2u,
          "source count");

    for (i = 0u; i < idx->len; ++i) {
        if (ends_with_lean_ci(idx->items[i].rel)) lean_in_idx++;
    }
    check(lean_in_idx == images->len, "archive membership");

    gate = jget(rec, "signal");
    check(gate && gate->type == J_OBJ, "source line");
    p_subj = jget(proof, "subjects");
    check(p_subj && p_subj->type == J_OBJ, "archival hash");

    for (i = 0u; i < images->len; ++i) {
        const JVal *row = images->items[i];
        const char *name = jreq_str(row, "name", "archival hash");
        const char *tag = jreq_str(row, "tag", "archival hash");
        const char *src_sha = jreq_str(row, "source", "archival hash");
        const char *idx_sha = idx_find(idx, name);
        const JVal *subj_v = jget(p_subj, name);
        const JVal *slots = jget(row, "slots");
        const JVal *entries = jget(row, "entries");
        int64_t row_consts = jreq_int(row, "constants", "declaration audit");
        char expect_name[256];
        char full_lean[PATH_MAX + 512];
        int slot_ok = 0;
        size_t j, code_len = 0u;
        uint8_t *code;

        for (j = 0u; j < i; ++j) {
            check(strcmp(src_sha, jreq_str(images->items[j], "source", "source count")) != 0, "source count");
            check(strcmp(name, jreq_str(images->items[j], "name", "archive membership")) != 0, "archive membership");
        }
        check(snprintf(expect_name, sizeof(expect_name), "proof/%s.lean", tag) < (int)sizeof(expect_name), "archival hash");
        check(strcmp(name, expect_name) == 0 && idx_sha != NULL && subj_v && subj_v->type == J_STR &&
              strcmp(src_sha, idx_sha) == 0 && strcmp(src_sha, subj_v->sval) == 0 &&
              is_hex64(jreq_str(row, "receipt", "archival hash")),
              "archival hash");

        check(slots && slots->type == J_ARR, "archival hash");
        for (j = 0u; j < slots->len; ++j) {
            if (slots->items[j]->type == J_INT && slots->items[j]->ival == num) slot_ok = 1;
        }
        check(slot_ok, "archival hash");

        check(has_exact_keys(entries, ENTRY_KEYS, 2u) && row_consts > 0, "declaration audit");
        for (j = 0u; j < 2u; ++j) {
            const JVal *t = jget(entries, ENTRY_KEYS[j]);
            int64_t tc = jreq_int(t, "constants", "declaration audit");
            int64_t tt = jreq_int(t, "theorems", "declaration audit");
            check(is_hex64(jreq_str(t, "image", "declaration audit")) &&
                  jreq_int(t, "depending", "declaration audit") == 0 &&
                  tc == row_consts && tt > 0 && tt <= tc,
                  "declaration audit");
        }

        check(snprintf(full_lean, sizeof(full_lean), "%s/%s", root, name) < (int)sizeof(full_lean), "archival hash");
        code = read_file_all(full_lean, &code_len);
        check(code != NULL, "archival hash");

        /* Check no line starts with optional whitespace + "import\b" and check signal line for images[0] */
        {
            const char *p = (const char *)code;
            const char *end = p + code_len;
            int64_t line_no = 0;
            int signal_matched = (i != 0u);
            const char *sig_thm = (i == 0u) ? jreq_str(gate, "theorem", "source line") : NULL;
            int64_t sig_line = (i == 0u) ? jreq_int(gate, "line", "source line") : 0;

            if (i == 0u) {
                const JVal *roots = jget(row, "roots");
                int in_roots = 0;
                check(strcmp(jreq_str(gate, "tag", "source line"), tag) == 0, "source line");
                check(roots && roots->type == J_ARR, "source line");
                for (j = 0u; j < roots->len; ++j) {
                    const char *rn, *dot;
                    check(roots->items[j]->type == J_STR, "source line");
                    rn = roots->items[j]->sval;
                    dot = strrchr(rn, '.');
                    if (strcmp(dot ? dot + 1 : rn, sig_thm) == 0) in_roots = 1;
                }
                check(in_roots, "source line");
            }

            while (p < end) {
                const char *nl = (const char *)memchr(p, '\n', (size_t)(end - p));
                size_t llen = nl ? (size_t)(nl - p) : (size_t)(end - p);
                const char *q = p;
                const char *lend = p + llen;
                line_no++;
                while (q < lend && (*q == ' ' || *q == '\t' || *q == '\r')) q++;
                if ((size_t)(lend - q) >= 6u && memcmp(q, "import", 6u) == 0 &&
                    (q + 6 == lend || !(isalnum((unsigned char)q[6]) || q[6] == '_'))) {
                    free(code);
                    fail("unexpected import");
                }
                if (i == 0u && line_no == sig_line) {
                    size_t tlen = strlen(sig_thm);
                    if (llen >= 8u && memcmp(p, "theorem ", 8u) == 0) {
                        const char *r = p + 8;
                        while (r < lend && *r == ' ') r++;
                        if ((size_t)(lend - r) >= tlen && memcmp(r, sig_thm, tlen) == 0 &&
                            (r + tlen == lend || !(isalnum((unsigned char)r[tlen]) || r[tlen] == '_'))) {
                            signal_matched = 1;
                        }
                    }
                }
                if (!nl) break;
                p = nl + 1;
            }
            check(signal_matched, "source line");
        }
        free(code);
        sum_const += row_consts;
    }

    check(sum_const == jreq_int(proof, "all_constants", "readback sum") &&
          sum_const == jreq_int(rec, "all_constants", "readback sum"),
          "readback sum");
    jfree(rec);
}

/* ==================== Metadata Envelope Validation ==================== */

typedef struct {
    char package[80];
    char status[32];
    char manifest[65];
    size_t files;
    int pinned;
} EnvelopeResult;

static void check_declared(const char *root, const FileIndex *idx, EnvelopeResult *out) {
    static const char *const SHEET_KEYS[15] = {
        "schema", "id", "revision", "tier", "scope", "status", "license",
        "editions", "name", "summary", "domain", "contract", "limits", "claims", "units"
    };
    static const char *const LIC_KEYS[3] = { "document", "draft", "patent_grant" };
    static const char *const TIERS[4] = { "free", "paid", "research", "private" };
    static const char *const STATUSES[4] = { "draft", "tested", "reviewed", "sealed" };
    static const char *const LEVELS[8] = {
        "planned", "finite", "exhaustive", "model", "compiled", "formal", "physical", "blocked"
    };

    JVal *sheet = read_json(root, "spec/sheet.json");
    JVal *proof = read_json(root, "proof/scope.json");
    JVal *tests = read_json(root, "receipts/checks.json");
    const char *id, *rev, *tier, *status, *scope_s, *domain, *units, *level;
    const JVal *lic, *editions, *assertions, *limits_p, *subjects, *obs, *claims;
    int draft = 1;
    size_t i, j;

    check(has_exact_keys(sheet, SHEET_KEYS, 15u) &&
          strcmp(jreq_str(sheet, "schema", "datasheet layout"), "trism-sheet/1") == 0,
          "datasheet layout");

    id = jreq_str(sheet, "id", "identity");
    rev = jreq_str(sheet, "revision", "identity");
    check(is_id_str(id) && is_semver(rev), "identity");

    tier = jreq_str(sheet, "tier", "reserved scope");
    status = jreq_str(sheet, "status", "reserved scope");
    scope_s = jreq_str(sheet, "scope", "reserved scope");
    check(in_set(tier, TIERS, 4u) && in_set(status, STATUSES, 4u) &&
          strcmp(scope_s, "local-only") == 0,
          "reserved scope");

    check_strings_i18n(jget(sheet, "name"));
    check_strings_i18n(jget(sheet, "summary"));
    check_strings_i18n(jget(sheet, "contract"));
    check_strings_i18n(jget(sheet, "limits"));

    domain = jreq_str(sheet, "domain", "units or domain");
    units = jreq_str(sheet, "units", "units or domain");
    check(strlen(domain) > 0u && strlen(domain) < 400u &&
          strlen(units) > 0u && strlen(units) < 400u,
          "units or domain");

    if (idx_find(idx, "spec/license.json") != NULL) {
        JVal *lj = read_json(root, "spec/license.json");
        draft = (strcmp(jreq_str(lj, "release", "terms reference"), "draft") == 0);
        jfree(lj);
    }
    lic = jget(sheet, "license");
    {
        const char *doc_hash = jreq_str(lic, "document", "terms reference");
        const char *local_terms = idx_find(idx, "spec/terms_DE.pdf");
        int terms_ok = 0;
        if (local_terms != NULL) {
            terms_ok = (strcmp(doc_hash, local_terms) == 0);
        } else {
            static const char *const SHARED_TERMS[2] = {
                "../../LICENSES/terms_DE_Academic_NC_1_0.pdf",
                "../../LICENSES/terms_DE_MIT.pdf"
            };
            size_t ti;
            for (ti = 0u; ti < 2u && !terms_ok; ++ti) {
                char spath[PATH_MAX + 128];
                if (snprintf(spath, sizeof(spath), "%s/%s", root, SHARED_TERMS[ti]) < (int)sizeof(spath) &&
                    file_exists_reg(spath)) {
                    char hbuf[65];
                    hash_file_hex(spath, hbuf);
                    if (strcmp(doc_hash, hbuf) == 0) terms_ok = 1;
                }
            }
        }
        check(has_exact_keys(lic, LIC_KEYS, 3u) &&
              terms_ok &&
              jreq_bool(lic, "draft", "terms reference") == draft &&
              jreq_bool(lic, "patent_grant", "terms reference") == 0,
              "terms reference");
    }

    editions = jget(sheet, "editions");
    check(editions && editions->type == J_OBJ && editions->len > 0u, "no editions");
    for (i = 0u; i < editions->len; ++i) {
        const JVal *names = editions->members[i].val;
        check(is_component(editions->members[i].key) && names && names->type == J_ARR && names->len > 0u,
              "missing edition input");
        for (j = 0u; j < names->len; ++j) {
            size_t k;
            const char *vn;
            check(names->items[j]->type == J_STR, "missing edition input");
            vn = names->items[j]->sval;
            check(strncmp(vn, "src/", 4u) == 0 && idx_find(idx, vn) != NULL, "missing edition input");
            for (k = 0u; k < j; ++k) {
                check(strcmp(vn, names->items[k]->sval) != 0, "missing edition input");
            }
        }
    }

    assertions = jget(proof, "assertions");
    limits_p = jget(proof, "limits");
    level = jreq_str(proof, "level", "proof scope");
    check(strcmp(jreq_str(proof, "version", "proof scope"), "1") == 0 &&
          assertions && assertions->type == J_ARR && assertions->len > 0u &&
          limits_p && ((limits_p->type == J_STR && limits_p->sval[0] != '\0') ||
                       (limits_p->type == J_ARR && limits_p->len > 0u)) &&
          (in_set(level, LEVELS, 8u) || strcmp(level, "archival") == 0),
          "proof scope");

    subjects = jget(proof, "subjects");
    check(subjects && subjects->type == J_OBJ && subjects->len > 0u, "missing proof target");
    for (i = 0u; i < subjects->len; ++i) {
        const char *h = idx_find(idx, subjects->members[i].key);
        check(h != NULL && subjects->members[i].val->type == J_STR &&
              strcmp(h, subjects->members[i].val->sval) == 0,
              "proof target");
    }

    if (strcmp(level, "archival") == 0) {
        check_originals(root, idx, sheet, proof);
    }
    if (strcmp(level, "formal") == 0) {
        const JVal *ax = jget(proof, "axioms");
        check(strcmp(jreq_str(proof, "lean", "proof identity"), "4.36.0") == 0 &&
              ax && ax->type == J_ARR && ax->len == 0u &&
              jreq_int(proof, "all_constants", "proof identity") > 0 &&
              is_hex64(jreq_str(proof, "source_sha256", "proof identity")) &&
              is_hex64(jreq_str(proof, "gate_sha256", "proof identity")),
              "proof identity");
    }
    if (strcmp(status, "sealed") == 0) {
        check(strcmp(level, "formal") == 0 &&
              jreq_bool(proof, "independent_review", "review gate") == 1,
              "review gate");
    }

    obs = jget(tests, "observations");
    check(strcmp(jreq_str(tests, "schema", "observations"), "trism-checks/1") == 0 &&
          strcmp(jreq_str(tests, "id", "observations"), id) == 0 &&
          obs && obs->type == J_ARR && obs->len > 0u,
          "observations");

    claims = jget(sheet, "claims");
    check(claims && claims->type == J_ARR && claims->len == obs->len, "sheet and measurements differ");

    for (i = 0u; i < obs->len; ++i) {
        const JVal *r = obs->items[i];
        const char *oid = jreq_str(r, "id", "observation");
        const char *kind = jreq_str(r, "kind", "observation");
        int64_t cases = jreq_int(r, "cases", "observation");
        const char *oscp = jreq_str(r, "scope", "observation");
        int acc = jreq_bool(r, "accepted", "observation");
        const JVal *basis = jget(r, "basis");
        int in_claims = 0;

        check(is_component(oid) && in_set(kind, LEVELS, 8u) && cases >= 0 && is_nonblank_str(oscp),
              "observation");
        for (j = 0u; j < i; ++j) {
            check(strcmp(oid, jreq_str(obs->items[j], "id", "observation")) != 0, "observation");
        }
        check(basis && basis->type == J_OBJ && basis->len > 0u, "evidence changed");
        for (j = 0u; j < basis->len; ++j) {
            const char *h = idx_find(idx, basis->members[j].key);
            check(h != NULL && basis->members[j].val->type == J_STR &&
                  strcmp(h, basis->members[j].val->sval) == 0,
                  "evidence changed");
        }
        if (strcmp(kind, "planned") == 0 || strcmp(kind, "blocked") == 0) {
            check(cases == 0 && acc == 0, "unmeasured assertion");
        } else {
            check(cases > 0 && acc == 1, "missing evidence");
        }
        for (j = 0u; j < claims->len; ++j) {
            check(claims->items[j]->type == J_STR, "sheet and measurements differ");
            if (strcmp(claims->items[j]->sval, oid) == 0) in_claims = 1;
        }
        check(in_claims, "sheet and measurements differ");
    }
    for (i = 0u; i < claims->len; ++i) {
        for (j = 0u; j < i; ++j) {
            check(strcmp(claims->items[i]->sval, claims->items[j]->sval) != 0, "sheet and measurements differ");
        }
    }

    snprintf(out->package, sizeof(out->package), "%s", id);
    snprintf(out->status, sizeof(out->status), "%s", status);
    jfree(sheet);
    jfree(proof);
    jfree(tests);
}

static EnvelopeResult verify_envelope(const char *root, const char *wanted) {
    static const char *const REQUIRED[8] = {
        "spec/sheet.json", "verify.sh", "receipts/checks.json",
        "src/test.c", "proof/scope.json", "spec/manual_JA.md", "spec/manual_EN.md",
        "spec/manual_DE.md"
    };
    FileIndex idx;
    EnvelopeResult res;
    char table_path[PATH_MAX + 64];
    char shared_v[PATH_MAX + 128];
    char shared_t1[PATH_MAX + 128];
    char shared_t2[PATH_MAX + 128];
    size_t i, raw_len = 0u, disk_len = 0u;
    uint8_t *raw, *disk;

    memset(&idx, 0, sizeof(idx));
    memset(&res, 0, sizeof(res));

    walk_dir(&idx, root, "", "", 0);
    if (idx.len > 1u) qsort(idx.items, idx.len, sizeof(IndexEntry), cmp_idx);

    for (i = 0u; i < 8u; ++i) {
        check(idx_find(&idx, REQUIRED[i]) != NULL, "incomplete");
    }
    check(idx_find(&idx, "receipts/verify.c") != NULL ||
          (snprintf(shared_v, sizeof(shared_v), "%s/../../scripts/verify_edition.c", root) < (int)sizeof(shared_v) &&
           file_exists_reg(shared_v)),
          "incomplete");
    check(idx_find(&idx, "spec/terms_DE.pdf") != NULL ||
          (snprintf(shared_t1, sizeof(shared_t1), "%s/../../LICENSES/terms_DE_Academic_NC_1_0.pdf", root) < (int)sizeof(shared_t1) &&
           file_exists_reg(shared_t1)) ||
          (snprintf(shared_t2, sizeof(shared_t2), "%s/../../LICENSES/terms_DE_MIT.pdf", root) < (int)sizeof(shared_t2) &&
           file_exists_reg(shared_t2)),
          "incomplete");
    check(snprintf(table_path, sizeof(table_path), "%s/receipts/SHA256SUMS", root) < (int)sizeof(table_path), "incomplete");
    check(file_exists_reg(table_path), "incomplete");

    /* Build canonical manifest text */
    for (i = 0u; i < idx.len; ++i) {
        raw_len += 64u + 2u + strlen(idx.items[i].rel) + 1u;
    }
    raw = (uint8_t *)xmalloc(raw_len + 1u);
    {
        size_t pos = 0u;
        for (i = 0u; i < idx.len; ++i) {
            size_t rlen = strlen(idx.items[i].rel);
            memcpy(raw + pos, idx.items[i].sha, 64u); pos += 64u;
            raw[pos++] = ' '; raw[pos++] = ' ';
            memcpy(raw + pos, idx.items[i].rel, rlen); pos += rlen;
            raw[pos++] = '\n';
        }
        raw[pos] = '\0';
    }
    disk = read_file_all(table_path, &disk_len);
    check(disk != NULL && disk_len == raw_len && memcmp(disk, raw, raw_len) == 0,
          "file set or contents differ");
    sha256_bytes_hex(raw, raw_len, res.manifest);
    free(disk);
    free(raw);

    if (wanted != NULL) {
        check(is_hex64(wanted) && strcmp(res.manifest, wanted) == 0, "untrusted manifest");
        res.pinned = 1;
    }
    res.files = idx.len;
    check_declared(root, &idx, &res);
    idx_free(&idx);
    return res;
}

/* ==================== Subprocess & Isolated Execution ==================== */

typedef struct {
    int exit_code;
    char *out;
    size_t out_len;
    char *err;
    size_t err_len;
} ProcRes;

static void proc_free(ProcRes *r) {
    free(r->out); free(r->err);
    r->out = r->err = NULL;
    r->out_len = r->err_len = 0u;
}

static void append_bytes(char **buf, size_t *len, size_t *cap, const char *src, size_t n) {
    if (*len + n + 1u > *cap) {
        size_t ncap = (*cap) ? *cap * 2u : 4096u;
        while (ncap < *len + n + 1u) ncap *= 2u;
        *buf = (char *)xrealloc(*buf, ncap);
        *cap = ncap;
    }
    memcpy(*buf + *len, src, n);
    *len += n;
    (*buf)[*len] = '\0';
}

extern char **environ;

static ProcRes run_isolated(const char *cwd, const char *root, char *const argv[]) {
    int out_pipe[2], err_pipe[2];
    pid_t pid;
    ProcRes res;
    size_t out_cap = 1u, err_cap = 1u;
    struct pollfd fds[2];
    int open_cnt = 2, status = 0;

    memset(&res, 0, sizeof(res));
    res.out = xstrdup("");
    res.err = xstrdup("");

    check(pipe(out_pipe) == 0 && pipe(err_pipe) == 0, "OSError");
    pid = fork();
    check(pid >= 0, "OSError");
    if (pid == 0) {
        char env_tmp[PATH_MAX + 16];
        char env_home[PATH_MAX + 16];
        char env_root[PATH_MAX + 32];
        char *envp[9];
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull >= 0) { dup2(devnull, STDIN_FILENO); close(devnull); }
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        if (chdir(cwd) != 0) _exit(126);
        snprintf(env_tmp, sizeof(env_tmp), "TMPDIR=%s", cwd);
        snprintf(env_home, sizeof(env_home), "HOME=%s", cwd);
        snprintf(env_root, sizeof(env_root), "TRISM_EDITION_ROOT=%s", root);
        envp[0] = "PATH=/usr/bin:/bin";
        envp[1] = env_tmp;
        envp[2] = env_home;
        envp[3] = "LC_ALL=C.UTF-8";
        envp[4] = "TZ=UTC";
        envp[5] = "SOURCE_DATE_EPOCH=1700000000";
        envp[6] = env_root;
        envp[7] = NULL;
        environ = envp;
        execvp(argv[0], argv);
        _exit(127);
    }

    close(out_pipe[1]);
    close(err_pipe[1]);
    fds[0].fd = out_pipe[0]; fds[0].events = POLLIN;
    fds[1].fd = err_pipe[0]; fds[1].events = POLLIN;

    while (open_cnt > 0) {
        int pr = poll(fds, 2, -1);
        int k;
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        for (k = 0; k < 2; ++k) {
            if (fds[k].fd < 0) continue;
            if (fds[k].revents & (POLLIN | POLLHUP | POLLERR)) {
                char tmp[4096];
                ssize_t r = read(fds[k].fd, tmp, sizeof(tmp));
                if (r > 0) {
                    if (k == 0) append_bytes(&res.out, &res.out_len, &out_cap, tmp, (size_t)r);
                    else append_bytes(&res.err, &res.err_len, &err_cap, tmp, (size_t)r);
                } else {
                    close(fds[k].fd);
                    fds[k].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    if (fds[0].fd >= 0) close(fds[0].fd);
    if (fds[1].fd >= 0) close(fds[1].fd);

    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) break;
    }
    res.exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : 128;
    return res;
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
                if (snprintf(child, sizeof(child), "%s/%s", path, ent->d_name) < (int)sizeof(child)) {
                    rm_rf(child);
                }
            }
            closedir(d);
        }
        rmdir(path);
    } else {
        unlink(path);
    }
}

static int is_relative_to(const char *child, const char *parent) {
    size_t plen = strlen(parent);
    if (strncmp(child, parent, plen) != 0) return 0;
    return child[plen] == '\0' || child[plen] == '/';
}

int main(int argc, char **argv) {
    const char *root_arg = ".";
    const char *manifest_wanted = NULL;
    int inventory_only = 0;
    char abs_root[PATH_MAX];
    struct stat st;
    EnvelopeResult r1;
    char result_sha[65];
    int i;

    umask(0077);
    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--inventory") == 0) {
            inventory_only = 1;
        } else if (strcmp(argv[i], "--manifest") == 0 && i + 1 < argc) {
            manifest_wanted = argv[++i];
        } else if (strcmp(argv[i], "--root") == 0 && i + 1 < argc) {
            root_arg = argv[++i];
        } else {
            fprintf(stderr, "Usage: verify [--root DIR] [--manifest SHA256] [--inventory]\n");
            return 2;
        }
    }

    check(realpath(root_arg, abs_root) != NULL, "package path");
    check(stat(abs_root, &st) == 0 && S_ISDIR(st.st_mode), "package path");

    r1 = verify_envelope(abs_root, manifest_wanted);

    if (!inventory_only) {
        char tmp_tpl[PATH_MAX];
        char *work;
        char abs_work[PATH_MAX];
        char bin_path[PATH_MAX + 64];
        char src_dir[PATH_MAX + 64];
        char test_c[PATH_MAX + 64];
        char kernels_c[PATH_MAX + 64];
        char oracle_c[PATH_MAX + 64];
        char repo_scripts[PATH_MAX + 64];
        struct stat st_sc;
        int has_repo_scripts = 0;
        char *cc_argv[20];
        int na = 0;
        ProcRes cp, rp;
        EnvelopeResult r2;

        {
            const char *tmp_base = getenv("TMPDIR");
            size_t bl;
            int tn;
            if (tmp_base == NULL || tmp_base[0] != '/') tmp_base = "/tmp";
            bl = strlen(tmp_base);
            while (bl > 1u && tmp_base[bl - 1u] == '/') bl--;
            tn = snprintf(tmp_tpl, sizeof(tmp_tpl), "%.*s/local-product-XXXXXX", (int)bl, tmp_base);
            check(tn > 0 && (size_t)tn < sizeof(tmp_tpl), "temporary directory path too long");
        }
        work = mkdtemp(tmp_tpl);
        check(work != NULL && realpath(work, abs_work) != NULL, "OSError");
        check(!is_relative_to(abs_work, abs_root), "use a separate temporary directory");

        snprintf(bin_path, sizeof(bin_path), "%s/test_bin", abs_work);
        snprintf(src_dir, sizeof(src_dir), "%s/src", abs_root);
        snprintf(test_c, sizeof(test_c), "%s/src/test.c", abs_root);
        snprintf(kernels_c, sizeof(kernels_c), "%s/src/kernels.c", abs_root);
        snprintf(oracle_c, sizeof(oracle_c), "%s/src/oracle.c", abs_root);
        if (snprintf(repo_scripts, sizeof(repo_scripts), "%s/../../scripts", abs_root) < (int)sizeof(repo_scripts) &&
            stat(repo_scripts, &st_sc) == 0 && S_ISDIR(st_sc.st_mode)) {
            has_repo_scripts = 1;
        }

        cc_argv[na++] = "cc";
        cc_argv[na++] = "-std=c99";
        cc_argv[na++] = "-D_XOPEN_SOURCE=700";
        cc_argv[na++] = "-O2";
        cc_argv[na++] = "-Wall";
        cc_argv[na++] = "-Wextra";
        cc_argv[na++] = "-Werror";
        cc_argv[na++] = "-I";
        cc_argv[na++] = src_dir;
        if (has_repo_scripts) {
            cc_argv[na++] = "-I";
            cc_argv[na++] = repo_scripts;
        }
        cc_argv[na++] = test_c;
        if (file_exists_reg(kernels_c)) cc_argv[na++] = kernels_c;
        if (file_exists_reg(oracle_c)) cc_argv[na++] = oracle_c;
        cc_argv[na++] = "-o";
        cc_argv[na++] = bin_path;
        cc_argv[na] = NULL;

        cp = run_isolated(abs_work, abs_root, cc_argv);
        if (cp.exit_code != 0 || cp.err_len != 0u) {
            if (cp.err_len > 0u) fwrite(cp.err, 1u, cp.err_len, stderr);
            proc_free(&cp);
            rm_rf(abs_work);
            fail("execution failed");
        }
        proc_free(&cp);

        {
            char *run_argv[2];
            run_argv[0] = bin_path;
            run_argv[1] = NULL;
            rp = run_isolated(abs_work, abs_root, run_argv);
        }

        if (rp.exit_code != 0 || rp.err_len != 0u || !is_nonblank_str(rp.out)) {
            if (rp.err_len > 0u) fwrite(rp.err, 1u, rp.err_len, stderr);
            proc_free(&rp);
            rm_rf(abs_work);
            fail("execution failed");
        }

        r2 = verify_envelope(abs_root, manifest_wanted);
        check(strcmp(r1.package, r2.package) == 0 && strcmp(r1.status, r2.status) == 0 &&
              strcmp(r1.manifest, r2.manifest) == 0 && r1.files == r2.files && r1.pinned == r2.pinned,
              "sample changed");

        sha256_bytes_hex((const uint8_t *)rp.out, rp.out_len, result_sha);

        /* Trim leading/trailing whitespace and print test output */
        {
            size_t s = 0u, e = rp.out_len;
            while (s < e && isspace((unsigned char)rp.out[s])) s++;
            while (e > s && isspace((unsigned char)rp.out[e - 1u])) e--;
            fwrite(rp.out + s, 1u, e - s, stdout);
            fputc('\n', stdout);
        }
        proc_free(&rp);
        rm_rf(abs_work);

        printf("{\"example_ran\": true, \"files\": %zu, \"manifest\": \"%s\", \"package\": \"%s\", \"pinned\": %s, \"result_sha256\": \"%s\", \"status\": \"%s\"}\n",
               r1.files, r1.manifest, r1.package, r1.pinned ? "true" : "false", result_sha, r1.status);
    } else {
        printf("{\"example_ran\": false, \"files\": %zu, \"manifest\": \"%s\", \"package\": \"%s\", \"pinned\": %s, \"status\": \"%s\"}\n",
               r1.files, r1.manifest, r1.package, r1.pinned ? "true" : "false", r1.status);
    }
    return 0;
}
