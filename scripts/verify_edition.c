/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Verify an edition and its bundled test, or pass --release to check a
 * complete version 0.43 source tree without executing any of its programs.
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
                if (cp == 0u || (cp >= 0xd800u && cp <= 0xdfffu)) { free(out); return NULL; }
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
    check(strcmp(jreq_str(rec, "schema", "readback identity"), "copull-originals/1") == 0 &&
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
    static const char *const LIC_KEYS[3] = { "document", "draft", "spdx" };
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
          strcmp(jreq_str(sheet, "schema", "datasheet layout"), "copull-sheet/1") == 0,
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
        char spath[PATH_MAX + 128], hbuf[65];
        const char *local_terms = idx_find(idx, "spec/MIT.txt");
        if (local_terms == NULL) {
            check(snprintf(spath, sizeof(spath), "%s/../../LICENSES/MIT.txt", root) < (int)sizeof(spath),
                  "licence path");
            hash_file_hex(spath, hbuf);
            local_terms = hbuf;
        }
        check(has_exact_keys(lic, LIC_KEYS, 3u) &&
              strcmp(doc_hash, local_terms) == 0 &&
              jreq_bool(lic, "draft", "terms reference") == draft &&
              strcmp(jreq_str(lic, "spdx", "terms reference"), "MIT") == 0,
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
    check(strcmp(jreq_str(tests, "schema", "observations"), "copull-checks/1") == 0 &&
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
    check(idx_find(&idx, "spec/MIT.txt") != NULL ||
          (snprintf(shared_t1, sizeof(shared_t1), "%s/../../LICENSES/MIT.txt", root) < (int)sizeof(shared_t1) &&
           file_exists_reg(shared_t1)),
          "missing MIT licence");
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
        snprintf(env_root, sizeof(env_root), "COPULL_EDITION_ROOT=%s", root);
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

/* Repository verification is read-only. The root inventory authenticates
   bytes only when its digest or the enclosing commit is trusted separately. */
#define RELEASE_PARENT "da712ac6400df9f794ca969e9173963012bf34e9"
#define RELEASE_AUTHOR "Natsuki Yamaguchi"
#define RELEASE_NC "LicenseRef-NatsukiYamaguchi-Academic-NC-1.0"
#define RELEASE_PATH (PATH_MAX + 512)

static void release_path(char dst[RELEASE_PATH], const char *dir, const char *name) {
    int n = snprintf(dst, RELEASE_PATH, "%s%s%s", dir, *dir ? "/" : "", name);
    check(n > 0 && n < RELEASE_PATH, "release path length");
}

static void release_walk(FileIndex *index_files, const char *root, const char *prefix, int depth) {
    char dir[RELEASE_PATH];
    DIR *handle;
    struct dirent *entry;
    size_t before = index_files->len;
    release_path(dir, root, prefix);
    handle = opendir(dir);
    check(handle != NULL, "release directory");
    for (;;) {
        char rel[RELEASE_PATH], path[RELEASE_PATH];
        const char *name;
        struct stat st;
        errno = 0;
        entry = readdir(handle);
        if (!entry) {
            check(errno == 0, "release directory read");
            break;
        }
        name = entry->d_name;
        if (!strcmp(name, ".") || !strcmp(name, "..") || (!depth && !strcmp(name, ".git"))) continue;
        check(depth < 16 && (is_component(name) || (*name == '@' && is_component(name + 1)) ||
              (!depth && !strcmp(name, ".github"))), "release filename");
        release_path(rel, prefix, name);
        check(strlen(rel) <= 460u, "release relative path length");
        record_seen_ci(index_files, rel);
        release_path(path, root, rel);
        check(lstat(path, &st) == 0 && (st.st_mode & 07000u) == 0u, "release entry");
        if (S_ISDIR(st.st_mode)) {
            release_walk(index_files, root, rel, depth + 1);
            continue;
        }
        check(S_ISREG(st.st_mode) && st.st_size > 0, "release file type");
        if (!strcmp(rel, "SHA256SUMS")) continue;
        if (index_files->len == index_files->cap) {
            check(index_files->cap < 16384u, "release file count");
            index_files->cap = index_files->cap ? 2u * index_files->cap : 256u;
            index_files->items = (IndexEntry *)xrealloc(index_files->items, index_files->cap * sizeof(IndexEntry));
        }
        index_files->items[index_files->len].rel = xstrdup(rel);
        hash_file_hex(path, index_files->items[index_files->len].sha);
        ++index_files->len;
    }
    check(closedir(handle) == 0 && index_files->len > before, "empty or unreadable release directory");
}

static void release_notice_path(const FileIndex *files, const char *path) {
    static const char suffix[] = ".license";
    const char *ext = strrchr(path, '.');
    char source[RELEASE_PATH];
    size_t n;
    if (!ext || strcmp(ext, suffix)) return;
    n = (size_t)(ext - path);
    check(n > 0u && n < sizeof(source), "notice filename");
    memcpy(source, path, n);
    source[n] = '\0';
    ext = strrchr(source, '.');
    check((!ext || strcmp(ext, suffix)) && idx_find(files, source) != NULL, "notice without source");
}

static void release_inventory(FileIndex *files, const char *root, const char *wanted) {
    char path[RELEASE_PATH], digest[65], line[640];
    size_t i;
    FILE *fp;
    release_walk(files, root, "", 0);
    qsort(files->items, files->len, sizeof(IndexEntry), cmp_idx);
    release_path(path, root, "SHA256SUMS");
    if (wanted) {
        hash_file_hex(path, digest);
        check(is_hex64(wanted) && !strcmp(digest, wanted), "release manifest digest");
    }
    fp = fopen(path, "rb");
    check(fp != NULL, "missing release inventory");
    for (i = 0; i < files->len; ++i) {
        char expected[640];
        int n = snprintf(expected, sizeof(expected), "%s  %s\n", files->items[i].sha, files->items[i].rel);
        release_notice_path(files, files->items[i].rel);
        check(n > 0 && (size_t)n < sizeof(expected), "release inventory entry");
        if (!fgets(line, (int)sizeof(line), fp) || strcmp(line, expected)) {
            fprintf(stderr, "Expected %s", expected);
            fail("release inventory mismatch");
        }
    }
    check(fgetc(fp) == EOF && !ferror(fp) && fclose(fp) == 0, "release inventory end");
}

static const JVal *release_array(const JVal *obj, const char *field) {
    const JVal *a = jget(obj, field);
    check(a && a->type == J_ARR, field);
    return a;
}

static void release_equal(const JVal *obj, const char *field, const char *value) {
    check(!strcmp(jreq_str(obj, field, field), value), field);
}

static const JVal *release_lookup(const JVal *rows, const char *field, const char *value) {
    const JVal *result = NULL;
    size_t i;
    for (i = 0; i < rows->len; ++i) {
        const JVal *row = rows->items[i];
        if (!strcmp(jreq_str(row, field, field), value)) {
            check(!result, "duplicate release row");
            result = row;
        }
    }
    check(result != NULL, field);
    return result;
}

static const char *release_digest(const FileIndex *files, const char *rel) {
    const char *digest = idx_find(files, rel);
    if (!digest) {
        fprintf(stderr, "Missing %.460s\n", rel);
        fail("unlisted release path");
    }
    return digest;
}

static void release_header(const JVal *obj, const char *schema) {
    release_equal(obj, "schema", schema);
    release_equal(obj, "version", "0.43");
    release_equal(obj, "author", RELEASE_AUTHOR);
    release_equal(obj, "base_commit", RELEASE_PARENT);
    release_equal(obj, "repository", "https://github.com/copull-ai/proofs");
    release_equal(obj, "website", "https://copull.ai");
}

static char *release_text(const char *root, const char *rel) {
    char path[RELEASE_PATH];
    char *text;
    size_t n = 0;
    release_path(path, root, rel);
    text = (char *)read_file_all(path, &n);
    check(text && n && !memchr(text, 0, n), "release text");
    return text;
}

static void release_banner(const char *root) {
    char *citation = release_text(root, "CITATION.cff");
    char *intro = release_text(root, "README.md");
    char *toolchain = release_text(root, "lean-toolchain");
    const char *line = strstr(citation, "\nversion: ");
    check(line && !strncmp(line, "\nversion: \"0.43\"\n", strlen("\nversion: \"0.43\"\n")) &&
          !strstr(line + 1, "\nversion: "), "citation version");
    {
        const char *heading = strstr(citation, "\ntitle: \"");
        const char *eol = strchr(intro, '\n');
        size_t length;
        check(heading && eol && !strncmp(intro, "# ", 2u) && eol > intro + 2, "citation title");
        length = (size_t)(eol - (intro + 2));
        heading += strlen("\ntitle: \"");
        check(!strncmp(heading, intro + 2, length) && !strncmp(heading + length, "\"\n", 2u) &&
              !strstr(heading, "\ntitle: "), "citation title");
    }
    check(strstr(citation, "family-names: \"Yamaguchi\"") && strstr(citation, "given-names: \"Natsuki\"") &&
          strstr(citation, "repository-code: \"https://github.com/copull-ai/proofs\""), "citation provenance");
    check(strstr(intro, "**Version 0.43 ") && strstr(intro, "](CONTRIBUTIONS.json)") &&
          strstr(intro, "](CATALOGUE_MANIFEST.json)"), "release introduction");
    check(!strcmp(toolchain, "leanprover/lean4:v4.36.0\n"), "Lean toolchain");
    free(citation);
    free(intro);
    free(toolchain);
}

static void release_licensed(const FileIndex *files, const char *root, const char *rel, const char *id) {
    char side[512], tag[160];
    char *text;
    const char *line;
    int k;
    check(!strcmp(id, "MIT") || !strcmp(id, "CC-BY-4.0") || !strcmp(id, RELEASE_NC) ||
          !strcmp(id, RELEASE_NC " AND CC-BY-NC-4.0"), "release licence");
    k = snprintf(side, sizeof(side), "%s.license", rel);
    check(k > 0 && (size_t)k < sizeof(side), "notice path");
    text = release_text(root, idx_find(files, side) ? side : rel);
    k = snprintf(tag, sizeof(tag), "SPDX-License-" "Identifier: %s", id);
    check(k > 0 && (size_t)k < sizeof(tag), "licence length");
    line = strstr(text, tag);
    check(line != NULL, "licence mismatch");
    line += k;
    while (*line == ' ' || *line == '\t') ++line;
    check(!*line || *line == '\n' || *line == '\r' || !strncmp(line, "*/", 2u), "licence suffix");
    check(strstr(text, RELEASE_AUTHOR) && strstr(text, "https://copull.ai") &&
          strstr(text, "https://github.com/copull-ai/proofs"), "source attribution");
    free(text);
}

static void release_names(const JVal *roots, const JVal *shown) {
    size_t i;
    check(roots->len > 0 && shown->len > 0, "missing theorem roots");
    for (i = 0; i < shown->len; ++i) {
        size_t k;
        int found = 0;
        const JVal *s = shown->items[i];
        check(s->type == J_STR && is_nonblank_str(s->sval), "theorem name");
        for (k = 0; k < i; ++k)
            check(strcmp(shown->items[k]->sval, s->sval) != 0, "duplicate theorem name");
        for (k = 0; k < roots->len; ++k) {
            const JVal *r = roots->items[k];
            check(r->type == J_STR && is_nonblank_str(r->sval), "invalid theorem root");
            if (!strcmp(r->sval, s->sval)) found = 1;
        }
        check(found, "catalogue theorem missing from source record");
    }
}

static void release_subject(const char *root, const char *dir, const char *rel,
                            const char *sha, const JVal *listed) {
    char sheet[RELEASE_PATH], path[RELEASE_PATH];
    JVal *scope, *receipt;
    const JVal *subjects, *images, *image, *roots, *allowed;
    struct stat st;
    const char *name = rel + strlen(dir) + 1u;
    release_path(sheet, dir, "proof/scope.json");
    scope = read_json(root, sheet);
    release_equal(scope, "lean", "4.36.0");
    subjects = jget(scope, "subjects");
    release_equal(subjects, name, sha);
    release_path(sheet, dir, "receipts/originals.json");
    receipt = read_json(root, sheet);
    release_equal(receipt, "lean", "4.36.0");
    images = release_array(receipt, "images");
    check(subjects->len == images->len, "source record count");
    image = release_lookup(images, "name", name);
    release_equal(image, "sha256", sha);
    release_path(path, root, rel);
    check(stat(path, &st) == 0 && st.st_size == jreq_int(image, "bytes", "source bytes"), "source size");
    check(jreq_int(image, "explicit_imports", "imports") == 0 &&
          jreq_int(image, "constants", "constants") > 0 &&
          release_array(image, "axioms")->len == 0u, "module scope");
    allowed = jget(image, "permitted_axioms");
    check(!allowed || (allowed->type == J_ARR && !allowed->len), "axiom allowance");
    roots = release_array(image, "roots");
    release_names(roots, roots);
    if (listed) {
        release_equal(image, "leanchecker", "pass");
        check(jreq_int(image, "nanoda_declarations", "external count") > 0, "external count");
        release_names(roots, release_array(listed, "theorems"));
    }
    jfree(receipt);
    jfree(scope);
}

static void release_check_group(const FileIndex *files, const char *root, const char *dir) {
    char path[RELEASE_PATH];
    const JVal *subjects;
    size_t i;
    JVal *scope;
    release_path(path, dir, "proof/scope.json");
    scope = read_json(root, path);
    subjects = jget(scope, "subjects");
    check(subjects && subjects->type == J_OBJ && subjects->len > 0u, "source group");
    for (i = 0; i < subjects->len; ++i) {
        const char *name = subjects->members[i].key;
        check(!strncmp(name, "proof/", 6u) && is_component(name + 6u) && ends_with_lean_ci(name), "subject path");
        release_path(path, dir, name);
        release_equal(subjects, name, release_digest(files, path));
    }
    jfree(scope);
}

static void release_modules(const FileIndex *files, const char *root, const JVal *catalogue) {
    const JVal *rows = release_array(catalogue, "certificates");
    size_t i, certs = 0, pure = 0;
    const char *previous = NULL;
    for (i = 0; i < files->len; ++i) {
        const IndexEntry *file = &files->items[i];
        const char *rel = file->rel, *cut;
        char dir[512];
        size_t n;
        const JVal *row = NULL;
        if (!ends_with_lean_ci(rel)) continue;
        if (!strncmp(rel, "certificates/", 13u)) {
            ++certs;
            row = release_lookup(rows, "lean_path", rel);
            release_equal(row, "source_sha256", file->sha);
            release_licensed(files, root, rel, jreq_str(row, "license", "licence"));
        } else if (!strncmp(rel, "pure-math/", 10u)) {
            ++pure;
        } else {
            check(!strncmp(rel, "selected/", 9u) || !strncmp(rel, "physics/", 8u) ||
                  !strncmp(rel, "industrial-classic/", 19u), "unknown Lean source");
            continue;
        }
        cut = strstr(rel, "/proof/");
        check(cut && is_component(cut + 7u), "release module path");
        n = (size_t)(cut - rel);
        check(n > 0u && n < sizeof(dir), "release module directory");
        memcpy(dir, rel, n);
        dir[n] = 0;
        if (!previous || strncmp(previous, rel, n + 1u)) release_check_group(files, root, dir);
        release_subject(root, dir, rel, file->sha, row);
        previous = rel;
    }
    check(certs == rows->len && pure == 29u, "release module coverage");
}

static void release_references(const FileIndex *files, const JVal *cat) {
    const JVal *selected = release_array(cat, "selected");
    const JVal *dispatches = release_array(cat, "formal_proof_dispatches");
    size_t i;
    check(selected->len == 30u && dispatches->len == 9u, "catalogue references");
    for (i = 0; i < dispatches->len; ++i) {
        const JVal *row = dispatches->items[i];
        const char *rel = jreq_str(row, "lean_path", "dispatch path");
        check(!strncmp(rel, "pure-math/proof/", 16u), "dispatch directory");
        (void)release_lookup(dispatches, "lean_path", rel);
        release_equal(row, "source_sha256", release_digest(files, rel));
    }
    for (i = 0; i < selected->len; ++i) {
        const JVal *row = selected->items[i], *sources = release_array(row, "sources");
        const char *dir = jreq_str(row, "folder", "selected folder");
        size_t j;
        check(!strncmp(dir, "selected/@", 10u) && sources->len, "selected directory");
        (void)release_lookup(selected, "folder", dir);
        for (j = 0; j < sources->len; ++j) {
            char rel[RELEASE_PATH];
            const JVal *src = sources->items[j];
            const char *f = jreq_str(src, "filename", "selected filename");
            (void)release_lookup(sources, "filename", f);
            release_path(rel, dir, f);
            release_equal(src, "source_sha256", release_digest(files, rel));
        }
    }
}

static void release_artifact(const char *root, const FileIndex *files, const JVal *item,
                             const char *role, const char *prefix, const char *suffix) {
    char field[64], license[64];
    const char *path = jreq_str(item, role, role);
    size_t n = strlen(path), len = strlen(suffix);
    check(n > strlen(prefix) + len && !strncmp(path, prefix, strlen(prefix)) &&
          !strcmp(path + n - len, suffix), "artifact location");
    check(strlen(role) < 40u, "role length");
    (void)snprintf(field, sizeof(field), "%s_sha256", role);
    (void)snprintf(license, sizeof(license), "%s_license", role);
    release_equal(item, field, release_digest(files, path));
    release_licensed(files, root, path, jreq_str(item, license, "artifact license"));
}

static void release_symbols(const char *root, const JVal *item) {
    const JVal *symbols = release_array(item, "symbols");
    const char *kernel = jreq_str(item, "kernel", "kernel path");
    char *source = release_text(root, kernel);
    size_t i;
    check(symbols->len && symbols->len <= 64u, "number of generated functions");
    for (i = 0; i < symbols->len; ++i) {
        char needle[128];
        const JVal *entry = symbols->items[i];
        const char *p;
        size_t k;
        int exists = 0;
        check(entry->type == J_STR && !strncmp(entry->sval, "l_", 2u) &&
              strlen(entry->sval) < 120u, "function name");
        for (p = entry->sval; *p; ++p) {
            check(isalnum((unsigned char)*p) || *p == '_', "function name character");
        }
        for (k = 0; k < i; ++k)
            check(strcmp(symbols->items[k]->sval, entry->sval) != 0, "duplicate function");
        (void)snprintf(needle, sizeof(needle), " %s(", entry->sval);
        for (p = source; (p = strstr(p, needle)) != NULL; ++p) {
            const char *end = strchr(p, '\n');
            const char *line = p;
            while (line > source && line[-1] != '\n') --line;
            if (end && end > p + 1 && end[-1] == '{' && end[-2] == ')' &&
                (!strncmp(line, "LEAN_EXPORT ", 12u) || !strncmp(line, "COPULL_Q_", 9u))) {
                exists = 1;
                break;
            }
        }
        check(exists, "generated definition missing");
    }
    free(source);
}

static void release_rust(const char *root, const FileIndex *files, const JVal *item,
                         const char *prefix, const char *license, size_t expected) {
    const JVal *members = release_array(item, "rust");
    size_t i, count = 0u, prefix_len = strlen(prefix);
    for (i = 0; i < files->len; ++i) {
        const IndexEntry *f = &files->items[i];
        size_t n = strlen(f->rel);
        const JVal *row;
        if (n <= prefix_len + 3u || strncmp(f->rel, prefix, prefix_len) ||
            strcmp(f->rel + n - 3u, ".rs")) continue;
        row = release_lookup(members, "path", f->rel);
        release_equal(row, "sha256", f->sha);
        release_equal(row, "license", license);
        release_licensed(files, root, f->rel, license);
        ++count;
    }
    check(count == expected && count == members->len, "Rust sources");
}

static int64_t release_count(const JVal *row, const char *field);
/* The coverage scan and the two copies of the byte stream have separate
   purposes. Neither records a proof-checker verdict. */
static void release_projection(const char *root, const FileIndex *files, const char *side,
                               const JVal *entry, const JVal *source, int solution) {
    const char *dir = "certificates/ndjson-slicer/receipts";
    const JVal *lanes = release_array(entry, "lanes");
    const JVal *scan, *verified, *pair, *bytes, *view, *lane;
    JVal *coverage, *period;
    char path[RELEASE_PATH];
    size_t i;
    const char *dims[] = {"names", "levels", "expressions", "declarations"};
    const char *cols[] = {"names", "levels", "exprs", "decls"};
    const char *raw = jreq_str(entry, "raw_sha256", "input digest");
    const char *plan = jreq_str(entry, "plan_body_sha256", "membership digest");
    int64_t rows = 1;

    release_path(path, dir, "coverage-checks.json");
    coverage = read_json(root, path);
    scan = jget(coverage, "closure_check");
    release_equal(scan, "file", "c99/verify_memberships.c");
    release_equal(scan, "sha256", release_digest(files, "certificates/ndjson-slicer/c99/verify_memberships.c"));
    verified = jget(jget(jget(scan, "results"), side), "verification");
    release_equal(verified, "source_sha256", raw);
    release_equal(verified, "plan_body_sha256", plan);
    release_equal(verified, "cover", "000000007fffffff");
    check(jreq_bool(verified, "closure", "closure") && jreq_bool(verified, "covered", "coverage") &&
          release_count(verified, "target_rows") == 3858 && release_count(verified, "target_names") == 3858 &&
          release_count(verified, "bytes") == release_count(source, "bytes") &&
          release_count(verified, "lines") == release_count(source, "lines"), "coverage totals");
    for (i = 0u; i < 4u; ++i)
        check(release_count(verified, dims[i]) == release_count(source, solution ? dims[i] : cols[i]),
              "coverage inventory");

    release_path(path, dir, "paired-period.json");
    period = read_json(root, path);
    release_equal(period, "name", "Results.periodRings");
    check(lanes->len > 5u && release_count(period, "lane") == 5, "paired lane");
    lane = lanes->items[5];
    pair = jget(jget(period, "results"), side);
    view = jget(pair, "both_ledgers");
    bytes = jget(pair, "comparison");
    release_equal(view, "source_sha256", raw);
    release_equal(view, "plan_body_sha256", plan);
    release_equal(view, "lanes", "0000000000000020");
    release_equal(bytes, "comparison", "bytewise");
    release_equal(bytes, "sha256", jreq_str(view, "sha256", "slice digest"));
    check(release_count(lane, "lane") == 5 && release_count(view, "stubs") == 0 &&
          jreq_bool(view, "canonical", "dense order") && jreq_bool(bytes, "identical", "same bytes") &&
          !jreq_bool(pair, "checker_invoked_by_this_test", "test scope"), "paired stream scope");
    for (i = 0u; i < 4u; ++i) {
        int64_t n = release_count(lane, dims[i]);
        check(n == release_count(view, cols[i]), "paired stream inventory");
        rows += n;
    }
    check(rows == release_count(view, "lines") && rows == release_count(bytes, "lines") &&
          release_count(view, "source_lines") == release_count(verified, "lines") &&
          release_count(view, "raw_edges") == release_count(verified, "wire_edges") &&
          release_count(view, "bytes") == release_count(bytes, "bytes") &&
          is_hex64(jreq_str(view, "sha256", "slice digest")), "paired stream totals");
    jfree(period);
    jfree(coverage);
}

/* Check physical rows, including copied boundaries. The suffix is counted
   once by subtracting the origins in the prefix from the second piece. */
static void release_partition(const char *root, const JVal *solution, const JVal *pair) {
    JVal *doc = read_json(root, "certificates/ndjson-slicer/receipts/physical-partition.json");
    const JVal *tables = jget(doc, "tables_excluding_header_and_implicit_zeros");
    const JVal *layout = jget(doc, "physical_layout_including_header");
    const JVal *starts = jget(layout, "literal_prefix");
    const JVal *ends = jget(layout, "dense_B");
    const JVal *copied = jget(layout, "retained_prefix_in_B");
    const JVal *cmp = jget(doc, "comparator");
    const JVal *interval = jget(doc, "interval");
    const char *dims[] = {"names", "levels", "expressions", "declarations"};
    const char *cols[] = {"names", "levels", "exprs", "decls"};
    int64_t prefix = 1, suffix = 0, imports = 1;
    size_t i;

    release_equal(doc, "source_sha256", jreq_str(solution, "sha256", "source digest"));
    release_equal(doc, "plan_sha256", jreq_str(pair, "plan_sha256", "reference plan"));
    for (i = 0u; i < 4u; ++i) {
        const JVal *col = jget(tables, dims[i]);
        int64_t a = release_count(starts, cols[i]), b = release_count(ends, cols[i]);
        int64_t r = release_count(copied, cols[i]), n = release_count(col, "suffix_unique");
        check(a == release_count(col, "literal_prefix") && b == release_count(col, "dense_suffix_with_imports") &&
              r == release_count(col, "origins_in_prefix") && r <= a && b == n + r &&
              a + n == release_count(solution, dims[i]) && a + n == release_count(col, "original") &&
              release_count(col, "suffix_missing") == 0, "source partition");
        prefix += a;
        suffix += n;
        imports += r;
    }
    check(prefix == release_count(starts, "rows") && prefix == release_count(interval, "prefix_through_line") &&
          imports == release_count(copied, "rows") && imports + suffix == release_count(ends, "rows") &&
          prefix + suffix == release_count(solution, "lines") &&
          prefix + suffix == release_count(interval, "last_line"), "physical line counts");
    check(release_count(doc, "retained_original_imports") + release_count(doc, "typed_import_obligations") ==
          release_count(copied, "decls") && release_count(cmp, "prefix") + release_count(cmp, "suffix") == 3858 &&
          release_count(cmp, "typed_comparator_imports") == release_count(cmp, "prefix_in_suffix") &&
          release_count(cmp, "prefix_in_suffix") <= release_count(cmp, "prefix") &&
          release_count(cmp, "prefix_in_suffix") <= release_count(doc, "typed_import_obligations"),
          "import obligations");
    jfree(doc);
}


/* Bind the independent locator and inventory on each side to the same
   source, selection plan and expanded requests as the comparison. */
static void release_side(const char *root, const FileIndex *files, const JVal *report,
                         const JVal *source, int solution) {
    const char *side = solution ? "solution" : "challenge";
    const char *dir = "certificates/ndjson-slicer/receipts";
    const char *locator = solution ? "solution-locator.tsv" : "challenge-locator.tsv";
    const char *request = solution ? "solution.txt" : "challenge.txt";
    const JVal *pair = jget(jget(report, "membership"), side);
    const JVal *totals;
    char path[RELEASE_PATH];
    JVal *entry;
    release_path(path, dir, solution ? "solution.json" : "challenge.json");
    entry = read_json(root, path);
    release_equal(entry, "comparator_sha256", jreq_str(report, "comparator_sha256", "comparator digest"));
    release_equal(entry, "raw_sha256", jreq_str(pair, "source_sha256", "source digest"));
    release_equal(entry, "plan_sha256", jreq_str(pair, "plan_sha256", "plan digest"));
    release_equal(entry, "request_sha256", jreq_str(jget(report, "requests"), request, "request digest"));
    release_equal(entry, "locator", locator);
    release_path(path, dir, locator);
    release_equal(entry, "locator_sha256", release_digest(files, path));
    release_path(path, "certificates/ndjson-slicer/requests", solution ? "solution.ids" : "challenge.ids");
    release_equal(entry, "indices_sha256", release_digest(files, path));
    totals = jget(entry, "union");
    release_equal(totals, "mask_hex", "000000007fffffff");
    check(release_count(totals, "targets") == 3858 &&
          release_count(totals, "names") == release_count(source, "names") &&
          release_count(totals, "levels") == release_count(source, "levels") &&
          release_count(totals, "expressions") == release_count(source, solution ? "expressions" : "exprs") &&
          release_count(totals, "declarations") == release_count(source, solution ? "declarations" : "decls"),
          "stream inventory");
    release_projection(root, files, side, entry, source, solution);
    jfree(entry);
}

static int64_t release_count(const JVal *row, const char *field) {
    int64_t n = jreq_int(row, field, field);
    /* Bound each term before summing counts across lanes or 60 modules.
       This also bounds arithmetic on an unauthenticated input. */
    check(n >= 0 && n <= INT64_MAX / 64, "count range");
    return n;
}

static void release_membership(const JVal *report, const JVal *audit, const JVal *solution) {
    const JVal *pairs = jget(report, "membership");
    const JVal *sources[] = {audit, solution};
    const char *names[] = {"challenge", "solution"};
    int64_t compared = 0, positive = 0;
    size_t i;
    for (i = 0u; i < 2u; ++i) {
        const JVal *pair = jget(pairs, names[i]);
        int64_t rows = release_count(pair, "rows");
        int64_t bits = release_count(pair, "compared");
        int64_t kept = release_count(pair, "positive");
        release_equal(pair, "source_sha256", jreq_str(sources[i], i ? "sha256" : "source_sha256", "source"));
        check(is_hex64(jreq_str(pair, "plan_sha256", "paired plan")) &&
              rows + 1 == release_count(sources[i], "lines") && rows * 29 == bits &&
              kept > 0 && kept <= bits && release_count(pair, "mismatches") == 0,
              "per-source membership");
        compared += bits;
        positive += kept;
    }
    check(release_count(pairs, "compared") == compared && release_count(pairs, "positive") == positive &&
          release_count(pairs, "mismatches") == 0, "combined membership");
}

static void release_prefix(const JVal *report) {
    const JVal *prefix = jget(report, "prefix");
    const JVal *policies = release_array(prefix, "policies");
    int64_t lines = release_count(prefix, "lines");
    size_t i;
    check(lines == INT64_C(1000000) && policies->len == 3u &&
          is_hex64(jreq_str(prefix, "source_sha256", "prefix digest")) &&
          is_hex64(jreq_str(prefix, "plan_sha256", "prefix plan")), "prefix information");
    for (i = 0u; i < policies->len; ++i) {
        const JVal *p = policies->items[i];
        int64_t stubs = release_count(p, "stubs");
        int64_t decls = release_count(p, "decls");
        int64_t cut = release_count(p, "cut");
        check(release_count(p, "lane") == (int64_t)i && release_count(p, "keep") < cut && cut <= lines &&
              stubs > 0 && stubs <= decls && decls <= release_count(prefix, "declarations") &&
              stubs == release_count(p, "linked") && release_count(p, "events") >= decls &&
              is_hex64(jreq_str(p, "sha256", "slice digest")), "prefix policy");
    }
}

static void release_lambdas(const JVal *capacity, const JVal *solution) {
    const JVal *lambdas = jget(capacity, "lambdas");
    const JVal *cones = release_array(solution, "single_root_rows");
    const JVal *source = jget(solution, "constructor_rows");
    const char *groups[] = {"full", "selected"};
    int64_t limit = release_count(lambdas, "capacity");
    size_t i;
    check(limit == INT64_C(67108864) && release_count(lambdas, "selected_rank") == 7 &&
          cones->len == 29u && release_count(cones->items[6], "rank") == 7, "lambda capacity");
    release_equal(lambdas, "selected_target", jreq_str(cones->items[6], "target", "seventh target"));
    for (i = 0u; i < 2u; ++i) {
        const JVal *group = jget(lambdas, groups[i]);
        int64_t bound = release_count(group, "lower_bound");
        int64_t rows = release_count(group, "rows");
        check(rows == release_count(i ? cones->items[6] : source, "lam") && rows >= bound &&
              bound > limit && bound - limit == release_count(group, "excess_lower_bound"),
              "lambda lower bound");
    }
}

/* The two locators refer to the same comparator order. Read the masks
   directly and compare them with the eight independently checked inputs. */
static char *release_column(char *at, char delimiter, int radix, uint64_t *value) {
    char *end;
    const char *digits = radix == 16 ? "0123456789abcdef" : "0123456789";
    size_t n = strspn(at, digits);
    unsigned long long parsed;
    check(n && at[n] == delimiter && (radix == 16 ? n == 16u : n <= 10u), "locator field");
    errno = 0;
    parsed = strtoull(at, &end, radix);
    check(errno == 0 && end == at + n, "locator integer");
    *value = (uint64_t)parsed;
    return end + 1;
}

static void release_masks(const char *root, int side, uint64_t *mask, unsigned char *direct,
                          uint32_t *lines, uint32_t *groups, uint32_t *names) {
    const char *table = side ? "certificates/ndjson-slicer/receipts/solution-locator.tsv"
                             : "certificates/ndjson-slicer/receipts/challenge-locator.tsv";
    const char *header = side ? "index\tdeclaration\tline\tname_id\tmask\n"
                              : "index\tdeclaration\tline\tname_id\tmask\tdirect_hole\n";
    char *text = release_text(root, table);
    char *at;
    size_t i;
    check(!strncmp(text, header, strlen(header)), "locator header");
    at = text + strlen(header);
    for (i = 1u; i <= 3858u; ++i) {
        uint64_t position, field;
        unsigned int k;
        at = release_column(at, '\t', 10, &position);
        check(position == (uint64_t)i, "locator order");
        for (k = 0; k < 3u; ++k) {
            at = release_column(at, '\t', 10, &field);
            check(field > 0u && field <= UINT32_MAX, "locator field");
            if (k == 1u) lines[i] = (uint32_t)field;
            if (k == 0u && groups) groups[i] = (uint32_t)field;
            if (k == 2u && names) names[i] = (uint32_t)field;
        }
        at = release_column(at, side ? '\n' : '\t', 16, &mask[i]);
        if (!side) {
            at = release_column(at, '\n', 10, &field);
            check(field <= 1u, "locator classification");
            direct[i] = (unsigned char)field;
        }
    }
    check(!*at, "locator length");
    free(text);
}

/* Rebuild both ordinal tables from the two input locators and the recorded
   classifications. A matching digest binds the order as well as the counts.
   The classifications are observations about types, not proof judgments. */
static void release_shapes(const JVal *ledger, const unsigned char *direct,
                           const uint32_t *challenge, const uint32_t *solution) {
    static const char *const labels[] = {"exact", "display", "annotation", "both"};
    static const char first[] = "index\texact\tlevels\tanonymous\tanonymous_levels\tparser\tparser_levels\tdirect\n";
    static const char second[] = "ordinal\tdirect\tchallenge_row\tsolution_row\tdifference\n";
    const JVal *shape = jget(ledger, "statement_shapes");
    const JVal *all = release_array(shape, "totals"), *holes = release_array(shape, "direct_holes");
    const JVal *names = release_array(shape, "classes");
    const JVal *indices = release_array(shape, "direct_indices_with_different_binderInfo");
    const char *order = jreq_str(shape, "by_ordinal", "ordinal classes");
    int64_t total[4] = {0}, selected[4] = {0};
    Sha256Ctx pairs, joined;
    char row[128], digest[65];
    size_t i, used = 0u;
    check(strlen(order) == 3858u && all->len == 4u && holes->len == 4u && names->len == 4u,
          "ordinal dimensions");
    sha256_init(&pairs);
    sha256_init(&joined);
    sha256_update(&pairs, (const uint8_t *)first, sizeof(first) - 1u);
    sha256_update(&joined, (const uint8_t *)second, sizeof(second) - 1u);
    for (i = 1u; i <= 3858u; ++i) {
        char digit = order[i - 1u];
        unsigned int group;
        int n;
        check(digit >= '0' && digit <= '3', "ordinal classification");
        group = (unsigned int)(digit - '0');
        ++total[group];
        if (direct[i]) {
            ++selected[group];
            if (group >= 2u) {
                check(used < indices->len && indices->items[used]->type == J_INT &&
                      indices->items[used]->ival == (int64_t)i, "binder index");
                ++used;
            }
        }
        n = snprintf(row, sizeof(row), "%zu\t%d\t%d\t%d\t%d\t1\t1\t%d\n",
                     i, group == 0u, group == 0u, group < 2u, group < 2u, (int)direct[i]);
        check(n > 0 && (size_t)n < sizeof(row), "pair encoding");
        sha256_update(&pairs, (const uint8_t *)row, (size_t)n);
        n = snprintf(row, sizeof(row), "%zu\t%d\t%lu\t%lu\t%s\n", i, (int)direct[i],
                     (unsigned long)challenge[i], (unsigned long)solution[i], labels[group]);
        check(n > 0 && (size_t)n < sizeof(row), "ordinal encoding");
        sha256_update(&joined, (const uint8_t *)row, (size_t)n);
    }
    for (i = 0u; i < 4u; ++i) {
        check(names->items[i]->type == J_STR && !strcmp(names->items[i]->sval, labels[i]) &&
              all->items[i]->type == J_INT && all->items[i]->ival == total[i] &&
              holes->items[i]->type == J_INT && holes->items[i]->ival == selected[i],
              "ordinal counts");
    }
    check(used == indices->len && release_count(shape, "same_declaration_name") == 3858 &&
          release_count(shape, "same_ordered_level_parameters") == 3858 &&
          release_count(shape, "identical_with_binder_names_omitted") == total[0] + total[1] &&
          release_count(shape, "identical_with_binder_names_and_flags_omitted") == 3858,
          "type comparison scope");
    sha256_final_hex(&pairs, digest);
    release_equal(shape, "ordinal_tsv_sha256", digest);
    sha256_final_hex(&joined, digest);
    release_equal(shape, "ordinal_with_rows_sha256", digest);
}


/* Map a requested theorem to its source unit twice. A source line and
   its declaration ordinal must land in the same interval. Bit 33 marks
   the suffix selection and hence a cut for a theorem in the prefix. */
static void release_target_units(const JVal *report, const uint32_t *questions, const uint32_t *answers,
                                 const uint32_t *groups, const uint32_t *names, const uint64_t *bits,
                                 const unsigned char *direct) {
    const JVal *record = jget(jget(report, "checks"), "checks_completed");
    const JVal *units = release_array(record, "units");
    const int64_t tags[] = {24,31,56,63};
    int64_t end_line[59], end_group[59], g = 11357, hits[59][4] = {{0}};
    size_t i, k, j;
    Sha256Ctx ctx;
    char line[128], digest[65];
    check(units->len == 59u, "unit endpoints");
    for (i = 0; i < units->len; ++i) {
        const JVal *u = units->items[i];
        g += release_count(u, "declaration_groups");
        end_group[i] = g;
        end_line[i] = release_count(u, "last_row") + (i < 29u ? 0 : 850000000 - 33236932);
        check(!i || end_line[i] > end_line[i-1u], "increasing source lines");
    }
    check(g == 2314919 && end_line[58] == 1714615667, "last source position");
    sha256_init(&ctx);
    for (i = 1u; i <= 3858u; ++i) {
        unsigned cell;
        int n;
        for (k = 0; k < 59u && groups[i] > end_group[k]; ++k) { }
        check(k < 59u && groups[i] > 11357u && answers[i] <= end_line[k] &&
              answers[i] > (k ? end_line[k-1u] : 1000000) && names[i] > 0u,
              "requested source interval");
        cell = 2u * direct[i] + (unsigned)(k < 29u && ((bits[i] >> 33) & UINT64_C(1)));
        check(cell < 4u, "target classification");
        ++hits[k][cell];
        n = snprintf(line, sizeof(line), "%u\t%lu\t%lu\t%lu\t%lu\tSol%03u\t%u\n",
                     (unsigned)i, (unsigned long)questions[i], (unsigned long)groups[i],
                     (unsigned long)answers[i], (unsigned long)names[i], (unsigned)k + 1u,
                     (unsigned)tags[cell]);
        check(n > 0 && (size_t)n < sizeof(line), "target row length");
        sha256_update(&ctx, (const uint8_t *)line, (size_t)n);
    }
    for (i = 0; i < units->len; ++i) {
        const JVal *pairs = release_array(units->items[i], "selection_counts");
        for (j = 0; j < pairs->len; ++j) {
            const JVal *pair = pairs->items[j];
            check(pair->type == J_ARR && pair->len == 2u &&
                  pair->items[0]->type == J_INT && pair->items[1]->type == J_INT, "target count pair");
            for (k = 0; k < 4u; ++k)
                if (pair->items[0]->ival == tags[k]) {
                    check(pair->items[1]->ival == hits[i][k], "targets per unit");
                    hits[i][k] = 0;
                }
        }
        for (k = 0; k < 4u; ++k) check(!hits[i][k], "target count missing");
    }
    sha256_final_hex(&ctx, digest);
    release_equal(jget(record, "overlap"), "target_positions_sha256", digest);
}


static void release_comparisons(const char *root, const JVal *ledger, const JVal *report) {
    static const char *const keys[] = {"con_ron", "con_ron_compare", "con_leche", "con_leche_compare"};
    uint64_t challenge[3859], solution[3859];
    uint32_t requested[3859], answered[3859], groups[3859], names[3859];
    unsigned char direct[3859], seen[3859] = {0};
    const JVal *runs = jget(ledger, "checker_runs"), *summary = jget(ledger, "six_plus_two");
    const JVal *six = release_array(runs, "reference_pairs");
    const JVal *two = release_array(runs, "dense_groups");
    int64_t total = 0, shared = 0, main_count = 0, extra = 0;
    size_t k, i;
    check(six->len == 6u && two->len == 2u, "comparison groups");
    release_masks(root, 0, challenge, direct, requested, NULL, NULL);
    release_masks(root, 1, solution, direct, answered, groups, names);
    release_shapes(ledger, direct, requested, answered);
    release_target_units(report, requested, answered, groups, names, solution, direct);
    for (k = 0u; k < 8u; ++k) {
        size_t used = 0;
        int64_t a = 0, b = 0;
        unsigned int lane = k < 6u ? (unsigned int)k : 23u + (unsigned int)k;
        uint64_t bit = UINT64_C(1) << lane;
        const JVal *run = k < 6u ? six->items[k] : two->items[k - 6u];
        const JVal *picked = jget(run, "selected_comparator_positions");
        const JVal *positions = release_array(run, "justified_indices");
        if (k < 6u) {
            const JVal *exits = jget(run, "exit_codes");
            check(release_count(run, "rank") == (int64_t)k + 1 &&
                  has_exact_keys(exits, keys, 4u), "individual check");
            for (i = 0u; i < 4u; ++i) {
                check(release_count(exits, keys[i]) == 0, "individual check exit");
            }
        } else {
            check(release_count(run, "lane") == (int64_t)lane &&
                  release_count(jget(run, "comparison"), "exit_code") == 0 &&
                  release_count(jget(run, "standalone"), "exit_code") == 0, "group check exit");
        }
        for (i = 1u; i <= 3858u; ++i) {
            if (solution[i] & bit) ++b;
            if (!(challenge[i] & bit)) continue;
            ++a;
            if (!direct[i]) continue;
            check(used < positions->len && positions->items[used]->type == J_INT &&
                  positions->items[used]->ival == (int64_t)i, "justification index");
            ++used;
            if (k < 6u) { ++total; seen[i] |= 1u; }
            else seen[i] |= 2u;
        }
        check(used == positions->len && (int64_t)used == release_count(run, "justified") &&
              a == release_count(picked, "challenge") && b == release_count(picked, "solution"),
              "selected positions");
    }
    for (i = 1u; i <= 3858u; ++i) {
        if (seen[i] & 1u) ++main_count;
        if (seen[i] == 3u) ++shared;
        if (seen[i] == 2u) ++extra;
    }
    check(total == release_count(summary, "direct_names_among_six_with_multiplicity") &&
          main_count == release_count(summary, "direct_names_among_six") &&
          shared + extra == release_count(summary, "direct_names_in_two_groups") &&
          shared == release_count(summary, "shared_names") && extra == release_count(summary, "additional_names") &&
          main_count + extra == release_count(summary, "unique_direct_names") &&
          release_count(summary, "reference_checks_passed") == 24 &&
          release_count(summary, "additional_checks_passed") == 4, "distinct obligations");
}


/* The two readers describe the same inputs with different field names. */
static void release_same_hash(const JVal *a, const char *x, const JVal *b, const char *y) {
    const char *s = jreq_str(a, x, x);
    check(is_hex64(s) && !strcmp(s, jreq_str(b, y, y)), x);
}

/* Each side counts data rows. Only the original suffix lacks its own
   format header. Separate the compact imports from newly read records. */
static void release_constructor_rows(const JVal *ledger, const JVal *report) {
    static const char *const fields[] = {
        "str", "num", "param", "succ", "max", "imax",
        "app", "bvar", "const", "forallE", "lam", "letE", "proj", "sort", "nat", "strLit", "mdata",
        "axiom", "def", "thm", "opaque", "quot", "inductive", "data_rows", "exprs", "decls"
    };
    static const char *const sides[] = {"source", "A", "B", "suffix", "import"};
    static const char *const edges[] = {"wire_edges", "implicit", "required_explicit_lane_edges",
                                       "owner_references", "referenced_bindings", "cut_instances"};
    const JVal *inventory = jget(ledger, "constructor_totals"), *rows = jget(inventory, "physical_counts");
    const JVal *measured = jget(inventory, "measured_edges"), *diag = jget(jget(ledger, "diagnosis"), "source");
    const JVal *solution = jget(report, "solution"), *constructors = jget(solution, "constructor_rows");
    const JVal *source = jget(rows, "source"), *imports = jget(rows, "import");
    const JVal *block = jget(jget(ledger, "typed_suffix"), "import_block");
    const JVal *prefix = jget(jget(ledger, "prefix_verdict"), "literal_prefix");
    const JVal *suffix = jget(jget(jget(report, "checks"), "suffix"), "original");
    size_t i, k;
    release_same_hash(inventory, "source_sha256", diag, "source_sha256");
    release_same_hash(inventory, "plan_body_sha256", diag, "plan_body_sha256");
    check(release_count(inventory, "compared_lanes") == 64 &&
          jreq_bool(measured, "closed", "edge closure"), "lane census");
    for (i = 0u; i < sizeof(edges) / sizeof(edges[0]); ++i)
        check(release_count(measured, edges[i]) == release_count(diag, edges[i]), "edge census");
    for (i = 0u; i < sizeof(fields) / sizeof(fields[0]); ++i) {
        const char *key = fields[i];
        int64_t rest = release_count(jget(rows, "suffix"), key);
        check(release_count(jget(rows, "A"), key) + rest == release_count(source, key) &&
              release_count(imports, key) + rest == release_count(jget(rows, "B"), key),
              "constructor partition");
        if (i >= 6u && i < 17u && strcmp(key, "nat") && strcmp(key, "strLit"))
            check(release_count(constructors, key) == release_count(source, key), "constructor census");
    }
    check(release_count(source, "nat") + release_count(source, "strLit") == release_count(constructors, "lit") &&
          release_count(constructors, "fvar") == 0 && release_count(source, "exprs") == release_count(constructors, "total") &&
          release_count(imports, "axiom") == release_count(block, "stubs") + release_count(block, "axioms") &&
          release_count(imports, "thm") == release_count(block, "theorems"), "constructor categories");
    for (k = 0u; k < sizeof(sides) / sizeof(sides[0]); ++k) {
        const JVal *r = jget(rows, sides[k]);
        const JVal *record = k == 0u ? solution : k == 1u ? prefix : k == 3u ? suffix : block;
        int64_t names = 0, levels = 0, terms = 0, decls = 0;
        for (i = 0u; i < 2u; ++i) names += release_count(r, fields[i]);
        for (; i < 6u; ++i) levels += release_count(r, fields[i]);
        for (; i < 17u; ++i) terms += release_count(r, fields[i]);
        for (; i < 23u; ++i) decls += release_count(r, fields[i]);
        check(terms == release_count(r, "exprs") && decls == release_count(r, "decls") &&
              names + levels + terms + decls == release_count(r, "data_rows"), "constructor subtotals");
        if (k == 2u) continue;  /* B is already determined by import and suffix. */
        check(names == release_count(record, "names") && levels == release_count(record, "levels") &&
              terms == release_count(record, k == 0u ? "expressions" : "exprs") &&
              decls == release_count(record, k == 0u ? "declarations" : "decls") &&
              release_count(r, "data_rows") + (k == 3u ? 0 : 1) == release_count(record, k < 2u ? "lines" : "rows"),
              "constructor source rows");
    }
}

static void release_native_inputs(const JVal *ledger, const JVal *report) {
    const JVal *writers = jget(ledger, "native_inputs"), *streams = jget(writers, "streams");
    const JVal *entry = jget(writers, "entry_to_B"), *graphs = jget(entry, "graphs");
    const JVal *schedule = jget(entry, "schedule"), *comparisons = release_array(schedule, "comparisons");
    const JVal *source = jget(report, "solution"), *checks = jget(report, "checks");
    const JVal *projection = jget(jget(checks, "suffix"), "typed_projection");
    const JVal *block = jget(jget(ledger, "typed_suffix"), "import_block");
    const JVal *rows = jget(jget(ledger, "constructor_totals"), "physical_counts");
    const JVal *segments = release_array(entry, "source_segments");
    const JVal *audit = jget(jget(report, "challenge"), "audit");
    const JVal *roles = jget(jget(ledger, "challenge_interfaces"), "role_check");
    const JVal *queries = jget(jget(ledger, "typed_questions"), "queries");
    int64_t units = release_count(writers, "producer_units"), core = release_count(writers, "shared_source_declarations");
    int64_t modules = 0, groups = core, lines = 0, bytes = 0;
    size_t i;
    release_equal(writers, "shared", "Core");
    release_same_hash(writers, "source_sha256", source, "sha256");
    for (i = 0u; i < 2u; ++i) {
        const char *side = i ? "B" : "A";
        const JVal *part = jget(streams, side), *input = jget(part, "input");
        const JVal *run = i ? projection : jget(checks, "literal_prefix");
        const JVal *graph = jget(graphs, i ? "dense-graph" : "graph");
        const JVal *q = jget(queries, i ? "Targets" : "Directs");
        int64_t count = release_count(jget(roles, i ? "requested" : "direct"), "count");
        release_same_hash(input, "sha256", run, i ? "sha256" : "source_sha256");
        release_equal(part, "last_module", i ? "Sol059" : "Sol029");
        modules += release_count(part, "modules");
        groups += release_count(part, "local_declarations");
        check(release_count(input, "bytes") == release_count(run, "bytes") &&
              release_count(input, "lines") == release_count(jget(rows, side), "data_rows") + 1 &&
              release_count(input, "bytes") == release_count(part, "shared_bytes") + release_count(part, "local_bytes") &&
              release_count(part, "shared_entries") == (i ? release_count(block, "decls") : core) &&
              release_count(part, "modules") == (i ? 30 : 29) &&
              release_count(part, "shared_entries") + release_count(part, "local_declarations") ==
              release_count(jget(rows, side), "decls"), "writer partition");
        check(release_count(graph, "modules") == units + 2 && release_count(graph, "edges") == units + 2 &&
              jreq_bool(graph, "acyclic", "graph status") && release_count(graph, "exit_code") == 0, "input graph");
        release_same_hash(q, "source_sha256", audit, "source_sha256");
        check(count == (i ? 3858 : 516) && release_count(q, "decls") == count && release_count(q, "axioms") == count &&
              release_count(q, "omitted_all") == count && release_count(q, "omitted_peers") == 0 &&
              release_count(q, "unresolved") == 0 && 1 + release_count(q, "names") + release_count(q, "levels") +
              release_count(q, "exprs") + count == release_count(q, "lines"), "typed questions");
    }
    check(modules == units && groups == release_count(source, "declarations") &&
          release_count(writers, "producer_count_with_core") == units + 1 &&
          release_count(schedule, "producers") == units + 1, "writer census");
    check(comparisons->len == 1u && comparisons->items[0]->type == J_ARR && comparisons->items[0]->len == 2u &&
          comparisons->items[0]->items[0]->type == J_STR && comparisons->items[0]->items[1]->type == J_STR &&
          !strcmp(comparisons->items[0]->items[0]->sval, "Surface") &&
          !strcmp(comparisons->items[0]->items[1]->sval, "Sol059"), "scheduled comparison");
    check(segments->len == 3u && release_count(entry, "Sol030_source_declarations") == 40151, "first suffix unit");
    for (i = 0u; i < segments->len; ++i) {
        const JVal *chunk = segments->items[i];
        check(release_count(chunk, "first_byte") == bytes + 1 && release_count(chunk, "first_line") == lines + 1 &&
              release_count(chunk, "end_line") > lines && release_count(chunk, "end_byte") > bytes,
              "native segment interval");
        lines = release_count(chunk, "end_line");
        bytes = release_count(chunk, "end_byte");
        if (i == 1u) {
            release_same_hash(chunk, "prefix_sha256", block, "sha256");
            check(lines == release_count(block, "rows") && bytes == release_count(jget(streams, "B"), "shared_bytes"),
                  "native import extent");
        }
    }
    check(lines == release_count(block, "rows") + 30000000 && bytes < release_count(projection, "bytes"),
          "first segment extent");
}


static void release_prefix_result(const JVal *ledger, const JVal *report) {
    const JVal *solution = jget(report, "solution");
    const JVal *outcome = jget(ledger, "prefix_verdict"), *transport = jget(outcome, "checked_transport");
    const JVal *prefix = jget(outcome, "literal_prefix"), *kernel = jget(outcome, "checker");
    const JVal *checks = jget(report, "checks"), *run = jget(checks, "literal_prefix");
    const JVal *rest = jget(jget(checks, "suffix"), "original");
    const char *before[] = {"lines", "decls", "names", "levels", "exprs", "bytes"};
    const char *after[] = {"rows", "decls", "names", "levels", "exprs", "original_bytes"};
    const char *whole[] = {"lines", "declarations", "names", "levels", "expressions", "bytes"};
    int64_t bytes = release_count(prefix, "bytes");
    size_t i;
    release_equal(checks, "original_pair_run", "no acceptance asserted");
    check(!jreq_bool(checks, "whole_export_accepted", "whole export status"), "unsplit comparison");
    release_same_hash(run, "source_sha256", prefix, "sha256");
    release_same_hash(run, "kernel_sha256", kernel, "kernel_sha256");
    release_same_hash(run, "stdout_sha256", outcome, "stdout_sha256");
    release_same_hash(run, "stderr_sha256", outcome, "stderr_sha256");
    check(jreq_bool(run, "verified_mode", "prefix mode") && jreq_bool(kernel, "verified_mode", "checker mode") &&
          release_count(run, "exit_code") == 0 && release_count(kernel, "exit_code") == 0 &&
          release_count(run, "jobs") == release_count(kernel, "jobs") && release_count(run, "jobs") > 0 &&
          release_count(run, "peak_rss_kib") == release_count(kernel, "peak_rss_kib") &&
          release_count(run, "lines") == release_count(prefix, "lines") &&
          release_count(run, "declarations") == release_count(prefix, "decls") &&
          release_count(run, "bytes") == bytes && bytes > 0, "literal prefix check");
    check(jreq_bool(transport, "complete", "stream completion") &&
          release_count(transport, "bytes") == bytes && release_count(transport, "expected") == bytes &&
          release_count(transport, "errors") == 0 && release_count(transport, "status") == 0, "prefix transport");
    for (i = 0u; i < 6u; ++i) {
        check(release_count(prefix, before[i]) + release_count(rest, after[i]) ==
              release_count(solution, whole[i]), "literal partition");
    }
}

static void release_boundary(const JVal *ledger, const JVal *report) {
    const JVal *original = jget(report, "solution"), *s = jget(ledger, "typed_suffix");
    const JVal *wire = jget(s, "ledger"), *linked = jget(s, "separate_emission_and_link");
    const JVal *block = jget(s, "import_block"), *imports = jget(s, "theorem_imports");
    const JVal *comparison = jget(s, "comparison");
    const JVal *suffix = jget(jget(report, "checks"), "suffix"), *rest = jget(suffix, "original");
    const JVal *proj = jget(suffix, "typed_projection"), *pins = release_array(proj, "independent_ledgers");
    const JVal *a = jget(proj, "parameters"), *b = jget(imports, "level_parameter_counts");
    const char *inputs[] = {"rows", "decls", "names", "levels", "exprs"};
    const char *outputs[] = {"lines", "decls", "names", "levels", "exprs"};
    int64_t stubs = release_count(wire, "stubs"), n = 0;
    size_t i;
    release_same_hash(wire, "source_sha256", original, "sha256");
    release_same_hash(wire, "sha256", comparison, "sha256");
    release_same_hash(wire, "sha256", linked, "sha256");
    release_same_hash(wire, "sha256", proj, "sha256");
    release_equal(comparison, "comparison", "bytewise");
    check(release_count(jget(s, "c99"), "exit") == 0 && release_count(jget(s, "rust"), "exit") == 0 &&
          jreq_bool(comparison, "identical", "projection equality") && jreq_bool(linked, "match", "emission") &&
          release_count(comparison, "lines") == release_count(wire, "lines") &&
          release_count(comparison, "bytes") == release_count(wire, "bytes") &&
          release_count(proj, "bytes") == release_count(wire, "bytes"), "typed projection");
    check(release_count(wire, "source_lines") == release_count(original, "lines") &&
          release_count(s, "source_bytes") == release_count(original, "bytes") &&
          release_count(wire, "cut") == release_count(jget(jget(report, "checks"), "literal_prefix"), "lines") &&
          release_count(rest, "dense_bytes") + release_count(rest, "bytes_saved_in_suffix_by_decimal_renumbering") ==
              release_count(rest, "original_bytes") &&
          release_count(rest, "dense_bytes") + release_count(block, "bytes") == release_count(wire, "bytes"),
          "projection lengths");
    for (i = 0u; i < 5u; ++i) {
        check(release_count(block, inputs[i]) + release_count(rest, inputs[i]) ==
              release_count(wire, outputs[i]), "projection counts");
    }
    check(stubs == release_count(linked, "linked") && stubs == release_count(block, "stubs") &&
          release_count(linked, "retained") + stubs == release_count(wire, "decls") &&
          release_count(wire, "edges") + release_count(wire, "implicit") == release_count(linked, "checked_edges"),
          "projection link");
    check(stubs > 0 && stubs == release_count(proj, "stubs") && stubs == release_count(imports, "signatures") &&
          stubs == release_count(proj, "name_ids") && stubs == release_count(imports, "distinct_source_names") &&
          release_count(proj, "type_ids") == release_count(imports, "distinct_source_type_ids") &&
          release_count(proj, "targeted") == release_count(imports, "requested") &&
          release_count(proj, "direct") == release_count(imports, "requested_with_direct_holes_on_challenge") &&
          release_count(proj, "direct") <= release_count(proj, "targeted") &&
          release_count(proj, "targeted") <= stubs, "typed imports");
    check(pins->len == 2u && release_count(imports, "matched_record_sets") == 2 &&
          pins->items[0]->type == J_STR && pins->items[1]->type == J_STR &&
          is_hex64(pins->items[0]->sval) && is_hex64(pins->items[1]->sval) &&
          strcmp(pins->items[0]->sval, pins->items[1]->sval) &&
          is_hex64(jreq_str(proj, "sha256_normalized", "normalized digest")), "boundary records");
    check(a && a->type == J_OBJ && b && b->type == J_OBJ && a->len == b->len && a->len <= 64u,
          "parameter groups");
    for (i = 0u; i < a->len; ++i) {
        const char *field = a->members[i].key;
        int64_t value = release_count(a, field);
        check(value == release_count(b, field), "parameter groups");
        n += value;
    }
    check(n == stubs, "parameter totals");
}

static void release_check_logs(const JVal *ledger, const JVal *report) {
    const char *names[] = {"valid", "nonprop", "badproof", "extra", "linked", "wrong", "invalid_provider"};
    const int exits[] = {0, 1, 1, 2, 0, 1, 1};
    const char *counts[] = {"direct_names_among_six_with_multiplicity", "direct_names_among_six",
                            "direct_names_in_two_groups", "shared_names", "additional_names",
                            "unique_direct_names", "reference_checks_passed", "additional_checks_passed"};
    const char *tests[] = {"con_ron", "con_ron_compare", "con_leche", "con_leche_compare"};
    const JVal *logs = jget(ledger, "checker_runs"), *checks = jget(report, "checks");
    const JVal *selections = jget(checks, "selected_runs");
    const JVal *six = release_array(selections, "reference_pairs");
    const JVal *two = release_array(selections, "comparison_groups");
    const JVal *controls = release_array(selections, "boundary_controls");
    const JVal *a = jget(ledger, "six_plus_two"), *b = jget(selections, "counts");
    const JVal *individual = release_array(logs, "reference_pairs"), *groups = release_array(logs, "dense_groups");
    size_t i, k;
    check(six->len == 6u && two->len == 2u && controls->len == 7u &&
          six->len == individual->len && two->len == groups->len, "run log sizes");
    for (i = 0u; i < 8u; ++i) {
        const JVal *r = i < 6u ? six->items[i] : two->items[i - 6u];
        const JVal *p = i < 6u ? individual->items[i] : groups->items[i - 6u];
        check(release_count(r, "justified") == release_count(p, "justified"), "run log coverage");
        release_same_hash(r, "justified_names_sha256", p, "justified_names_sha256");
        if (i < 6u) {
            const JVal *outcomes = jget(r, "exit_codes");
            release_same_hash(r, "receipt_sha256", p, "reference_receipt_sha256");
            release_same_hash(r, "challenge_slice_sha256", p, "challenge_ndjson_sha256");
            release_same_hash(r, "solution_slice_sha256", p, "solution_ndjson_sha256");
            check(release_count(r, "rank") == release_count(p, "rank") &&
                  release_count(r, "full_stdout_checked") == 4 && has_exact_keys(outcomes, tests, 4u),
                  "individual run record");
            for (k = 0u; k < 4u; ++k) {
                check(release_count(outcomes, tests[k]) == 0, "individual log exit");
            }
        } else {
            const JVal *indexes = release_array(r, "justified_indices"), *rows = release_array(p, "justified_indices");
            const JVal *solution = jget(p, "solution"), *challenge = jget(p, "challenge");
            release_same_hash(r, "solution_sha256", solution, "sha256");
            release_same_hash(r, "challenge_sha256", challenge, "sha256");
            release_same_hash(p, "checker_binary_sha256", jget(checks, "literal_prefix"), "kernel_sha256");
            check(release_count(r, "lane") == release_count(p, "lane") &&
                  release_count(r, "challenge_declarations") == release_count(challenge, "decls") &&
                  release_count(r, "solution_declarations") == release_count(solution, "decls") &&
                  release_count(r, "solution_exit") == 0 && release_count(r, "comparison_exit") == 0 &&
                  jreq_bool(jget(p, "standalone"), "verified_mode", "solution mode") &&
                  jreq_bool(jget(p, "comparison"), "verified_mode", "comparison mode") &&
                  indexes->len == rows->len, "group run record");
            for (k = 0u; k < indexes->len; ++k) {
                check(indexes->items[k]->type == J_INT && rows->items[k]->type == J_INT &&
                      indexes->items[k]->ival == rows->items[k]->ival, "group log positions");
            }
        }
    }
    for (i = 0u; i < sizeof(counts)/sizeof(counts[0]); ++i) {
        check(release_count(a, counts[i]) == release_count(b, counts[i]), "comparison log totals");
    }
    release_same_hash(a, "unique_direct_names_sha256", b, "unique_direct_names_sha256");
    for (i = 0u; i < 7u; ++i) {
        const JVal *r = controls->items[i];
        release_equal(r, "case", names[i]);
        check(release_count(r, "exit") == exits[i] && is_hex64(jreq_str(r, "stdout_sha256", "control output")) &&
              is_hex64(jreq_str(r, "stderr_after_timing_removed_sha256", "control diagnostic")), "boundary controls");
    }
}

/* The guide includes an independently assembled snapshot. Match its input
   and conclusions against the coverage, census and stream records. */
/* Fold the digests of inputs and checker output in execution-role order.
   A transcript digest identifies its bytes. It does not check a proof. */
static void release_fold_hash(Sha256Ctx *ctx, const JVal *row, const char *key) {
    const char *s = jreq_str(row, key, key);
    check(is_hex64(s) && strspn(s, "0123456789abcdef") == 64u, key);
    sha256_update(ctx, (const uint8_t *)s, 64u);
    sha256_update(ctx, (const uint8_t *)"\n", 1u);
}

static void release_unit_hashes(Sha256Ctx *ctx, const JVal *row, int shared) {
    release_fold_hash(ctx, row, "public_sha256");
    release_fold_hash(ctx, row, "server_sha256");
    release_fold_hash(ctx, row, "producer_private_sha256");
    if (!shared) {
        release_fold_hash(ctx, row, "statement_private_sha256");
        release_fold_hash(ctx, row, "statement_inputs_sha256");
        check(strcmp(jreq_str(row, "producer_private_sha256", "producer digest"),
                     jreq_str(row, "statement_private_sha256", "statement digest")), "two private regions");
    }
    release_fold_hash(ctx, row, "producer_stdout_sha256");
    if (!shared) release_fold_hash(ctx, row, "comparison_stdout_sha256");
}

/* Numbering in the second stream includes the imports. Count only the
   local groups there. A mutual inductive group may introduce two types. */
static void release_body_ledger(const JVal *ledger, const JVal *record, Sha256Ctx *ctx) {
    const JVal *core = jget(record, "shared"), *units = release_array(record, "units");
    const JVal *input = jget(ledger, "native_inputs"), *streams = jget(input, "streams");
    const JVal *entry = jget(input, "entry_to_B"), *compact = jget(entry, "compact_sha256");
    const JVal *segments = release_array(entry, "source_segments");
    const JVal *pivot = jget(jget(ledger, "typed_suffix"), "import_block");
    const JVal *source = jget(jget(jget(ledger, "constructor_totals"), "physical_counts"), "source");
    int64_t end = release_count(core, "lines"), groups = 0, constants = 0, types = 0, blocks = 0;
    int64_t theorems = 0, definitions = 0, opaques = 0, constructors = 0, recursors = 0;
    size_t i;
    char previous[16] = "Core";
    release_equal(core, "name", previous);
    check(units->len == 59u && end == 1000000 && release_count(core, "declaration_groups") == 11357 &&
          release_count(core, "axioms") == release_count(source, "axiom") &&
          release_count(core, "quotients") == release_count(source, "quot"), "shared module");
    for (i = 0; i <= units->len; ++i) {
        const JVal *u = i ? units->items[i - 1u] : core;
        const JVal *roles = i ? jget(u, "roles") : core;
        int64_t n = release_count(u, "declaration_groups"), singles = release_count(u, "singles");
        int64_t thm = release_count(roles, "theorems"), def = release_count(roles, "definitions");
        int64_t opaque = release_count(roles, "opaque"), ind = release_count(u, "inductive_groups");
        int64_t t = release_count(u, "types"), nc = release_count(u, "constructors");
        int64_t nr = release_count(u, "recursors"), count = release_count(u, "constants");
        int64_t other = i ? 0 : release_count(core, "axioms") + release_count(core, "quotients");
        check(n > 0 && n == ind + singles && n <= 2314919 && count <= 2375809 &&
              t == ind + (i == 43u) && count == singles + t + nc + nr, "native constant count");
        check(thm + def + opaque + other == singles && release_count(u, "producer_exit") == 0,
              "checked declaration groups");
        if (i) {
            char name[16];
            if (i == 30u) {
                end = release_count(pivot, "rows");
                check(segments->len == 3u && n == release_count(entry, "Sol030_source_declarations") &&
                      release_count(u, "last_row") == release_count(segments->items[2], "end_line"),
                      "compact entry");
                release_same_hash(u, "public_sha256", compact, "Sol030.olean");
                release_same_hash(u, "server_sha256", compact, "Sol030.olean.server");
                release_same_hash(u, "producer_private_sha256", compact, "Sol030.olean.private");
                release_same_hash(u, "alternate_input_sha256", segments->items[2], "prefix_sha256");
            }
            snprintf(name, sizeof(name), "Sol%03u", (unsigned)i);
            release_equal(u, "name", name);
            release_equal(u, "predecessor", i == 30u ? "Frontier" : previous);
            snprintf(previous, sizeof(previous), "%s", name);
            check(release_count(u, "producer_dependencies") == (int64_t)(i < 30u ? i : i - 28u) &&
                  release_count(u, "first_row") == end + 1 && release_count(u, "last_row") > end,
                  "ordered producer range");
            end = release_count(u, "last_row");
            check(ind == release_count(roles, "inductives") && thm == release_count(u, "statement_holes") &&
                  release_count(u, "comparison_exit") == 0, "local statement witnesses");
        }
        groups += n;
        if (i == 29u || i == 59u) {
            const JVal *s = jget(streams, i == 29u ? "A" : "B");
            check(end == release_count(jget(s, "input"), "lines") &&
                  groups == release_count(s, "local_declarations") + (i == 29u ? 11357 : 0), "end of stream");
            groups = 0;
        }
        theorems += thm;
        definitions += def;
        opaques += opaque;
        types += t;
        blocks += ind;
        constructors += nc;
        recursors += nr;
        constants += count;
        release_unit_hashes(ctx, u, i == 0u);
    }
    check(theorems == release_count(source, "thm") && definitions == release_count(source, "def") &&
          opaques == release_count(source, "opaque") && blocks == release_count(source, "inductive") &&
          types == 29639 && constructors == 31248 && recursors == 29641 &&
          constants == 2375809 && constants == release_count(record, "native_constants"), "producer census");
}

/* A module can have no entry in any of the six terminal questions.
   The empty rows still participate in the body and statement checks. */
static void release_query_sources(const JVal *record, const JVal *overlap, const JVal *cells) {
    const JVal *units = release_array(record, "units");
    Sha256Ctx ctx;
    int64_t total[64] = {0};
    size_t i, k, used = 0u, entries = 0u;
    char line[64], digest[65];
    check(units->len == 59u, "module rows");
    sha256_init(&ctx);
    for (i = 0; i < units->len; ++i) {
        const JVal *u = units->items[i], *pairs = release_array(u, "selection_counts");
        int64_t previous = 0, selected = 0;
        check(pairs->len <= cells->len, "module selection width");
        if (pairs->len) ++used;
        for (k = 0; k < pairs->len; ++k) {
            const JVal *pair = pairs->items[k];
            int64_t mask, groups;
            int n;
            check(pair->type == J_ARR && pair->len == 2u &&
                  pair->items[0]->type == J_INT && pair->items[1]->type == J_INT, "selection pair");
            mask = pair->items[0]->ival;
            groups = pair->items[1]->ival;
            check(previous < mask && mask <= 63 && groups > 0 && groups <= 152302 &&
                  (i < 29u || !(mask & 7)), "module membership");
            previous = mask;
            selected += groups;
            total[mask] += groups;
            ++entries;
            n = snprintf(line, sizeof(line), "Sol%03u\t%u\t%u\n",
                         (unsigned)i + 1u, (unsigned)mask, (unsigned)groups);
            check(n > 0 && (size_t)n < sizeof(line), "selection line");
            sha256_update(&ctx, (const uint8_t *)line, (size_t)n);
        }
        check(selected <= release_count(u, "declaration_groups"), "module group limit");
    }
    for (i = 0; i < cells->len; ++i) {
        const JVal *cell = cells->items[i];
        int64_t mask = release_count(cell, "mask");
        check(mask <= 63 && total[mask] == release_count(cell, "groups"), "membership column");
        total[mask] = 0;
    }
    for (i = 0; i < 64u; ++i) check(!total[i], "unlisted membership");
    check(used == 41u && entries == 159u && release_count(overlap, "units_with_answers") == 41 &&
          release_count(overlap, "nonempty_cells") == 159, "answer sources");
    sha256_final_hex(&ctx, digest);
    release_equal(overlap, "unit_tsv_sha256", digest);
}


static void release_query_overlap(const JVal *record, const JVal *comparisons, const JVal *checks) {
    const JVal *projection = jget(jget(checks, "suffix"), "typed_projection");
    const JVal *overlap = jget(record, "overlap"), *order = release_array(overlap, "bit_order");
    const JVal *cells = release_array(overlap, "cells");
    int64_t groups = 0, shared = 0, total = 0, previous = 0, lanes[6] = {0};
    int64_t surface = 0, targets = 0, direct = 0;
    size_t i, k;
    check(cells->len == 9u && order->len == 6u &&
          is_hex64(jreq_str(overlap, "source_flags_sha256", "source flags")), "selection columns");
    for (i = 0; i < cells->len; ++i) {
        const JVal *r = cells->items[i];
        int64_t mask = release_count(r, "mask"), n = release_count(r, "groups");
        check(previous < mask && mask <= 63 && n && n <= 152302 &&
              ((mask & 6) == 0 || (mask & 6) == 6) &&
              (!(mask & 1) || (mask & 2)) && (!(mask & 16) || (mask & 8)) &&
              (!(mask & 32) || (mask & 16)), "question membership");
        previous = mask;
        groups += n;
        if ((mask & 10) == 10) shared += n;
        if ((mask & 9) == 9) surface += n;
        if ((mask & 17) == 17) targets += n;
        if ((mask & 33) == 33) direct += n;
        for (k = 0; k < 6u; ++k)
            if (mask & (1 << k)) {
                lanes[k] += n;
                total += n;
            }
    }
    for (k = 0; k < 6u; ++k) {
        const JVal *q = comparisons->items[k + 1u];
        check(order->items[k]->type == J_STR &&
              !strcmp(order->items[k]->sval, jreq_str(q, "question", "question name")) &&
              lanes[k] == release_count(q, "matched_groups"), "question column totals");
    }
    check(surface == 12442 && targets == release_count(projection, "targeted") &&
          direct == release_count(projection, "direct"), "cut intersections");
    release_query_sources(record, overlap, cells);
    check(groups == 152302 && groups == release_count(overlap, "distinct_groups") &&
          total == 438365 && total == release_count(overlap, "occurrences") &&
          shared == 22453 && shared == release_count(overlap, "shared_by_full_interfaces"),
          "distinct selected groups");
}

static void release_native_log(const JVal *ledger, const JVal *report) {
    static const char *const names[] = {"Challenge","Boundary","Signed","Frontier","Surface","Targets","Directs"};
    static const int64_t matched[] = {27234,111715,147521,147521,27234,3858,516};
    static const int64_t answers[] = {0,111715,111715,111715,14167,3858,516};
    const JVal *checks = jget(report, "checks"), *record = jget(checks, "checks_completed");
    const JVal *queries = release_array(record, "comparisons"), *diags = release_array(record, "diagnostics");
    const JVal *counts = jget(record, "counts");
    Sha256Ctx ctx;
    char digest[65];
    size_t i;
    release_equal(record, "checker", "con-ron 4.37.1");
    release_same_hash(record, "kernel_sha256", jget(checks, "literal_prefix"), "kernel_sha256");
    check(queries->len == 7u && diags->len == 3u && jreq_bool(record, "all_comparisons_accounted_for",
          "completion flag"), "modular comparisons");
    sha256_init(&ctx);
    release_body_ledger(ledger, record, &ctx);
    for (i = 0; i < queries->len; ++i) {
        const JVal *q = queries->items[i];
        release_equal(q, "question", names[i]);
        release_equal(q, "provider", !i ? "Surface" : i < 4u ? "Sol029" : "Sol059");
        check(release_count(q, "matched_groups") == matched[i] &&
              release_count(q, "theorem_answers") == answers[i] &&
              release_count(q, "initial_placeholders") == (i ? 0 : 14167) &&
              release_count(q, "exit_code") == 0, "question witnesses");
        release_fold_hash(&ctx, q, "stdout_sha256");
        release_fold_hash(&ctx, q, "stderr_sha256");
    }
    release_query_overlap(record, queries, checks);
    for (i = 0; i < diags->len; ++i) {
        const JVal *r = diags->items[i], *roots = release_array(r, "names");
        release_equal(r, "mode", i == 2u ? "schedule" : "graph");
        check(roots->len == 2u && roots->items[0]->type == J_STR && roots->items[1]->type == J_STR &&
              !strcmp(roots->items[0]->sval, i == 1u ? "Sol059" : "Surface") &&
              !strcmp(roots->items[1]->sval, i == 1u ? "Sol029" : "Sol059") &&
              release_count(r, "exit_code") == 0, "graph command");
        release_fold_hash(&ctx, r, "stdout_sha256");
    }
    check(release_count(counts, "body") == 60 && release_count(counts, "local_comparisons") == 59 &&
          release_count(counts, "cut_comparisons") == 3 && release_count(counts, "problem_comparisons") == 4 &&
          release_count(counts, "native_adjudications") == 126 && release_count(counts, "native") == 129 &&
          release_count(counts, "graphs") == 2 && release_count(counts, "command_list") == 1, "command census");
    sha256_final_hex(&ctx, digest);
    release_equal(record, "ordered_sha256", digest);
}


/* The two reports use different row coordinates for the second stream.
   Join on declaration group and the original physical interval, checking
   both output digests before counting a producer. */
static void release_original_units(const JVal *replay, const JVal *record, const JVal *outcome) {
    const JVal *parts = release_array(replay, "unit_intervals"), *units = release_array(record, "units");
    const JVal *outputs = jget(replay, "outputs"), *shards = release_array(outcome, "shards");
    const JVal *cut = jget(outcome, "cut");
    int64_t end = 0, last = 0, shift;
    size_t i;
    check(parts->len == 60u && units->len == 59u && shards->len == 2u, "unit records");
    shift = release_count(shards->items[0], "lines") - release_count(cut, "lines");
    check(shift == 850000000 - 33236932, "import offset");
    for (i = 0; i < parts->len; ++i) {
        const JVal *src = parts->items[i], *u = i ? units->items[i - 1u] : jget(record, "shared");
        int64_t n = release_count(u, "declaration_groups"), delta = i >= 30u ? shift : 0;
        char key[24];
        release_equal(src, "name", jreq_str(u, "name", "unit name"));
        check(release_count(src, "first") == last + 1 &&
              release_count(src, "decl_first") == end + 1 &&
              release_count(src, "decl_last") == end + n &&
              release_count(src, "groups") == n && release_count(src, "home") == n &&
              release_count(src, "constants") == release_count(u, "constants") &&
              release_count(src, "families") == release_count(u, "inductive_groups") &&
              release_count(src, "types") == release_count(u, "types") &&
              release_count(src, "constructors") == release_count(u, "constructors") &&
              release_count(src, "recursors") == release_count(u, "recursors"), "original unit coverage");
        if (i) {
            check(last + 1 == delta + release_count(u, "first_row"), "first original row");
            last = delta + release_count(u, "last_row");
            snprintf(key, sizeof(key), "Sol%03u-link", (unsigned)i);
            release_same_hash(u, "comparison_stdout_sha256", jget(outputs, key), "sha256");
            snprintf(key, sizeof(key), "Sol%03u-body", (unsigned)i);
        } else {
            last = release_count(u, "lines");
        }
        check(last == release_count(src, "last"), "last original row");
        release_same_hash(u, "producer_stdout_sha256", jget(outputs, i ? key : "core"), "sha256");
        end += n;
    }
    check(end == release_count(outcome, "verified_declarations") && end == 2314919 && last == 1714615667,
          "source declaration groups");
}

static void release_final_answers(const JVal *replay, const JVal *record, const JVal *outcome) {
    const JVal *overlap = jget(record, "overlap"), *outputs = jget(replay, "outputs");
    const JVal *pred = jget(jget(outcome, "terminal_selection"), "prediction");
    const JVal *finals = release_array(outcome, "terminal_results"), *queries = release_array(record, "comparisons");
    const JVal *missing = jget(outcome, "unresolved");
    size_t i;
    check(finals->len == 6u && queries->len == 7u &&
          release_count(missing, "original_declarations") == 0 &&
          release_count(missing, "cut_theorems") == 0 &&
          release_count(missing, "requested_names") == 0 &&
          release_count(missing, "public_axiom_answers") == 0, "unresolved checks");
    release_same_hash(pred, "source_flags_sha256", overlap, "source_flags_sha256");
    release_same_hash(pred, "table_sha256", overlap, "unit_tsv_sha256");
    release_same_hash(queries->items[0], "stdout_sha256", jget(outputs, "challenge"), "sha256");
    for (i = 0; i < finals->len; ++i) {
        const JVal *a = finals->items[i], *q = queries->items[i + 1u];
        const char *name = jreq_str(q, "question", "terminal question");
        release_equal(a, "query", name);
        release_equal(a, "solution", jreq_str(q, "provider", "terminal provider"));
        release_same_hash(a, "stdout_sha256", q, "stdout_sha256");
        release_same_hash(a, "stdout_sha256", jget(outputs, name), "sha256");
        check(release_count(a, "statements") == release_count(q, "matched_groups") &&
              release_count(a, "requested_theorems") == release_count(q, "theorem_answers") &&
              release_count(a, "statements") == release_count(a, "requested_theorems") +
                release_count(a, "computational_matches") &&
              release_count(a, "axiom_answers") == 0 && release_count(a, "exit_code") == 0,
              "final answers");
    }
}

/* Check the recorded composition on these exports. This verifies consistency
   of evidence. It does not rerun the checker or establish the translation. */
static void release_composition(const JVal *ledger, const JVal *report) {
    const JVal *whole = jget(ledger, "whole_export"), *outcome = jget(whole, "result");
    const JVal *replay = jget(ledger, "native_replay"), *source = jget(outcome, "source");
    const JVal *checks = jget(report, "checks"), *record = jget(checks, "checks_completed");
    const JVal *kernel = jget(outcome, "checker"), *assume = jget(outcome, "assumptions");
    const JVal *cut = jget(outcome, "cut"), *axioms = release_array(assume, "original_solution_axioms");
    const char *names[] = {"propext", "Quot.sound", "Classical.choice"};
    size_t i;
    release_equal(outcome, "schema", "whole-export-con-ron/1");
    release_equal(outcome, "status", "PASS");
    release_same_hash(whole, "evidence_sha256", checks, "source_receipt_sha256");
    release_same_hash(source, "solution_sha256", jget(report, "solution"), "sha256");
    release_same_hash(source, "challenge_sha256", jget(jget(report, "challenge"), "audit"), "source_sha256");
    release_same_hash(source, "comparator_sha256", report, "comparator_sha256");
    release_same_hash(kernel, "sha256", record, "kernel_sha256");
    release_same_hash(kernel, "native_ledger_sha256", replay, "local_call_ledger_sha256");
    release_equal(kernel, "name", "con-ron");
    release_equal(kernel, "version", "4.37.1");
    check(jreq_bool(outcome, "verified", "result") && jreq_bool(kernel, "all_exit_zero", "completion") &&
          jreq_bool(kernel, "verified_mode", "mode") && !jreq_bool(kernel, "binary_modified", "checker") &&
          release_count(kernel, "essential_calls") == 127 && release_count(replay, "count") == 129 &&
          release_count(replay, "adjudications") == 126 && release_count(replay, "diagnostics") == 3 &&
          release_count(replay, "prefix_ndjson_additional") == 1, "composition calls");
    check(release_count(outcome, "verified_theorems") == 3858 && release_count(outcome, "direct_holes") == 516 &&
          release_count(outcome, "source_theorem_declarations") == 1895468 &&
          release_count(cut, "discharged_by_actual_theorems") == 111715 &&
          release_count(cut, "temporary_statements") == 111715, "composition coverage");
    check(jreq_bool(assume, "requires_correct_data_translation", "translation") &&
          !jreq_bool(assume, "single_arena_run", "single arena") &&
          !jreq_bool(assume, "includes_source_language_elaboration", "elaboration") &&
          !jreq_bool(assume, "supersedes_external_verdict", "other verdict") &&
          !jreq_bool(assume, "priority_claim", "priority") && axioms->len == 3u, "composition scope");
    release_equal(assume, "challenge_only_axiom", "sorryAx");
    for (i = 0; i < axioms->len; ++i)
        check(axioms->items[i]->type == J_STR && !strcmp(axioms->items[i]->sval, names[i]), "export assumptions");
    release_original_units(replay, record, outcome);
    release_final_answers(replay, record, outcome);
}


static void release_diagnosis(const char *root, const FileIndex *files, const JVal *item,
                              const JVal *capacity, const JVal *report) {
    const char *path = jreq_str(item, "diagnosis", "guide evidence");
    const char *fields[] = {"bytes", "lines", "names", "levels", "expressions", "declarations",
                            "wire_edges", "required_explicit_lane_edges", "owner_references",
                            "residual_seeds", "cut_instances", "target_names", "target_rows"};
    const char *counts[] = {"rows", "lower_bound", "capacity"};
    const char *groups[] = {"solution", "rank_7"};
    const char *samples[] = {"full", "selected"};
    const JVal *diag, *raw, *source, *proof, *common, *apps, *ref, *base, *lams;
    JVal *ledger, *coverage;
    size_t i;
    release_equal(item, "diagnosis", "docs/OBSERVATIONS.json");
    release_equal(item, "diagnosis_sha256", release_digest(files, path));
    ledger = read_json(root, path);
    release_equal(ledger, "license", "MIT");
    coverage = read_json(root, "certificates/ndjson-slicer/receipts/coverage-checks.json");
    raw = jget(jget(jget(jget(coverage, "closure_check"), "results"), "solution"), "verification");
    diag = jget(ledger, "diagnosis");
    source = jget(diag, "source");
    release_equal(source, "source_sha256", jreq_str(raw, "source_sha256", "coverage input"));
    release_equal(source, "plan_body_sha256", jreq_str(raw, "plan_body_sha256", "coverage plan"));
    for (i = 0u; i < sizeof(fields) / sizeof(fields[0]); ++i) {
        check(release_count(source, fields[i]) == release_count(raw, fields[i]), "diagnostic totals");
    }
    check(jreq_bool(source, "closure", "closure") && jreq_bool(source, "covered", "coverage") &&
          jreq_bool(diag, "no_invalid_or_forward_table_references_detected", "wire order") &&
          release_count(diag, "unresolved_owner_bindings") == 0 &&
          release_count(diag, "extra_challenge_names") == 19 &&
          release_count(diag, "extra_selected_solution_declarations") == 78828 &&
          release_count(diag, "residual_solution_declarations_with_dependencies") == 406 &&
          release_count(diag, "new_solution_declarations_before_closure") == 3, "diagnostic scope");
    proof = jget(diag, "bounds");
    release_equal(proof, "revision", jreq_str(capacity, "checker_commit", "checker revision"));
    common = jget(proof, "intersection_ranks_7_to_29");
    release_equal(common, "census_source_sha256", jreq_str(capacity, "count_source_sha256", "census"));
    apps = jget(common, "application");
    ref = jget(jget(capacity, "common"), "app");
    for (i = 0u; i < 3u; ++i) {
        check(release_count(apps, counts[i]) == release_count(ref, counts[i]), "application census");
    }
    check(release_count(common, "excess") == release_count(capacity, "app_excess_lower_bound") &&
          jreq_bool(apps, "strictly_over", "application bound"), "application excess");
    lams = jget(proof, "lambda");
    base = jget(capacity, "lambdas");
    release_equal(lams, "census_source_sha256", jreq_str(base, "count_source_sha256", "lambda census"));
    release_equal(lams, "result_sha256", jreq_str(base, "result_sha256", "lambda counts"));
    check(release_count(lams, "capacity") == release_count(base, "capacity"), "lambda limit");
    for (i = 0u; i < 2u; ++i) {
        const JVal *g = jget(lams, groups[i]), *s = jget(base, samples[i]);
        check(release_count(g, "rows") == release_count(s, "rows") &&
              release_count(g, "lower_bound") == release_count(s, "lower_bound") &&
              release_count(g, "excess_lower_bound") == release_count(s, "excess_lower_bound"),
              "lambda census");
    }
    release_comparisons(root, ledger, report);
    release_prefix_result(ledger, report);
    release_boundary(ledger, report);
    release_check_logs(ledger, report);
    release_constructor_rows(ledger, report);
    release_native_inputs(ledger, report);
    release_native_log(ledger, report);
    release_composition(ledger, report);
    jfree(coverage);
    jfree(ledger);
}


/* This checks consistency of the packaged record. Replaying a data stream or
   a proof checker also requires the separately identified inputs. */
static void release_observations(const char *root, const FileIndex *files, const JVal *item) {
    const char *path = jreq_str(item, "observations", "slicer observations");
    const char *guide = jreq_str(item, "manual", "slicer guide");
    const JVal *audit, *capacity, *apps, *checks, *sample, *solution;
    int64_t bound, rows, limit;
    JVal *report;
    release_equal(item, "manual_sha256", release_digest(files, guide));
    release_equal(item, "observations_sha256", release_digest(files, path));
    report = read_json(root, path);
    release_equal(report, "schema", "copull-stream-evidence/1");
    sample = jget(report, "challenge");
    solution = jget(report, "solution");
    capacity = jget(report, "persistent_store");
    checks = jget(report, "checks");
    check(sample && solution && capacity && checks, "stream observations");
    check(jreq_bool(sample, "identical_plans", "plan comparison") &&
          jreq_bool(sample, "identical_audits", "audit comparison"), "stream agreement");
    audit = jget(sample, "audit");
    check(audit != NULL, "challenge audit");
    release_equal(audit, "mode", "audit");
    release_equal(audit, "lanes", "000000007fffffff");
    release_equal(audit, "source_sha256", jreq_str(audit, "sha256", "projection digest"));
    check(is_hex64(jreq_str(audit, "sha256", "challenge digest")) &&
          jreq_int(audit, "lines", "projection length") == jreq_int(audit, "source_lines", "source length") &&
          jreq_int(audit, "lines", "projection length") > 0 &&
          jreq_int(audit, "stubs", "cut count") == 0, "challenge projection");
    check(is_hex64(jreq_str(solution, "sha256", "solution digest")) &&
          release_array(solution, "single_root_rows")->len == 29u, "solution census");
    apps = jget(jget(capacity, "common"), "app");
    check(apps != NULL, "shared application counts");
    bound = jreq_int(apps, "lower_bound", "distinct applications");
    rows = jreq_int(apps, "rows", "application rows");
    limit = jreq_int(apps, "capacity", "application capacity");
    check(limit == INT64_C(1073741824) && bound > limit && rows >= bound &&
          bound - limit == jreq_int(capacity, "app_excess_lower_bound", "excess applications"),
          "application lower bound");
    check(is_hex64(jreq_str(checks, "source_receipt_sha256", "run record digest")) &&
          release_array(checks, "claims")->len > 0u, "kernel run summary");
    release_membership(report, audit, solution);
    release_side(root, files, report, audit, 0);
    release_side(root, files, report, solution, 1);
    release_partition(root, solution, jget(jget(report, "membership"), "solution"));
    release_prefix(report);
    release_lambdas(capacity, solution);
    release_diagnosis(root, files, item, capacity, report);
    jfree(report);
}


static void release_slicer(const char *root, const FileIndex *files, const JVal *item) {
    static const char *const names[] = {
        "README.md", "challenge.ids", "expanded.sha256", "extra19.ids",
        "pilot.txt", "sixty_four.ids", "solution.ids"
    };
    static const char *const ledgers[] = {
        "challenge-locator.tsv", "challenge.json", "checker-runs.json", "coverage-checks.json",
        "examples.json", "implementation.json", "module-controls.json", "paired-period.json",
        "physical-partition.json", "solution-locator.tsv", "solution.json", "state-counts.json"
    };
    const JVal *records = release_array(item, "records");
    const JVal *inputs = release_array(item, "requests");
    size_t i;
    check(inputs->len == sizeof(names) / sizeof(*names), "request list");
    for (i = 0u; i < inputs->len; ++i) {
        char rel[RELEASE_PATH];
        const JVal *input;
        release_path(rel, "certificates/ndjson-slicer/requests", names[i]);
        input = release_lookup(inputs, "path", rel);
        release_equal(input, "sha256", release_digest(files, rel));
    }
    check(records->len == sizeof(ledgers) / sizeof(*ledgers), "slicer records");
    for (i = 0u; i < records->len; ++i) {
        char rel[RELEASE_PATH];
        const JVal *entry;
        release_path(rel, "certificates/ndjson-slicer/receipts", ledgers[i]);
        entry = release_lookup(records, "path", rel);
        release_equal(entry, "sha256", release_digest(files, rel));
    }
    release_equal(item, "membership", "certificates/ndjson-slicer/c99/verify_memberships.c");
    release_equal(item, "membership_license", "MIT");
    release_artifact(root, files, item, "membership", "certificates/ndjson-slicer/c99/", ".c");
    release_rust(root, files, item, "certificates/ndjson-slicer/rust/", "MIT", 4u);
    release_equal(item, "host", "certificates/ndjson-slicer/c99/ndjson_cone_slicer.c");
    release_equal(item, "host_license", "MIT");
    release_artifact(root, files, item, "host", "certificates/ndjson-slicer/c99/", ".c");
    release_equal(item, "indexed", "certificates/ndjson-slicer/c99/indexed_cone_slicer.c");
    release_equal(item, "indexed_license", "MIT");
    release_artifact(root, files, item, "indexed", "certificates/ndjson-slicer/c99/", ".c");
    release_equal(item, "replay", "certificates/ndjson-slicer/c99/cone_replay.h");
    release_equal(item, "replay_license", "MIT");
    release_artifact(root, files, item, "replay", "certificates/ndjson-slicer/c99/", ".h");
    release_equal(item, "license", "MIT");
    release_equal(item, "kernel_license", "MIT");
    release_equal(item, "checker_license", "MIT");
    release_equal(item, "tool", "scripts/ndjson_zst_slicer.c");
    release_equal(item, "tool_license", "MIT");
    release_artifact(root, files, item, "tool", "scripts/", ".c");
    release_equal(item, "manual", "docs/SUTHERLAND_CON_RON_VERIFICATION_GUIDE.md");
    release_equal(item, "observations", "certificates/ndjson-slicer/receipts/whole-export.json");
    release_observations(root, files, item);
}

static void release_contribution(const char *root, const FileIndex *files, const JVal *rows,
                                 const JVal *item, const char *id) {
    const char *src = jreq_str(item, "source", "contribution source");
    const char *lic = jreq_str(item, "license", "contribution licence");
    const char *guide = jreq_str(item, "guide", "contribution guide");
    const char *title = jreq_str(item, "title", "contribution title");
    const JVal *row;
    char folder[160], expected[256];
    int n;
    release_equal(item, "author", RELEASE_AUTHOR);
    check(is_nonblank_str(title) && is_nonblank_str(jreq_str(item, "summary", "summary")), "contribution text");
    release_equal(item, "source_sha256", release_digest(files, src));
    release_licensed(files, root, src, lic);
    release_equal(item, "guide_sha256", release_digest(files, guide));
    n = snprintf(folder, sizeof(folder), "certificates/%s/", id);
    check(n > 0 && (size_t)n < sizeof(folder), "contribution directory");
    check(!strncmp(src, folder, (size_t)n), "proof in wrong directory");
    (void)snprintf(expected, sizeof(expected), "%sREADME.md", folder);
    check(!strcmp(expected, guide), "guide in wrong directory");
    row = release_lookup(rows, "lean_path", src);
    release_equal(row, "license", lic);
    release_artifact(root, files, item, "checker", folder, ".c");
    release_artifact(root, files, item, "kernel", folder, ".c");
    release_symbols(root, item);
    if (!strcmp(id, "ndjson-slicer")) release_slicer(root, files, item);
    if (!strcmp(id, "langlands-ramanujan")) {
        release_equal(item, "license", RELEASE_NC);
        release_equal(item, "kernel_license", RELEASE_NC);
        release_equal(item, "checker_license", RELEASE_NC);
        release_rust(root, files, item, "certificates/langlands-ramanujan/rust/", RELEASE_NC, 1u);
    }
}

static int verify_release(const char *root, const char *wanted) {
    static const char *const contributions[] = {
        "spin-exchange", "block-encoding", "lattice-cohomology", "fermion-hopping",
        "quantum-kernels", "reflected-factors", "molecular-block-encoding",
        "heavyweight-quantum", "kagome-nmr", "langlands-ramanujan",
        "gaussian-positivity", "ndjson-slicer",
        "qldpc-bounds", "qldpc-square-cover", "qldpc-bilayer", "qldpc-unrestricted",
        "ftqc-fullstack-system", "heighted-place-marks", "gln-rh-spine",
        "qldpc-tilted-torus", "qldpc-folded-ribbon", "qldpc-bilayer-plates", "qldpc-paired-presentations",
        "gln-ramanujan-selberg-witnesses", "gln-hecke-landau-radical",
        "stabilizer-renyi-rank3-floor", "stabilizer-short-shells",
        "stabilizer-four-lines", "stabilizer-inverse-cost",
        "qldpc-coset-realtime-decoder", "magic-state-stabilizer-rank",
        "qae-chebyshev-fisher-lower-bound",
        "decoder-endpoint-capacity", "qldpc-parity", "qldpc-strip-routes"
    };
    static const char *const first_release[] = {
        "0.34", "0.35", "0.35", "0.35", "0.36", "0.36", "0.37",
        "0.38", "0.38", "0.38", "0.38", "0.38",
        "0.39", "0.39", "0.39", "0.39", "0.39", "0.39", "0.39",
        "0.40", "0.40", "0.40", "0.40",
        "0.41", "0.41", "0.41", "0.41", "0.41", "0.41", "0.41", "0.41",
        "0.42",
        "0.43", "0.43", "0.43"
    };
    FileIndex files;
    const JVal *entries, *rows;
    JVal *cat, *book;
    size_t i;
    memset(&files, 0, sizeof(files));
    release_inventory(&files, root, wanted);
    release_banner(root);
    cat = read_json(root, "CATALOGUE_MANIFEST.json");
    book = read_json(root, "CONTRIBUTIONS.json");
    release_header(cat, "copull-catalogue/3");
    release_header(book, "copull-contributions/1");
    release_equal(cat, "lean", "4.36.0");
    release_equal(cat, "contributions", "CONTRIBUTIONS.json");
    release_modules(&files, root, cat);
    release_references(&files, cat);
    rows = release_array(cat, "certificates");
    entries = release_array(book, "entries");
    check(entries->len == sizeof(contributions)/sizeof(contributions[0]) &&
          entries->len == sizeof(first_release)/sizeof(first_release[0]), "contribution count");
    check(rows->len == 60u, "certificate count");
    for (i = 0; i < entries->len; ++i) {
        const char *id = contributions[i];
        const JVal *item = release_lookup(entries, "id", id);
        release_equal(item, "introduced", first_release[i]);
        release_contribution(root, &files, rows, item, id);
    }
    printf("ok  release 0.43  %zu inventory entries, %zu certificates, %zu contributions\n",
           files.len, rows->len, entries->len);
    jfree(book);
    jfree(cat);
    idx_free(&files);
    return 0;
}

int main(int argc, char **argv) {
    const char *root_arg = ".";
    const char *manifest_wanted = NULL;
    int inventory_only = 0, release = 0;
    char abs_root[PATH_MAX];
    struct stat st;
    EnvelopeResult r1;
    char result_sha[65];
    int i;

    umask(0077);
    for (i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--release")) {
            release = 1;
        } else if (strcmp(argv[i], "--inventory") == 0) {
            inventory_only = 1;
        } else if (strcmp(argv[i], "--manifest") == 0 && i + 1 < argc) {
            manifest_wanted = argv[++i];
        } else if (strcmp(argv[i], "--root") == 0 && i + 1 < argc) {
            root_arg = argv[++i];
        } else {
            fprintf(stderr, "Usage: verify [--root DIR] [--manifest SHA256] [--inventory or --release]\n");
            return 2;
        }
    }

    check(realpath(root_arg, abs_root) != NULL, "package path");
    check(stat(abs_root, &st) == 0 && S_ISDIR(st.st_mode), "package path");

    if (release) {
        check(!inventory_only, "choose --release or --inventory");
        return verify_release(abs_root, manifest_wanted);
    }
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
