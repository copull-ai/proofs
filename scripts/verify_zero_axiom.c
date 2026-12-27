/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Compile standalone Lean 4.36.0 originals, check the axioms of every
 * theorem named in the edition records, and enforce Gate 6 (--elegance):
 *   6a: zero maxHeartbeats / maxRecDepth / synthInstance.maxSize overrides
 *   6b: zero duplicate or mid-file set_option declarations
 *   6c: zero dead user-defined theorems/definitions outside the .olean root cone
 *   6d: zero unused propositional hypotheses (proof-term forallTelescope X-Ray)
 *   6e: zero axioms across ALL module constants (full StatementLedgerStrict)
 *
 * Receipt cross-check: when an image of receipts/originals.json records `sha256`, `bytes`
 * or `lines`, each recorded value must equal the value recomputed here. Every source is
 * compiled with `lean -j1 -D Elab.async=false` (synchronous elaboration). When the receipt
 * declares "constants_elaboration": "lean -j1 -D Elab.async=false", the recorded `constants`
 * of every image must also equal the number of declarations that the compiled module adds
 * to the environment. Receipts without that declaration (the sealed editions, whose counts
 * were taken with Lean's default asynchronous elaboration, which generates a different
 * number of auxiliary declarations) are not compared on `constants`.
 *
 * Language level: ISO C99 + POSIX.1-2008 (fork/exec, poll, mkdtemp, realpath).
 * Temporary directories are created under $TMPDIR (default /tmp).
 *
 *   cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror \
 *      scripts/verify_zero_axiom.c -o verify_zero_axiom
 *   ./verify_zero_axiom --leanchecker --strict-lexical --elegance pure-math
 *   ./verify_zero_axiom --leanchecker --all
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

#define LEAN_VERSION "4.36.0"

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

/* ==================== Utilities ==================== */

static void stop_msg(const char *what) {
    fprintf(stderr, "STOP %s\n", what);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    if (!p) stop_msg("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    if (!q) stop_msg("out of memory");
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
            if (ferror(fp)) {
                fclose(fp);
                free(buf);
                return NULL;
            }
            break;
        }
    }
    fclose(fp);
    buf[len] = '\0';
    if (out_len) *out_len = len;
    return buf;
}

static int file_exists(const char *path) {
    struct stat st;
    return stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

static int dir_exists(const char *path) {
    struct stat st;
    return stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

/* Build a mkdtemp() template `<dir>/<leaf>` with <dir> = $TMPDIR when it is an absolute path,
 * else /tmp. */
static void make_tmp_template(char *out, size_t cap, const char *leaf) {
    const char *base = getenv("TMPDIR");
    size_t bl;
    int n;
    if (base == NULL || base[0] != '/') base = "/tmp";
    bl = strlen(base);
    while (bl > 1u && base[bl - 1u] == '/') bl--;
    n = snprintf(out, cap, "%.*s/%s", (int)bl, base, leaf);
    if (n < 0 || (size_t)n >= cap) stop_msg("temporary directory path too long");
}

/* ==================== Strict JSON Parser ==================== */

typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } JType;

typedef struct JVal JVal;
typedef struct {
    char *key;
    JVal *val;
} JMember;

struct JVal {
    JType type;
    int bval;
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
    if (v->type == J_STR || v->type == J_NUM) {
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
        if (c == '"') {
            out[len] = '\0';
            return out;
        }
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
            } else {
                free(out);
                return NULL;
            }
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
    p->pos++; /* '[' */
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
    p->pos++; /* '{' */
    jskip(p);
    if (p->pos < p->len && p->s[p->pos] == '}') { p->pos++; return v; }
    for (;;) {
        char *key;
        JVal *val;
        jskip(p);
        key = jparse_string_raw(p);
        if (!key) { jfree(v); return NULL; }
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
        if (p->s[p->pos] == '-') p->pos++;
        if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
        if (p->s[p->pos] == '0') p->pos++;
        else while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        if (p->pos < p->len && p->s[p->pos] == '.') {
            p->pos++;
            if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
            while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        }
        if (p->pos < p->len && (p->s[p->pos] == 'e' || p->s[p->pos] == 'E')) {
            p->pos++;
            if (p->pos < p->len && (p->s[p->pos] == '+' || p->s[p->pos] == '-')) p->pos++;
            if (p->pos >= p->len || !isdigit((unsigned char)p->s[p->pos])) return NULL;
            while (p->pos < p->len && isdigit((unsigned char)p->s[p->pos])) p->pos++;
        }
        v = (JVal *)xmalloc(sizeof(JVal));
        memset(v, 0, sizeof(*v));
        v->type = J_NUM;
        v->sval = (char *)xmalloc(p->pos - start + 1u);
        memcpy(v->sval, p->s + start, p->pos - start);
        v->sval[p->pos - start] = '\0';
        return v;
    }
    return NULL;
}

static JVal *json_parse_file(const char *path) {
    size_t len = 0u;
    uint8_t *raw = read_file_all(path, &len);
    JParser p;
    JVal *v;
    if (!raw) return NULL;
    p.s = (const char *)raw;
    p.pos = 0u;
    p.len = len;
    v = jparse_value(&p, 0);
    if (v) {
        jskip(&p);
        if (p.pos != p.len) { jfree(v); v = NULL; }
    }
    free(raw);
    return v;
}

static const JVal *jobj_get(const JVal *obj, const char *key) {
    size_t i;
    if (!obj || obj->type != J_OBJ) return NULL;
    for (i = 0u; i < obj->len; ++i) {
        if (strcmp(obj->members[i].key, key) == 0) return obj->members[i].val;
    }
    return NULL;
}

/* ==================== String List ==================== */

typedef struct {
    char **items;
    size_t len;
    size_t cap;
} StrList;

static void sl_push(StrList *l, const char *s) {
    if (l->len == l->cap) {
        l->cap = l->cap ? l->cap * 2u : 16u;
        l->items = (char **)xrealloc(l->items, l->cap * sizeof(char *));
    }
    l->items[l->len++] = xstrdup(s);
}

static void sl_push_unique(StrList *l, const char *s) {
    size_t i;
    for (i = 0u; i < l->len; ++i) {
        if (strcmp(l->items[i], s) == 0) return;
    }
    sl_push(l, s);
}

static void sl_free(StrList *l) {
    size_t i;
    for (i = 0u; i < l->len; ++i) free(l->items[i]);
    free(l->items);
    l->items = NULL;
    l->len = l->cap = 0u;
}

static int cmp_strptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

/* ==================== Lean Lexer Hygiene & Gate 6 Elegance Checks ==================== */

static int is_ident_char(unsigned char c) {
    return isalnum(c) || c == '_' || c == '\'';
}

static int is_forbidden_lean_tok(const char *tok, int allow_archival_impl_by) {
    static const char *const ALWAYS_BAD[] = {
        "import", "module", "prelude", "axiom", "sorry", "sorryAx",
        "admit", "unsafe", "partial", "native_decide", "extern",
        "opaque", "run_meta", "elab", "elab_rules", "macro_rules",
        "syntax", "initialize", "builtin_initialize", "local_attribute",
        NULL
    };
    size_t i;
    for (i = 0u; ALWAYS_BAD[i] != NULL; ++i) {
        if (strcmp(tok, ALWAYS_BAD[i]) == 0) return 1;
    }
    if (!allow_archival_impl_by &&
        (strcmp(tok, "implemented_by") == 0 || strcmp(tok, "macro") == 0)) {
        return 1;
    }
    return 0;
}

/*
 * Strip Lean line comments (-- ...), nested block comments (/- ... -/),
 * raw string literals (r#"..."#), string literals ("..."), standalone char
 * literals ('...'), and guillemets (U+00AB / U+00BB) so escaped names cannot
 * evade lexical checks, then verify zero forbidden tokens remain.
 */
static int check_lean_lexical_hygiene(const uint8_t *src, size_t len, int allow_archival_impl_by, char bad_tok[64]) {
    size_t i = 0u;
    int block_depth = 0;
    char tok[64];
    size_t tlen = 0u;
    int prev_ident = 0;

    while (i < len) {
        unsigned char c = src[i];
        unsigned char next = (i + 1u < len) ? src[i + 1u] : 0u;

        if (block_depth > 0) {
            if (c == '/' && next == '-') {
                block_depth++;
                i += 2u;
            } else if (c == '-' && next == '/') {
                block_depth--;
                i += 2u;
            } else {
                i++;
            }
            prev_ident = 0;
            continue;
        }

        if (c == '/' && next == '-') {
            if (tlen > 0u) {
                tok[tlen] = '\0';
                if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
                tlen = 0u;
            }
            block_depth = 1;
            i += 2u;
            prev_ident = 0;
            continue;
        }

        if (c == '-' && next == '-') {
            if (tlen > 0u) {
                tok[tlen] = '\0';
                if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
                tlen = 0u;
            }
            i += 2u;
            while (i < len && src[i] != '\n') i++;
            prev_ident = 0;
            continue;
        }

        /* Lean 4 raw string literal: r"...", r#"..."#, r##"..."##, etc.
         * Must be parsed BEFORE standard `"` strings so `r#"\"#` cannot
         * desynchronize quote tracking and hide subsequent `axiom` tokens. */
        if (c == 'r' && !prev_ident && (next == '#' || next == '"')) {
            size_t hashes = 0u;
            size_t j = i + 1u;
            while (j < len && src[j] == '#') {
                hashes++;
                j++;
            }
            if (j < len && src[j] == '"') {
                int closed = 0;
                if (tlen > 0u) {
                    tok[tlen] = '\0';
                    if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
                    tlen = 0u;
                }
                j++;
                while (j < len) {
                    if (src[j] == '"') {
                        size_t k = 0u;
                        while (k < hashes && j + 1u + k < len && src[j + 1u + k] == '#') {
                            k++;
                        }
                        if (k == hashes) {
                            j += 1u + hashes;
                            closed = 1;
                            break;
                        }
                    }
                    j++;
                }
                if (!closed) {
                    strcpy(bad_tok, "unclosed_raw_string");
                    return 0;
                }
                i = j;
                prev_ident = 0;
                continue;
            }
        }

        if (c == '"') {
            if (tlen > 0u) {
                tok[tlen] = '\0';
                if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
                tlen = 0u;
            }
            i++;
            while (i < len) {
                if (src[i] == '\\' && i + 1u < len) { i += 2u; continue; }
                if (src[i] == '"') { i++; break; }
                i++;
            }
            prev_ident = 0;
            continue;
        }

        if (c == '\'' && !prev_ident) {
            size_t j = i + 1u;
            if (j < len && src[j] == '\\') {
                j += 2u;
                while (j < len && src[j] != '\'' && src[j] != '\n' && j - i <= 8u) j++;
                if (j < len && src[j] == '\'') {
                    i = j + 1u;
                    prev_ident = 0;
                    continue;
                }
            } else if (j < len && src[j] != '\'' && src[j] != '\n') {
                size_t clen = 1u;
                unsigned char lead = src[j];
                if ((lead & 0xe0u) == 0xc0u) clen = 2u;
                else if ((lead & 0xf0u) == 0xe0u) clen = 3u;
                else if ((lead & 0xf8u) == 0xf0u) clen = 4u;
                if (j + clen < len && src[j + clen] == '\'') {
                    i = j + clen + 1u;
                    prev_ident = 0;
                    continue;
                }
            }
        }

        /* Strip UTF-8 guillemets U+00AB (0xC2 0xAB) and U+00BB (0xC2 0xBB) */
        if (c == 0xc2u && (next == 0xabu || next == 0xbbu)) {
            if (tlen > 0u) {
                tok[tlen] = '\0';
                if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
                tlen = 0u;
            }
            prev_ident = 0;
            i += 2u;
            continue;
        }

        if (is_ident_char(c)) {
            if (tlen + 1u < sizeof(tok)) {
                tok[tlen++] = (char)c;
            } else {
                tlen = sizeof(tok) - 1u;
            }
            prev_ident = 1;
            i++;
        } else {
            if (tlen > 0u) {
                tok[tlen] = '\0';
                if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
                tlen = 0u;
            }
            prev_ident = 0;
            i++;
        }
    }
    if (tlen > 0u) {
        tok[tlen] = '\0';
        if (is_forbidden_lean_tok(tok, allow_archival_impl_by)) { strcpy(bad_tok, tok); return 0; }
    }
    return 1;
}

static int is_decl_starter_tok(const char *tok) {
    static const char *const STARTERS[] = {
        "namespace", "section", "def", "abbrev", "theorem", "lemma",
        "example", "structure", "inductive", "class", "instance",
        "mutual", "private", "protected", "noncomputable",
        "open", "export", "universe", "variable", "end",
        NULL
    };
    size_t i;
    for (i = 0u; STARTERS[i] != NULL; ++i) {
        if (strcmp(tok, STARTERS[i]) == 0) return 1;
    }
    return 0;
}

/*
 * Advance through Lean source skipping comments and string/char literals,
 * and read the next identifier token (allowing '.' inside option names when
 * allow_dots != 0). Returns 1 if a token was read, 0 on EOF, -1 on lexical error.
 */
static int next_lean_code_token(const uint8_t *src, size_t len, size_t *pos,
                                int *prev_ident, int allow_dots, char out_tok[128]) {
    int block_depth = 0;
    size_t i = *pos;

    while (i < len) {
        unsigned char c = src[i];
        unsigned char next = (i + 1u < len) ? src[i + 1u] : 0u;

        if (block_depth > 0) {
            if (c == '/' && next == '-') { block_depth++; i += 2u; }
            else if (c == '-' && next == '/') { block_depth--; i += 2u; }
            else { i++; }
            *prev_ident = 0;
            continue;
        }
        if (c == '/' && next == '-') {
            block_depth = 1;
            i += 2u;
            *prev_ident = 0;
            continue;
        }
        if (c == '-' && next == '-') {
            i += 2u;
            while (i < len && src[i] != '\n') i++;
            *prev_ident = 0;
            continue;
        }
        if (c == 'r' && !(*prev_ident) && (next == '#' || next == '"')) {
            size_t hashes = 0u;
            size_t j = i + 1u;
            while (j < len && src[j] == '#') { hashes++; j++; }
            if (j < len && src[j] == '"') {
                int closed = 0;
                j++;
                while (j < len) {
                    if (src[j] == '"') {
                        size_t k = 0u;
                        while (k < hashes && j + 1u + k < len && src[j + 1u + k] == '#') k++;
                        if (k == hashes) { j += 1u + hashes; closed = 1; break; }
                    }
                    j++;
                }
                if (!closed) return -1;
                i = j;
                *prev_ident = 0;
                continue;
            }
        }
        if (c == '"') {
            i++;
            while (i < len) {
                if (src[i] == '\\' && i + 1u < len) { i += 2u; continue; }
                if (src[i] == '"') { i++; break; }
                i++;
            }
            *prev_ident = 0;
            continue;
        }
        if (c == '\'' && !(*prev_ident)) {
            size_t j = i + 1u;
            if (j < len && src[j] == '\\') {
                j += 2u;
                while (j < len && src[j] != '\'' && src[j] != '\n' && j - i <= 8u) j++;
                if (j < len && src[j] == '\'') { i = j + 1u; *prev_ident = 0; continue; }
            } else if (j < len && src[j] != '\'' && src[j] != '\n') {
                size_t clen = 1u;
                unsigned char lead = src[j];
                if ((lead & 0xe0u) == 0xc0u) clen = 2u;
                else if ((lead & 0xf0u) == 0xe0u) clen = 3u;
                else if ((lead & 0xf8u) == 0xf0u) clen = 4u;
                if (j + clen < len && src[j + clen] == '\'') { i = j + clen + 1u; *prev_ident = 0; continue; }
            }
        }
        if (c == 0xc2u && (next == 0xabu || next == 0xbbu)) {
            i += 2u;
            *prev_ident = 0;
            continue;
        }
        if (is_ident_char(c)) {
            size_t tlen = 0u;
            while (i < len) {
                unsigned char tc = src[i];
                unsigned char tnext = (i + 1u < len) ? src[i + 1u] : 0u;
                if (tc == 0xc2u && (tnext == 0xabu || tnext == 0xbbu)) {
                    i += 2u;
                    continue;
                }
                if (is_ident_char(tc) || (allow_dots && tc == '.')) {
                    if (tlen + 1u < 128u) out_tok[tlen++] = (char)tc;
                    i++;
                } else {
                    break;
                }
            }
            out_tok[tlen] = '\0';
            *prev_ident = 1;
            *pos = i;
            return 1;
        }
        if (c == '@') {
            /* An attribute @[...] also begins declarations; mark as starter token "@" */
            out_tok[0] = '@';
            out_tok[1] = '\0';
            *prev_ident = 0;
            *pos = i + 1u;
            return 1;
        }
        *prev_ident = 0;
        i++;
    }
    *pos = i;
    return 0;
}

/*
 * Gate 6a & Gate 6b lexical elegance enforcement:
 *  - Gate 6a: forbid maxHeartbeats, maxRecDepth, synthInstance.maxHeartbeats, synthInstance.maxSize
 *  - Gate 6b: forbid duplicate set_option <name> and any set_option after the first declaration
 */
static int check_lean_elegance_lexical(const uint8_t *src, size_t len, char bad_reason[128]) {
    size_t pos = 0u;
    int prev_ident = 0;
    int seen_decl = 0;
    StrList seen_opts = {NULL, 0u, 0u};
    char tok[128];
    int rc;

    while ((rc = next_lean_code_token(src, len, &pos, &prev_ident, 0, tok)) != 0) {
        if (rc < 0) {
            strcpy(bad_reason, "unclosed_raw_string");
            sl_free(&seen_opts);
            return 0;
        }
        if (strcmp(tok, "set_option") == 0) {
            char opt[128];
            size_t k;
            int orc = next_lean_code_token(src, len, &pos, &prev_ident, 1, opt);
            if (orc <= 0 || opt[0] == '@') {
                strcpy(bad_reason, "malformed_set_option");
                sl_free(&seen_opts);
                return 0;
            }
            if (strstr(opt, "maxHeartbeats") != NULL ||
                strstr(opt, "maxRecDepth") != NULL ||
                strcmp(opt, "synthInstance.maxSize") == 0) {
                snprintf(bad_reason, 128u, "forbidden_option:%.90s", opt);
                sl_free(&seen_opts);
                return 0;
            }
            if (seen_decl) {
                snprintf(bad_reason, 128u, "mid_file_set_option:%.90s", opt);
                sl_free(&seen_opts);
                return 0;
            }
            for (k = 0u; k < seen_opts.len; ++k) {
                if (strcmp(seen_opts.items[k], opt) == 0) {
                    snprintf(bad_reason, 128u, "duplicate_set_option:%.90s", opt);
                    sl_free(&seen_opts);
                    return 0;
                }
            }
            sl_push(&seen_opts, opt);
        } else if (tok[0] == '@' || is_decl_starter_tok(tok)) {
            seen_decl = 1;
        }
    }
    sl_free(&seen_opts);
    return 1;
}

/* ==================== Subprocess Runner ==================== */

typedef struct {
    int exit_code;
    char *out;
    size_t out_len;
    char *err;
    size_t err_len;
} ProcRes;

static void proc_free(ProcRes *r) {
    free(r->out);
    free(r->err);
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

static ProcRes run_tool(const char *root, char *const argv[], const char *lean_path) {
    int out_pipe[2], err_pipe[2];
    pid_t pid;
    ProcRes res;
    size_t out_cap = 0u, err_cap = 0u;
    struct pollfd fds[2];
    int open_cnt = 2, status = 0;

    memset(&res, 0, sizeof(res));
    res.out = xstrdup("");
    res.err = xstrdup("");
    out_cap = 1u;
    err_cap = 1u;

    if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0) stop_msg("pipe failed");
    pid = fork();
    if (pid < 0) stop_msg("fork failed");
    if (pid == 0) {
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull >= 0) { dup2(devnull, STDIN_FILENO); close(devnull); }
        dup2(out_pipe[1], STDOUT_FILENO);
        dup2(err_pipe[1], STDERR_FILENO);
        close(out_pipe[0]); close(out_pipe[1]);
        close(err_pipe[0]); close(err_pipe[1]);
        if (chdir(root) != 0) _exit(126);
        if (lean_path != NULL) {
            if (setenv("LEAN_PATH", lean_path, 1) != 0) _exit(126);
        }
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

static int is_blank_str(const char *s) {
    while (*s) {
        if (!isspace((unsigned char)*s)) return 0;
        s++;
    }
    return 1;
}

/* ==================== Gate 6c-6e .olean EleganceProbe ==================== */

static void write_elegance_probe(FILE *efp, const char *stem, const StrList *roots) {
    size_t j;
    fprintf(efp,
        "import Lean\n"
        "import %s\n"
        "open Lean Meta\n\n"
        "def depsOf (c : ConstantInfo) : Array Name :=\n"
        "  match c with\n"
        "  | .axiomInfo _ => #[]\n"
        "  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants\n"
        "  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants\n"
        "  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants\n"
        "  | .quotInfo _ => #[]\n"
        "  | .ctorInfo v => v.type.getUsedConstants ++ #[v.induct]\n"
        "  | .recInfo v => v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) v.type.getUsedConstants\n"
        "  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray\n\n"
        "def isInductSynthAux (env : Environment) (user : Name) : Bool :=\n"
        "  match user with\n"
        "  | .str p s =>\n"
        "    match env.find? p with\n"
        "    | some (.inductInfo _) =>\n"
        "      s == \"ctorIdx\" || s == \"toCtorIdx\" || s == \"noConfusionType\" ||\n"
        "      s == \"sizeOf_spec\" || s == \"inj\" || s == \"injEq\"\n"
        "    | _ => false\n"
        "  | _ => false\n\n"
        "def xrayUnusedHyps (type value : Expr) : MetaM Nat :=\n"
        "  forallTelescope type fun xs concl => do\n"
        "    let body := (mkAppN value xs).headBeta\n"
        "    let mut unused := 0\n"
        "    for i in [0:xs.size] do\n"
        "      let x := xs[i]!\n"
        "      let ty <- inferType x\n"
        "      if <- isProp ty then\n"
        "        let fv := x.fvarId!\n"
        "        let mut dep := body.containsFVar fv || concl.containsFVar fv\n"
        "        for j in [i+1:xs.size] do\n"
        "          if (<- inferType xs[j]!).containsFVar fv then dep := true\n"
        "        if !dep then unused := unused + 1\n"
        "    return unused\n\n"
        "#eval show MetaM Unit from do\n"
        "  let env <- getEnv\n"
        "  let some idx := env.getModuleIdx? `%s | throwError \"module not found\"\n"
        "  let roots : Array Name := #[",
        stem, stem);
    for (j = 0u; j < roots->len; ++j) {
        fprintf(efp, "%s`%s", (j > 0u) ? ", " : "", roots->items[j]);
    }
    fprintf(efp,
        "]\n"
        "  for r in roots do\n"
        "    if (env.find? r).isNone then\n"
        "      throwError s!\"MISSING_ROOT:{r}\"\n"
        "  let mut reach : NameSet := {}\n"
        "  let mut st : Array Name := roots\n"
        "  while !st.isEmpty do\n"
        "    let n := st.back!\n"
        "    st := st.pop\n"
        "    if reach.contains n then continue\n"
        "    reach := reach.insert n\n"
        "    if let some c := env.find? n then\n"
        "      for d in depsOf c do\n"
        "        if !reach.contains d then st := st.push d\n"
        "  let mut dead : Array String := #[]\n"
        "  let mut badAx : Array String := #[]\n"
        "  let mut unusedHyps : Array String := #[]\n"
        "  for (name, c) in env.constants.map₁.toList do\n"
        "    if env.getModuleIdxFor? name != some idx then continue\n"
        "    let axs <- Lean.collectAxioms name\n"
        "    if !axs.isEmpty then\n"
        "      badAx := badAx.push s!\"{privateToUserName name}:{axs.toList}\"\n"
        "    let user := privateToUserName name\n"
        "    if user.isInternalDetail then continue\n"
        "    if (<- findDeclarationRanges? name).isNone then continue\n"
        "    if env.isProjectionFn name || isAuxRecursor env name || isNoConfusion env name || isInductSynthAux env user then continue\n"
        "    match c with\n"
        "    | .thmInfo t =>\n"
        "      if !reach.contains name then dead := dead.push user.toString\n"
        "      let u <- try xrayUnusedHyps t.type t.value catch _ => pure 0\n"
        "      if u > 0 then unusedHyps := unusedHyps.push s!\"{user}:{u}\"\n"
        "    | .defnInfo _ =>\n"
        "      if !reach.contains name then dead := dead.push user.toString\n"
        "    | _ => pure ()\n"
        "  if !badAx.isEmpty || !dead.isEmpty || !unusedHyps.isEmpty then\n"
        "    throwError s!\"ELEGANCE_FAIL badAx={badAx.toList} dead={dead.toList} unusedHyps={unusedHyps.toList}\"\n"
        "  IO.println \"ELEGANCE_OK\"\n");
}

/* ==================== Edition Verification ==================== */

typedef struct {
    char *name;
    char *digest;
    StrList theorems;
    char *rec_sha256;     /* receipts/originals.json values; NULL / -1 when not recorded */
    long rec_bytes;
    long rec_lines;
    long rec_constants;
} LeanSubject;

/* A recorded count must be a plain non-negative decimal integer. */
static long json_count(const JVal *v, const char *what) {
    const char *t;
    long acc = 0L;
    if (!v) return -1L;
    if (v->type != J_NUM || v->sval[0] == '\0') {
        fprintf(stderr, "STOP receipts/originals.json: %s is not a number\n", what);
        exit(1);
    }
    for (t = v->sval; *t; ++t) {
        if (*t < '0' || *t > '9' || acc > 100000000L) {
            fprintf(stderr, "STOP receipts/originals.json: %s is not a small non-negative integer\n", what);
            exit(1);
        }
        acc = acc * 10L + (long)(*t - '0');
    }
    return acc;
}

#define SYNC_ELABORATION "lean -j1 -D Elab.async=false"

/* Is `constants` in this receipt declared to be the synchronous-elaboration count? */
static int receipt_counts_synchronously(const JVal *orig) {
    const JVal *mode = orig ? jobj_get(orig, "constants_elaboration") : NULL;
    if (!mode) return 0;
    if (mode->type != J_STR || strcmp(mode->sval, SYNC_ELABORATION) != 0) {
        fprintf(stderr, "STOP receipts/originals.json: unsupported constants_elaboration "
                        "(expected \"" SYNC_ELABORATION "\")\n");
        exit(1);
    }
    return 1;
}

static int cmp_subj(const void *a, const void *b) {
    const LeanSubject *sa = (const LeanSubject *)a;
    const LeanSubject *sb = (const LeanSubject *)b;
    return strcmp(sa->name, sb->name);
}

static void find_repo_root(char out_root[PATH_MAX]) {
    char cur[PATH_MAX];
    if (!getcwd(cur, sizeof(cur))) stop_msg("getcwd failed");
    for (;;) {
        char probe[PATH_MAX];
        char *slash;
        if (snprintf(probe, sizeof(probe), "%s/lean-toolchain", cur) < (int)sizeof(probe) &&
            file_exists(probe)) {
            strcpy(out_root, cur);
            return;
        }
        slash = strrchr(cur, '/');
        if (!slash || slash == cur) break;
        *slash = '\0';
    }
    if (!getcwd(out_root, PATH_MAX)) stop_msg("getcwd failed");
}

static int is_pure_math_folder(const char *edition) {
    size_t n = strlen(edition);
    while (n > 0u && edition[n - 1u] == '/') n--;
    if (n == 9u && strncmp(edition, "pure-math", 9u) == 0) return 1;
    if (n >= 10u && strncmp(edition + n - 10u, "/pure-math", 10u) == 0) return 1;
    return 0;
}

typedef enum { LEDGER, LEAN_CHECK, EXTERNAL_CHECK } CheckMode;

static void check_one_subject_olean(const char *root, const char *edition, const LeanSubject *subj,
                                    CheckMode mode, int run_elegance) {
    char src_path[PATH_MAX];
    char tmp_tpl[PATH_MAX];
    char *work;
    char olean_path[PATH_MAX], probe_path[PATH_MAX], eprobe_path[PATH_MAX];
    const char *base, *dot;
    char stem[256];
    FILE *pfp;
    char *lean_argv1[8];
    char *lean_argv2[3];
    ProcRes p1, p2;
    char *expected = NULL;
    size_t exp_len = 0u, exp_cap = 0u, j;

    if (snprintf(src_path, sizeof(src_path), "%s/%s", edition, subj->name) >= (int)sizeof(src_path))
        stop_msg("source path too long");

    base = strrchr(subj->name, '/');
    base = base ? base + 1 : subj->name;
    dot = strrchr(base, '.');
    if (!dot || (size_t)(dot - base) >= sizeof(stem)) stop_msg("invalid Lean filename");
    memcpy(stem, base, (size_t)(dot - base));
    stem[dot - base] = '\0';

    make_tmp_template(tmp_tpl, sizeof(tmp_tpl), "copull-vza-XXXXXX");
    work = mkdtemp(tmp_tpl);
    if (!work) stop_msg("mkdtemp failed");
    snprintf(olean_path, sizeof(olean_path), "%s/%s.olean", work, stem);
    snprintf(probe_path, sizeof(probe_path), "%s/Probe.lean", work);
    snprintf(eprobe_path, sizeof(eprobe_path), "%s/EleganceProbe.lean", work);

    /* Synchronous single-threaded elaboration: the set of module constants is then the one
     * recorded in receipts/originals.json. */
    lean_argv1[0] = "lean";
    lean_argv1[1] = "-j1";
    lean_argv1[2] = "-D";
    lean_argv1[3] = "Elab.async=false";
    lean_argv1[4] = "-o";
    lean_argv1[5] = olean_path;
    lean_argv1[6] = src_path;
    lean_argv1[7] = NULL;
    p1 = run_tool(root, lean_argv1, NULL);
    if (p1.exit_code != 0 || !is_blank_str(p1.out) || !is_blank_str(p1.err)) {
        fprintf(stderr, "STOP diagnostics for %s\n%s%s\n", src_path, p1.out, p1.err);
        proc_free(&p1);
        unlink(olean_path);
        rmdir(work);
        exit(1);
    }
    proc_free(&p1);

    if (mode) {
        char *lc_argv[4];
        ProcRes plc;
        lc_argv[0] = "leanchecker";
        lc_argv[1] = "--fresh";
        lc_argv[2] = stem;
        lc_argv[3] = NULL;
        plc = run_tool(root, lc_argv, work);
        if (plc.exit_code != 0 || !is_blank_str(plc.err)) {
            fprintf(stderr, "STOP leanchecker failed for %s\n%s%s\n", src_path, plc.out, plc.err);
            proc_free(&plc);
            unlink(olean_path);
            rmdir(work);
            exit(1);
        }
        proc_free(&plc);
    }

    pfp = fopen(probe_path, "wb");
    if (!pfp) stop_msg("cannot write Probe.lean");
    fprintf(pfp, "import %s\n", stem);
    for (j = 0u; j < subj->theorems.len; ++j) {
        char line[512];
        int n;
        fprintf(pfp, "#print axioms %s\n", subj->theorems.items[j]);
        n = snprintf(line, sizeof(line), "'%s' does not depend on any axioms\n", subj->theorems.items[j]);
        if (n < 0 || (size_t)n >= sizeof(line)) stop_msg("theorem name too long");
        append_bytes(&expected, &exp_len, &exp_cap, line, (size_t)n);
    }
    fclose(pfp);

    lean_argv2[0] = "lean";
    lean_argv2[1] = probe_path;
    lean_argv2[2] = NULL;
    p2 = run_tool(root, lean_argv2, work);
    unlink(probe_path);

    if (p2.exit_code != 0 || !is_blank_str(p2.err) ||
        p2.out_len != exp_len || memcmp(p2.out, expected, exp_len) != 0) {
        fprintf(stderr, "STOP axiom report for %s\n%s%s\n", src_path, p2.out, p2.err);
        proc_free(&p2);
        free(expected);
        unlink(olean_path);
        rmdir(work);
        exit(1);
    }
    proc_free(&p2);
    free(expected);

    {
        char cprobe_path[PATH_MAX], want[64];
        char *c_argv[3];
        ProcRes pc;
        FILE *cfp;
        snprintf(cprobe_path, sizeof(cprobe_path), "%s/CountProbe.lean", work);
        cfp = fopen(cprobe_path, "wb");
        if (!cfp) stop_msg("cannot write CountProbe.lean");
        fprintf(cfp,
            "import Lean\n"
            "import %s\n"
            "open Lean\n\n"
            "#eval show CoreM Unit from do\n"
            "  let env <- getEnv\n"
            "  let some idx := env.getModuleIdx? `%s | throwError \"module not found\"\n"
            "  let mut n : Nat := 0\n"
            "  let mut names : Array String := #[]\n"
            "  for (name, c) in env.constants.map\xe2\x82\x81.toList do\n"
            "    if env.getModuleIdxFor? name != some idx then continue\n"
            "    n := n + 1\n"
            "    let ax <- Lean.collectAxioms name\n"
            "    unless ax.isEmpty do throwError s!\"axioms for {name}: {ax}\"\n"
            "    if !isPrivateName name then\n"
            "      if let .thmInfo _ := c then names := names.push name.toString\n"
            "  if n == 0 then throwError \"empty module\"\n"
            "  if %s then\n"
            "    let some work <- IO.getEnv \"LEAN_PATH\" | throwError \"missing work directory\"\n"
            "    IO.FS.writeFile (System.FilePath.mk work / \"public.txt\") (String.intercalate \"\\n\" names.toList ++ \"\\n\")\n"
            "  IO.println s!\"CONSTANTS {n}\"\n",
            stem, stem, mode == EXTERNAL_CHECK ? "true" : "false");
        fclose(cfp);
        c_argv[0] = "lean";
        c_argv[1] = cprobe_path;
        c_argv[2] = NULL;
        pc = run_tool(root, c_argv, work);
        unlink(cprobe_path);
        snprintf(want, sizeof(want), "CONSTANTS %ld\n", subj->rec_constants);
        if (pc.exit_code != 0 || !is_blank_str(pc.err) ||
            (subj->rec_constants >= 0L && strcmp(pc.out, want) != 0)) {
            fprintf(stderr, "STOP all-constant axiom audit or count mismatch for %s "
                            "(recorded %ld)\n%s%s\n", src_path, subj->rec_constants, pc.out, pc.err);
            proc_free(&pc);
            unlink(olean_path);
            rmdir(work);
            exit(1);
        }
        proc_free(&pc);
    }

    if (mode == EXTERNAL_CHECK) {
        char *export_argv[] = { "bash", "scripts/check_export.sh", stem, NULL };
        ProcRes result = run_tool(root, export_argv, work);
        if (result.exit_code != 0 || !is_blank_str(result.err)) {
            fprintf(stderr, "STOP external replay of %s\n%s%s\n", src_path, result.out, result.err);
            exit(1);
        }
        fputs(result.out, stdout);
        fflush(stdout);
        proc_free(&result);
    }

    if (run_elegance) {
        FILE *efp = fopen(eprobe_path, "wb");
        char *e_argv[3];
        ProcRes pe;
        if (!efp) stop_msg("cannot write EleganceProbe.lean");
        write_elegance_probe(efp, stem, &subj->theorems);
        fclose(efp);
        e_argv[0] = "lean";
        e_argv[1] = eprobe_path;
        e_argv[2] = NULL;
        pe = run_tool(root, e_argv, work);
        unlink(eprobe_path);
        if (pe.exit_code != 0 || !is_blank_str(pe.err) || strcmp(pe.out, "ELEGANCE_OK\n") != 0) {
            fprintf(stderr, "STOP elegance gate failed for %s\n%s%s\n", src_path, pe.out, pe.err);
            proc_free(&pe);
            unlink(olean_path);
            rmdir(work);
            exit(1);
        }
        proc_free(&pe);
    }

    unlink(olean_path);
    rmdir(work);
}

static void run_subject_checks(const char *root, const char *edition, const LeanSubject *rows,
                               size_t n_rows, CheckMode mode, int run_elegance, int inner_jobs) {
    size_t i;
    if (inner_jobs <= 1 || n_rows <= 1u) {
        for (i = 0u; i < n_rows; ++i) {
            check_one_subject_olean(root, edition, &rows[i], mode, run_elegance);
        }
        return;
    }
    {
        size_t active = 0u, next_idx = 0u;
        int failed = 0;
        fflush(stdout);
        fflush(stderr);
        /* After a failure nothing new is started; the loop ends when the running children do. */
        while ((!failed && next_idx < n_rows) || active > 0u) {
            while (!failed && next_idx < n_rows && active < (size_t)inner_jobs) {
                pid_t pid = fork();
                if (pid < 0) stop_msg("fork failed");
                if (pid == 0) {
                    check_one_subject_olean(root, edition, &rows[next_idx], mode, run_elegance);
                    _exit(0);
                }
                next_idx++;
                active++;
            }
            if (active > 0u) {
                int st = 0;
                pid_t w = waitpid(-1, &st, 0);
                if (w < 0) {
                    if (errno == EINTR) continue;
                    stop_msg("waitpid failed");
                }
                active--;
                if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) failed = 1;
            }
        }
        if (failed) exit(1);
    }
}

static size_t verify_subjects_phase_a(const char *edition, const LeanSubject *rows, size_t n_rows,
                                      int is_archival, int strict_lexical, int run_elegance) {
    size_t i, done = 0u;
    for (i = 0u; i < n_rows; ++i) {
        char src_path[PATH_MAX];
        size_t slen = 0u;
        uint8_t *raw;
        char hex[65];

        if (snprintf(src_path, sizeof(src_path), "%s/%s", edition, rows[i].name) >= (int)sizeof(src_path))
            stop_msg("source path too long");
        raw = read_file_all(src_path, &slen);
        if (!raw) stop_msg("cannot read Lean source");
        sha256_bytes_hex(raw, slen, hex);
        if (strcmp(hex, rows[i].digest) != 0) {
            fprintf(stderr, "STOP %s differs from its recorded digest\n", src_path);
            exit(1);
        }
        if (rows[i].rec_sha256 && strcmp(hex, rows[i].rec_sha256) != 0) {
            fprintf(stderr, "STOP %s differs from the sha256 in receipts/originals.json\n", src_path);
            exit(1);
        }
        if (rows[i].rec_bytes >= 0L && (size_t)rows[i].rec_bytes != slen) {
            fprintf(stderr, "STOP %s has %zu bytes, receipts/originals.json records %ld\n",
                    src_path, slen, rows[i].rec_bytes);
            exit(1);
        }
        if (rows[i].rec_lines >= 0L) {
            size_t k, nl = 0u;
            for (k = 0u; k < slen; ++k) if (raw[k] == (uint8_t)'\n') nl++;
            if ((size_t)rows[i].rec_lines != nl) {
                fprintf(stderr, "STOP %s has %zu lines, receipts/originals.json records %ld\n",
                        src_path, nl, rows[i].rec_lines);
                exit(1);
            }
        }
        {
            char bad_tok[64];
            if (!check_lean_lexical_hygiene(raw, slen, is_archival && !strict_lexical, bad_tok)) {
                fprintf(stderr, "STOP forbidden token '%s' in %s\n", bad_tok, src_path);
                exit(1);
            }
        }
        if (run_elegance) {
            char bad_eleg[128];
            if (!check_lean_elegance_lexical(raw, slen, bad_eleg)) {
                fprintf(stderr, "STOP elegance lexical gate (%s) in %s\n", bad_eleg, src_path);
                exit(1);
            }
        }
        free(raw);
        if (rows[i].theorems.len == 0u) {
            fprintf(stderr, "STOP no theorem is named for %s\n", src_path);
            exit(1);
        }
        done += rows[i].theorems.len;
    }
    return done;
}

static size_t examine_edition(const char *root, const char *edition, CheckMode mode,
                              int strict_lexical, int use_elegance, int inner_jobs, int *out_ran_elegance) {
    char p_scope[PATH_MAX], p_orig[PATH_MAX], p_catalogue[PATH_MAX], p_proof_dir[PATH_MAX];
    JVal *scope, *orig = NULL, *catalogue = NULL;
    const JVal *subjects, *criteria, *roots, *images, *sources, *level_v;
    int is_archival = 0;
    int run_elegance = 0;
    StrList default_names = {NULL, 0u, 0u};
    StrList disk_lean = {NULL, 0u, 0u};
    LeanSubject *rows = NULL;
    size_t n_rows = 0u, i, j, done = 0u;
    int sync_constants = 0;
    DIR *d;
    struct dirent *ent;

    if (snprintf(p_scope, sizeof(p_scope), "%s/proof/scope.json", edition) >= (int)sizeof(p_scope))
        stop_msg("path too long");
    if (!file_exists(p_scope)) {
        fprintf(stderr, "STOP no edition: %s\n", edition);
        exit(1);
    }
    scope = json_parse_file(p_scope);
    if (!scope || scope->type != J_OBJ) stop_msg("invalid proof/scope.json");
    level_v = jobj_get(scope, "level");
    is_archival = (level_v && level_v->type == J_STR && strcmp(level_v->sval, "archival") == 0);
    run_elegance = !is_archival && (use_elegance || is_pure_math_folder(edition));
    if (out_ran_elegance) *out_ran_elegance = run_elegance;

    if (snprintf(p_orig, sizeof(p_orig), "%s/receipts/originals.json", edition) < (int)sizeof(p_orig) &&
        file_exists(p_orig)) {
        orig = json_parse_file(p_orig);
        if (!orig || orig->type != J_OBJ) stop_msg("invalid receipts/originals.json");
    }
    sync_constants = receipt_counts_synchronously(orig);
    if (snprintf(p_catalogue, sizeof(p_catalogue), "%s/spec/CATALOGUE_MANIFEST.json", edition) < (int)sizeof(p_catalogue) &&
        file_exists(p_catalogue)) {
        catalogue = json_parse_file(p_catalogue);
        if (!catalogue || catalogue->type != J_OBJ) stop_msg("invalid spec/CATALOGUE_MANIFEST.json");
    }

    criteria = jobj_get(scope, "criteria");
    if (criteria && criteria->type == J_OBJ) {
        for (i = 0u; i < criteria->len; ++i) {
            const JVal *arr = criteria->members[i].val;
            if (arr && arr->type == J_ARR) {
                for (j = 0u; j < arr->len; ++j) {
                    if (arr->items[j]->type == J_STR) sl_push(&default_names, arr->items[j]->sval);
                }
            }
        }
    }
    roots = jobj_get(scope, "roots");
    if (roots && roots->type == J_ARR) {
        for (i = 0u; i < roots->len; ++i) {
            const JVal *row = roots->items[i];
            if (row->type == J_ARR && row->len > 0u && row->items[0]->type == J_STR) {
                sl_push(&default_names, row->items[0]->sval);
            }
        }
    }

    subjects = jobj_get(scope, "subjects");
    if (!subjects || subjects->type != J_OBJ) stop_msg("missing subjects in proof/scope.json");

    rows = (LeanSubject *)xmalloc((subjects->len ? subjects->len : 1u) * sizeof(LeanSubject));
    for (i = 0u; i < subjects->len; ++i) {
        const char *name = subjects->members[i].key;
        const JVal *val = subjects->members[i].val;
        size_t nlen = strlen(name);
        if (nlen >= 5u && strcmp(name + nlen - 5u, ".lean") == 0) {
            int found_in_orig = 0;
            if (!val || val->type != J_STR) stop_msg("non-string subject digest");
            rows[n_rows].name = xstrdup(name);
            rows[n_rows].digest = xstrdup(val->sval);
            memset(&rows[n_rows].theorems, 0, sizeof(StrList));
            rows[n_rows].rec_sha256 = NULL;
            rows[n_rows].rec_bytes = -1L;
            rows[n_rows].rec_lines = -1L;
            rows[n_rows].rec_constants = -1L;

            images = orig ? jobj_get(orig, "images") : NULL;
            if (images && images->type == J_ARR) {
                for (j = 0u; j < images->len; ++j) {
                    const JVal *im = images->items[j];
                    const JVal *im_name = jobj_get(im, "name");
                    const JVal *im_roots = jobj_get(im, "roots");
                    if (im_name && im_name->type == J_STR && strcmp(im_name->sval, name) == 0) {
                        const JVal *im_sha = jobj_get(im, "sha256");
                        found_in_orig = 1;
                        if (im_sha) {
                            if (im_sha->type != J_STR) stop_msg("non-string sha256 in receipts/originals.json");
                            free(rows[n_rows].rec_sha256);
                            rows[n_rows].rec_sha256 = xstrdup(im_sha->sval);
                        }
                        rows[n_rows].rec_bytes = json_count(jobj_get(im, "bytes"), "bytes");
                        rows[n_rows].rec_lines = json_count(jobj_get(im, "lines"), "lines");
                        if (sync_constants)
                            rows[n_rows].rec_constants = json_count(jobj_get(im, "constants"), "constants");
                        if (im_roots && im_roots->type == J_ARR) {
                            size_t k;
                            for (k = 0u; k < im_roots->len; ++k) {
                                if (im_roots->items[k]->type == J_STR)
                                    sl_push_unique(&rows[n_rows].theorems, im_roots->items[k]->sval);
                            }
                        }
                    }
                }
            }
            sources = catalogue ? jobj_get(catalogue, "sources") : NULL;
            if (sources && sources->type == J_ARR) {
                for (j = 0u; j < sources->len; ++j) {
                    const JVal *src = sources->items[j];
                    const JVal *fn = jobj_get(src, "filename");
                    const JVal *sigs = jobj_get(src, "signatures");
                    if (fn && fn->type == J_STR && strcmp(fn->sval, name) == 0 && sigs && sigs->type == J_ARR) {
                        size_t k;
                        found_in_orig = 1;
                        for (k = 0u; k < sigs->len; ++k) {
                            const JVal *sn = jobj_get(sigs->items[k], "name");
                            if (sn && sn->type == J_STR)
                                sl_push_unique(&rows[n_rows].theorems, sn->sval);
                        }
                    }
                }
            }
            if (!found_in_orig) {
                for (j = 0u; j < default_names.len; ++j) {
                    sl_push_unique(&rows[n_rows].theorems, default_names.items[j]);
                }
            }
            n_rows++;
        }
    }
    if (n_rows == 0u) stop_msg("no Lean subjects recorded");
    qsort(rows, n_rows, sizeof(LeanSubject), cmp_subj);

    if (snprintf(p_proof_dir, sizeof(p_proof_dir), "%s/proof", edition) >= (int)sizeof(p_proof_dir))
        stop_msg("path too long");
    d = opendir(p_proof_dir);
    if (!d) stop_msg("cannot open proof directory");
    while ((ent = readdir(d)) != NULL) {
        size_t elen = strlen(ent->d_name);
        if (elen >= 5u && strcmp(ent->d_name + elen - 5u, ".lean") == 0) {
            char rel[PATH_MAX];
            if (snprintf(rel, sizeof(rel), "proof/%s", ent->d_name) < (int)sizeof(rel)) {
                sl_push(&disk_lean, rel);
            }
        }
    }
    closedir(d);
    if (disk_lean.len > 1u) qsort(disk_lean.items, disk_lean.len, sizeof(char *), cmp_strptr);
    if (disk_lean.len != n_rows) stop_msg("Lean sources differ from proof/scope.json");
    for (i = 0u; i < n_rows; ++i) {
        if (strcmp(rows[i].name, disk_lean.items[i]) != 0)
            stop_msg("Lean source list differs from proof/scope.json");
    }

    done = verify_subjects_phase_a(edition, rows, n_rows, is_archival, strict_lexical, run_elegance);
    run_subject_checks(root, edition, rows, n_rows, mode, run_elegance, inner_jobs);

    for (i = 0u; i < n_rows; ++i) {
        free(rows[i].name);
        free(rows[i].digest);
        free(rows[i].rec_sha256);
        sl_free(&rows[i].theorems);
    }
    free(rows);
    sl_free(&default_names);
    sl_free(&disk_lean);
    jfree(scope);
    jfree(orig);
    jfree(catalogue);
    return done;
}

static void collect_shelf(const char *root, const char *shelf, StrList *out) {
    char path[PATH_MAX];
    DIR *d;
    struct dirent *ent;
    StrList sub = {NULL, 0u, 0u};
    size_t i;

    if (snprintf(path, sizeof(path), "%s/%s", root, shelf) >= (int)sizeof(path))
        stop_msg("shelf path too long");
    d = opendir(path);
    if (!d) stop_msg("cannot open shelf directory");
    while ((ent = readdir(d)) != NULL) {
        char full[PATH_MAX + 512];
        if (ent->d_name[0] == '.') continue;
        if (snprintf(full, sizeof(full), "%s/%s", path, ent->d_name) >= (int)sizeof(full))
            stop_msg("edition path too long");
        if (dir_exists(full)) sl_push(&sub, full);
    }
    closedir(d);
    if (sub.len > 1u) qsort(sub.items, sub.len, sizeof(char *), cmp_strptr);
    for (i = 0u; i < sub.len; ++i) sl_push(out, sub.items[i]);
    sl_free(&sub);
}

int main(int argc, char **argv) {
    int check_all = 0;
    CheckMode mode = LEDGER;
    int strict_lexical = 0;
    int use_elegance = 0;
    int jobs = 1;
    StrList folders = {NULL, 0u, 0u};
    char root[PATH_MAX];
    char *ver_argv[3] = { "lean", "--version", NULL };
    char needle[64];
    ProcRes ver;
    size_t i, total = 0u;

    for (i = 1u; i < (size_t)argc; ++i) {
        if (strcmp(argv[i], "--all") == 0) {
            check_all = 1;
        } else if (strcmp(argv[i], "--leanchecker") == 0) {
            if (mode == LEDGER) mode = LEAN_CHECK;
        } else if (strcmp(argv[i], "--nanoda") == 0) {
            mode = EXTERNAL_CHECK;
        } else if (strcmp(argv[i], "--strict-lexical") == 0) {
            strict_lexical = 1;
        } else if (strcmp(argv[i], "--elegance") == 0) {
            use_elegance = 1;
        } else if ((strcmp(argv[i], "--jobs") == 0 || strcmp(argv[i], "-j") == 0) && i + 1u < (size_t)argc) {
            long jv = strtol(argv[++i], NULL, 10);
            if (jv < 1L || jv > 64L) stop_msg("invalid --jobs count (expected 1..64)");
            jobs = (int)jv;
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            printf("Usage: verify_zero_axiom [--leanchecker | --nanoda] [--strict-lexical] [--elegance] [--jobs N] (--all | FOLDER [FOLDER ...])\n");
            return 0;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "Unknown option: %s\n", argv[i]);
            return 2;
        } else {
            char resolved[PATH_MAX];
            if (!realpath(argv[i], resolved)) {
                fprintf(stderr, "STOP no edition: %s\n", argv[i]);
                return 1;
            }
            sl_push(&folders, resolved);
        }
    }

    if ((check_all && folders.len > 0u) || (!check_all && folders.len == 0u)) {
        fprintf(stderr, "Usage: verify_zero_axiom [--leanchecker | --nanoda] [--strict-lexical] [--elegance] [--jobs N] (--all | FOLDER [FOLDER ...])\n");
        sl_free(&folders);
        return 2;
    }

    find_repo_root(root);

    ver = run_tool(root, ver_argv, NULL);
    snprintf(needle, sizeof(needle), "(version %s,", LEAN_VERSION);
    if (ver.exit_code != 0 || strstr(ver.out, needle) == NULL) {
        fprintf(stderr, "STOP Lean %s is needed, found: %s%s\n", LEAN_VERSION, ver.out, ver.err);
        proc_free(&ver);
        sl_free(&folders);
        return 1;
    }
    proc_free(&ver);

    if (check_all) {
        char pm[PATH_MAX + 32];
        collect_shelf(root, "certificates", &folders);
        collect_shelf(root, "industrial-classic", &folders);
        collect_shelf(root, "physics", &folders);
        collect_shelf(root, "selected", &folders);
        if (snprintf(pm, sizeof(pm), "%s/pure-math", root) >= (int)sizeof(pm))
            stop_msg("pure-math path too long");
        sl_push(&folders, pm);
    }

    if (jobs <= 1 || folders.len <= 1u) {
        for (i = 0u; i < folders.len; ++i) {
            int ran_elegance = 0;
            size_t n = examine_edition(root, folders.items[i], mode, strict_lexical, use_elegance, jobs, &ran_elegance);
            const char *disp = folders.items[i];
            size_t rlen = strlen(root);
            if (strncmp(disp, root, rlen) == 0 && disp[rlen] == '/') disp += rlen + 1u;
            total += n;
            printf("ok  %-44s %3zu named theorems, no axiom%s%s\n",
                   disp, n,
                   mode == EXTERNAL_CHECK ? " (+leanchecker +nanoda)" : mode ? " (+leanchecker)" : "",
                   ran_elegance ? " (+elegance)" : "");
            fflush(stdout);
        }
    } else {
        char batch_tpl[PATH_MAX];
        char *bdir;
        size_t active = 0u, next_idx = 0u;
        int failed = 0;
        make_tmp_template(batch_tpl, sizeof(batch_tpl), "copull-vzab-XXXXXX");
        bdir = mkdtemp(batch_tpl);
        if (!bdir) stop_msg("mkdtemp failed");
        fflush(stdout);
        fflush(stderr);
        /* After a failure nothing new is started; the loop ends when the running children do. */
        while ((!failed && next_idx < folders.len) || active > 0u) {
            while (!failed && next_idx < folders.len && active < (size_t)jobs) {
                size_t idx = next_idx++;
                pid_t pid = fork();
                if (pid < 0) stop_msg("fork failed");
                if (pid == 0) {
                    char rpath[PATH_MAX];
                    FILE *rfp;
                    int ran_elegance = 0;
                    int sub_jobs = is_pure_math_folder(folders.items[idx]) ? jobs : 1;
                    size_t n = examine_edition(root, folders.items[idx], mode, strict_lexical, use_elegance, sub_jobs, &ran_elegance);
                    snprintf(rpath, sizeof(rpath), "%s/%zu.res", bdir, idx);
                    rfp = fopen(rpath, "wb");
                    if (!rfp) _exit(1);
                    fprintf(rfp, "%zu %d\n", n, ran_elegance);
                    fclose(rfp);
                    _exit(0);
                }
                active++;
            }
            if (active > 0u) {
                int st = 0;
                pid_t w = waitpid(-1, &st, 0);
                if (w < 0) {
                    if (errno == EINTR) continue;
                    stop_msg("waitpid failed");
                }
                active--;
                if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) failed = 1;
            }
        }
        for (i = 0u; i < folders.len; ++i) {
            char rpath[PATH_MAX];
            snprintf(rpath, sizeof(rpath), "%s/%zu.res", bdir, i);
            if (!failed) {
                FILE *rfp = fopen(rpath, "rb");
                size_t n = 0u;
                int ran_elegance = 0;
                const char *disp = folders.items[i];
                size_t rlen = strlen(root);
                if (!rfp || fscanf(rfp, "%zu %d", &n, &ran_elegance) != 2) {
                    if (rfp) fclose(rfp);
                    failed = 1;
                } else {
                    fclose(rfp);
                    if (strncmp(disp, root, rlen) == 0 && disp[rlen] == '/') disp += rlen + 1u;
                    total += n;
                    printf("ok  %-44s %3zu named theorems, no axiom%s%s\n",
                           disp, n,
                           mode == EXTERNAL_CHECK ? " (+leanchecker +nanoda)" : mode ? " (+leanchecker)" : "",
                           ran_elegance ? " (+elegance)" : "");
                }
            }
            unlink(rpath);
        }
        rmdir(bdir);
        if (failed) {
            sl_free(&folders);
            return 1;
        }
    }

    if (total == 0u) stop_msg("nothing was checked");
    printf("verified %zu named theorem occurrences in %zu folders\n", total, folders.len);
    sl_free(&folders);
    return 0;
}
