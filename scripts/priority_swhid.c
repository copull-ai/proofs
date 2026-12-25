/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Portable ISO C99 + POSIX.1-2008 Prior-Art & Software Heritage SWHID Notary Tool.
 *
 * Implements FIPS 180-4 SHA-256 and FIPS 180-4 SHA-1 from scratch with zero
 * external dependencies, computing:
 *   - Raw file SHA-256 digests
 *   - Git blob / Software Heritage intrinsic content identifiers (SWHID v1):
 *       swh:1:cnt:<sha1("blob <byte_len>\0" || content)>
 *   - Deterministic JSON notary records for a single crystal file or an edition
 *     directory (lexicographically sorted regular files, skipping .git)
 *   - Exact post-push Software Heritage Save Code Now (curl) and OpenTimestamps
 *     (ots stamp) commands for prior-art priority anchoring.
 *
 * Build:
 *   cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror \
 *      priority_swhid.c -o priority_swhid
 *
 * Usage:
 *   ./priority_swhid --self-test
 *   ./priority_swhid [--repo URL] [--sums FILE] <file_or_dir> [...]
 */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include <dirent.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

#define DEFAULT_REPO_URL "https://github.com/copull-ai/proofs"
#define DEFAULT_SUMS_FILE "SHA256SUMS"
#define IO_CHUNK_BYTES 65536u

/* ==================== Portable FIPS 180-4 SHA-256 ==================== */

typedef struct {
    uint32_t h[8];
    uint64_t total_bytes;
    size_t buf_len;
    uint8_t buf[64];
} Sha256Ctx;

static const uint32_t SHA256_IV[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};

static const uint32_t SHA256_K[64] = {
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

static uint32_t rotr32(uint32_t x, unsigned int r) {
    r &= 31u;
    return (x >> r) | (x << ((0u - r) & 31u));
}

static uint32_t rotl32(uint32_t x, unsigned int r) {
    r &= 31u;
    return (x << r) | (x >> ((0u - r) & 31u));
}

static uint32_t load_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) |
           ((uint32_t)p[2] << 8u)  |  (uint32_t)p[3];
}

static void store_be32(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24u);
    p[1] = (uint8_t)(x >> 16u);
    p[2] = (uint8_t)(x >> 8u);
    p[3] = (uint8_t)x;
}

static void store_be64(uint8_t *p, uint64_t x) {
    store_be32(p, (uint32_t)(x >> 32u));
    store_be32(p + 4u, (uint32_t)(x & 0xffffffffu));
}

static void sha256_compress(Sha256Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    uint32_t a, b, c, d, e, f, g, h;
    unsigned i;

    for (i = 0u; i < 16u; ++i) {
        w[i] = load_be32(block + 4u * i);
    }
    for (i = 16u; i < 64u; ++i) {
        uint32_t s0 = rotr32(w[i - 15u], 7u) ^ rotr32(w[i - 15u], 18u) ^ (w[i - 15u] >> 3u);
        uint32_t s1 = rotr32(w[i - 2u], 17u) ^ rotr32(w[i - 2u], 19u) ^ (w[i - 2u] >> 10u);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }

    a = ctx->h[0]; b = ctx->h[1]; c = ctx->h[2]; d = ctx->h[3];
    e = ctx->h[4]; f = ctx->h[5]; g = ctx->h[6]; h = ctx->h[7];

    for (i = 0u; i < 64u; ++i) {
        uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;

        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }

    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    unsigned i;
    for (i = 0u; i < 8u; ++i) ctx->h[i] = SHA256_IV[i];
    ctx->total_bytes = 0u;
    ctx->buf_len = 0u;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    ctx->total_bytes += (uint64_t)len;
    if (ctx->buf_len > 0u) {
        size_t take = 64u - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 64u) {
            sha256_compress(ctx, ctx->buf);
            ctx->buf_len = 0u;
        }
    }
    while (len >= 64u) {
        sha256_compress(ctx, data);
        data += 64u;
        len -= 64u;
    }
    if (len > 0u) {
        memcpy(ctx->buf, data, len);
        ctx->buf_len = len;
    }
}

static void sha256_final(Sha256Ctx *ctx, uint8_t out[32]) {
    uint64_t bit_len = ctx->total_bytes * 8u;
    unsigned i;

    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 56u) {
        memset(ctx->buf + ctx->buf_len, 0, 64u - ctx->buf_len);
        sha256_compress(ctx, ctx->buf);
        ctx->buf_len = 0u;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56u - ctx->buf_len);
    store_be64(ctx->buf + 56u, bit_len);
    sha256_compress(ctx, ctx->buf);

    for (i = 0u; i < 8u; ++i) {
        store_be32(out + 4u * i, ctx->h[i]);
    }
}

/* ==================== Portable FIPS 180-4 SHA-1 ==================== */

typedef struct {
    uint32_t h[5];
    uint64_t total_bytes;
    size_t buf_len;
    uint8_t buf[64];
} Sha1Ctx;

static void sha1_compress(Sha1Ctx *ctx, const uint8_t block[64]) {
    uint32_t w[80];
    uint32_t a, b, c, d, e;
    unsigned i;

    for (i = 0u; i < 16u; ++i) {
        w[i] = load_be32(block + 4u * i);
    }
    for (i = 16u; i < 80u; ++i) {
        w[i] = rotl32(w[i - 3u] ^ w[i - 8u] ^ w[i - 14u] ^ w[i - 16u], 1u);
    }

    a = ctx->h[0]; b = ctx->h[1]; c = ctx->h[2]; d = ctx->h[3]; e = ctx->h[4];

    for (i = 0u; i < 80u; ++i) {
        uint32_t f, k, temp;
        if (i < 20u) {
            f = (b & c) | ((~b) & d);
            k = 0x5a827999u;
        } else if (i < 40u) {
            f = b ^ c ^ d;
            k = 0x6ed9eba1u;
        } else if (i < 60u) {
            f = (b & c) | (b & d) | (c & d);
            k = 0x8f1bbcdcu;
        } else {
            f = b ^ c ^ d;
            k = 0xca62c1d6u;
        }
        temp = rotl32(a, 5u) + f + e + k + w[i];
        e = d; d = c; c = rotl32(b, 30u); b = a; a = temp;
    }

    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d; ctx->h[4] += e;
}

static void sha1_init(Sha1Ctx *ctx) {
    ctx->h[0] = 0x67452301u;
    ctx->h[1] = 0xefcdab89u;
    ctx->h[2] = 0x98badcfeu;
    ctx->h[3] = 0x10325476u;
    ctx->h[4] = 0xc3d2e1f0u;
    ctx->total_bytes = 0u;
    ctx->buf_len = 0u;
}

static void sha1_update(Sha1Ctx *ctx, const uint8_t *data, size_t len) {
    ctx->total_bytes += (uint64_t)len;
    if (ctx->buf_len > 0u) {
        size_t take = 64u - ctx->buf_len;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        data += take;
        len -= take;
        if (ctx->buf_len == 64u) {
            sha1_compress(ctx, ctx->buf);
            ctx->buf_len = 0u;
        }
    }
    while (len >= 64u) {
        sha1_compress(ctx, data);
        data += 64u;
        len -= 64u;
    }
    if (len > 0u) {
        memcpy(ctx->buf, data, len);
        ctx->buf_len = len;
    }
}

static void sha1_final(Sha1Ctx *ctx, uint8_t out[20]) {
    uint64_t bit_len = ctx->total_bytes * 8u;
    unsigned i;

    ctx->buf[ctx->buf_len++] = 0x80u;
    if (ctx->buf_len > 56u) {
        memset(ctx->buf + ctx->buf_len, 0, 64u - ctx->buf_len);
        sha1_compress(ctx, ctx->buf);
        ctx->buf_len = 0u;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56u - ctx->buf_len);
    store_be64(ctx->buf + 56u, bit_len);
    sha1_compress(ctx, ctx->buf);

    for (i = 0u; i < 5u; ++i) {
        store_be32(out + 4u * i, ctx->h[i]);
    }
}

/* ==================== Hex & JSON Utilities ==================== */

static void to_hex(const uint8_t *src, size_t len, char *dst) {
    static const char HEX[] = "0123456789abcdef";
    size_t i;
    for (i = 0u; i < len; ++i) {
        dst[2u * i]      = HEX[(src[i] >> 4u) & 0xfu];
        dst[2u * i + 1u] = HEX[src[i] & 0xfu];
    }
    dst[2u * len] = '\0';
}

static void print_json_string(FILE *out, const char *s) {
    fputc('"', out);
    for (; *s != '\0'; ++s) {
        unsigned char c = (unsigned char)*s;
        switch (c) {
            case '"':  fputs("\\\"", out); break;
            case '\\': fputs("\\\\", out); break;
            case '\b': fputs("\\b", out);  break;
            case '\f': fputs("\\f", out);  break;
            case '\n': fputs("\\n", out);  break;
            case '\r': fputs("\\r", out);  break;
            case '\t': fputs("\\t", out);  break;
            default:
                if (c < 0x20u) {
                    fprintf(out, "\\u%04x", (unsigned)c);
                } else {
                    fputc((int)c, out);
                }
                break;
        }
    }
    fputc('"', out);
}

/* ==================== SWHID & File Hashing ==================== */

typedef struct {
    char *path;          /* display path (relative for dir walk, arg for file) */
    uint64_t bytes;
    char sha256_hex[65];
    char swhid[51];      /* "swh:1:cnt:" (10) + 40 hex + NUL */
} FileNotary;

typedef struct {
    FileNotary *items;
    size_t count;
    size_t cap;
} NotaryList;

static int notary_list_push(NotaryList *list, const FileNotary *item) {
    if (list->count == list->cap) {
        size_t next_cap = list->cap == 0u ? 16u : list->cap * 2u;
        FileNotary *next = (FileNotary *)realloc(list->items, next_cap * sizeof(FileNotary));
        if (!next) return -1;
        list->items = next;
        list->cap = next_cap;
    }
    list->items[list->count++] = *item;
    return 0;
}

static void notary_list_free(NotaryList *list) {
    size_t i;
    for (i = 0u; i < list->count; ++i) {
        free(list->items[i].path);
    }
    free(list->items);
    list->items = NULL;
    list->count = 0u;
    list->cap = 0u;
}

static int cmp_notary_path(const void *a, const void *b) {
    const FileNotary *fa = (const FileNotary *)a;
    const FileNotary *fb = (const FileNotary *)b;
    return strcmp(fa->path, fb->path);
}

static char *dup_str(const char *s) {
    size_t n = strlen(s) + 1u;
    char *p = (char *)malloc(n);
    if (p) memcpy(p, s, n);
    return p;
}

static void compute_mem_digests(const uint8_t *data, size_t len,
                                char sha256_hex[65], char sha1_raw_hex[41],
                                char swhid_out[51]) {
    Sha256Ctx s256;
    Sha1Ctx s1_raw, s1_blob;
    uint8_t d256[32], d1_raw[20], d1_blob[20];
    char header[64];
    int hlen;

    sha256_init(&s256);
    sha256_update(&s256, data, len);
    sha256_final(&s256, d256);
    to_hex(d256, 32u, sha256_hex);

    if (sha1_raw_hex) {
        sha1_init(&s1_raw);
        sha1_update(&s1_raw, data, len);
        sha1_final(&s1_raw, d1_raw);
        to_hex(d1_raw, 20u, sha1_raw_hex);
    }

    /* Software Heritage SWHID v1 content identifier = Git blob SHA-1:
     * SHA-1("blob <decimal_byte_length>\0" || raw_bytes) */
    hlen = snprintf(header, sizeof(header), "blob %llu", (unsigned long long)len);
    sha1_init(&s1_blob);
    sha1_update(&s1_blob, (const uint8_t *)header, (size_t)hlen + 1u); /* includes '\0' */
    sha1_update(&s1_blob, data, len);
    sha1_final(&s1_blob, d1_blob);

    memcpy(swhid_out, "swh:1:cnt:", 10u);
    to_hex(d1_blob, 20u, swhid_out + 10u);
}

static int hash_regular_file(const char *fs_path, const char *display_path, FileNotary *out) {
    struct stat st;
    FILE *fp;
    Sha256Ctx s256;
    Sha1Ctx s1_blob;
    uint8_t buf[IO_CHUNK_BYTES];
    uint8_t d256[32], d1_blob[20];
    char header[64];
    int hlen;
    uint64_t expected_bytes, read_bytes = 0u;

    if (lstat(fs_path, &st) != 0) {
        fprintf(stderr, "error: lstat('%s'): %s\n", fs_path, strerror(errno));
        return -1;
    }
    if (!S_ISREG(st.st_mode)) {
        fprintf(stderr, "error: '%s' is not a regular file\n", fs_path);
        return -1;
    }
    if (st.st_size < 0) {
        fprintf(stderr, "error: negative size on '%s'\n", fs_path);
        return -1;
    }
    expected_bytes = (uint64_t)st.st_size;

    fp = fopen(fs_path, "rb");
    if (!fp) {
        fprintf(stderr, "error: fopen('%s'): %s\n", fs_path, strerror(errno));
        return -1;
    }

    sha256_init(&s256);
    hlen = snprintf(header, sizeof(header), "blob %llu", (unsigned long long)expected_bytes);
    if (hlen < 0 || (size_t)(hlen + 1) >= sizeof(header)) {
        fclose(fp);
        return -1;
    }
    sha1_init(&s1_blob);
    sha1_update(&s1_blob, (const uint8_t *)header, (size_t)hlen + 1u);

    for (;;) {
        size_t n = fread(buf, 1u, sizeof(buf), fp);
        if (n > 0u) {
            sha256_update(&s256, buf, n);
            sha1_update(&s1_blob, buf, n);
            read_bytes += (uint64_t)n;
        }
        if (n < sizeof(buf)) {
            if (ferror(fp)) {
                fprintf(stderr, "error: read('%s'): %s\n", fs_path, strerror(errno));
                fclose(fp);
                return -1;
            }
            break;
        }
    }
    fclose(fp);

    if (read_bytes != expected_bytes) {
        fprintf(stderr, "error: size changed while reading '%s' (%llu != %llu)\n",
                fs_path, (unsigned long long)read_bytes, (unsigned long long)expected_bytes);
        return -1;
    }

    sha256_final(&s256, d256);
    sha1_final(&s1_blob, d1_blob);

    out->path = dup_str(display_path);
    if (!out->path) return -1;
    out->bytes = read_bytes;
    to_hex(d256, 32u, out->sha256_hex);
    memcpy(out->swhid, "swh:1:cnt:", 10u);
    to_hex(d1_blob, 20u, out->swhid + 10u);
    return 0;
}

static int walk_directory(const char *root_fs, const char *rel_prefix, NotaryList *list) {
    DIR *dir = opendir(root_fs);
    struct dirent *ent;

    if (!dir) {
        fprintf(stderr, "error: opendir('%s'): %s\n", root_fs, strerror(errno));
        return -1;
    }

    while ((ent = readdir(dir)) != NULL) {
        size_t fs_len, rel_len;
        char *child_fs, *child_rel;
        struct stat st;

        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
            continue;
        }
        if (strcmp(ent->d_name, ".git") == 0) {
            continue;
        }

        fs_len = strlen(root_fs) + 1u + strlen(ent->d_name) + 1u;
        child_fs = (char *)malloc(fs_len);
        if (!child_fs) { closedir(dir); return -1; }
        snprintf(child_fs, fs_len, "%s/%s", root_fs, ent->d_name);

        if (rel_prefix && rel_prefix[0] != '\0') {
            rel_len = strlen(rel_prefix) + 1u + strlen(ent->d_name) + 1u;
            child_rel = (char *)malloc(rel_len);
            if (!child_rel) { free(child_fs); closedir(dir); return -1; }
            snprintf(child_rel, rel_len, "%s/%s", rel_prefix, ent->d_name);
        } else {
            child_rel = dup_str(ent->d_name);
            if (!child_rel) { free(child_fs); closedir(dir); return -1; }
        }

        if (lstat(child_fs, &st) != 0) {
            fprintf(stderr, "error: lstat('%s'): %s\n", child_fs, strerror(errno));
            free(child_fs);
            free(child_rel);
            closedir(dir);
            return -1;
        }

        if (S_ISDIR(st.st_mode)) {
            int rc = walk_directory(child_fs, child_rel, list);
            free(child_fs);
            free(child_rel);
            if (rc != 0) { closedir(dir); return -1; }
        } else if (S_ISREG(st.st_mode)) {
            FileNotary item;
            int rc = hash_regular_file(child_fs, child_rel, &item);
            free(child_fs);
            free(child_rel);
            if (rc != 0 || notary_list_push(list, &item) != 0) {
                if (rc == 0) free(item.path);
                closedir(dir);
                return -1;
            }
        } else {
            /* Skip symlinks / special files safely without traversing outside. */
            free(child_fs);
            free(child_rel);
        }
    }

    closedir(dir);
    return 0;
}

/* ==================== Self-Test Suite ==================== */

static int run_self_test(void) {
    typedef struct {
        const char *label;
        const char *input;
        const char *exp_sha256;
        const char *exp_sha1;
        const char *exp_swhid;
    } TestVec;

    static const TestVec VECTORS[] = {
        {
            "empty",
            "",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            "da39a3ee5e6b4b0d3255bfef95601890afd80709",
            "swh:1:cnt:e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"
        },
        {
            "hello_lf",
            "hello\n",
            "5891b5b522d5df086d0ff0b110fbd9d21bb4fc7163af34d08286a2e846f6be03",
            "f572d396fae9206628714fb2ce00f72e94f2258f",
            "swh:1:cnt:ce013625030ba8dba906f756967f9e9ca394464a"
        },
        {
            "nist_abc",
            "abc",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            "a9993e364706816aba3e25717850c26c9cd0d89d",
            "swh:1:cnt:f2ba8f84ab5c1bce84a7b441cb1959cfc7093b7f"
        },
        {
            "nist_448bit",
            "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
            "swh:1:cnt:199f24ed041a6af4d09fa175444712eb1849af8d"
        }
    };

    size_t i;
    int failed = 0;

    /* Also test multi-block chunked streaming (1,000,000 'a' bytes, FIPS 180-4) */
    for (i = 0u; i < sizeof(VECTORS) / sizeof(VECTORS[0]); ++i) {
        char got_sha256[65], got_sha1[41], got_swhid[51];
        compute_mem_digests((const uint8_t *)VECTORS[i].input, strlen(VECTORS[i].input),
                            got_sha256, got_sha1, got_swhid);
        if (strcmp(got_sha256, VECTORS[i].exp_sha256) != 0) {
            fprintf(stderr, "FAIL [%s] sha256: got %s expected %s\n",
                    VECTORS[i].label, got_sha256, VECTORS[i].exp_sha256);
            failed = 1;
        }
        if (strcmp(got_sha1, VECTORS[i].exp_sha1) != 0) {
            fprintf(stderr, "FAIL [%s] sha1: got %s expected %s\n",
                    VECTORS[i].label, got_sha1, VECTORS[i].exp_sha1);
            failed = 1;
        }
        if (strcmp(got_swhid, VECTORS[i].exp_swhid) != 0) {
            fprintf(stderr, "FAIL [%s] swhid: got %s expected %s\n",
                    VECTORS[i].label, got_swhid, VECTORS[i].exp_swhid);
            failed = 1;
        }
    }

    /* Streaming 1,000,000 x 'a' FIPS 180-4 long message test vector */
    {
        Sha256Ctx s256;
        Sha1Ctx s1;
        uint8_t chunk[1000];
        uint8_t d256[32], d1[20];
        char h256[65], h1[41];
        unsigned k;

        memset(chunk, 'a', sizeof(chunk));
        sha256_init(&s256);
        sha1_init(&s1);
        for (k = 0u; k < 1000u; ++k) {
            sha256_update(&s256, chunk, sizeof(chunk));
            sha1_update(&s1, chunk, sizeof(chunk));
        }
        sha256_final(&s256, d256);
        sha1_final(&s1, d1);
        to_hex(d256, 32u, h256);
        to_hex(d1, 20u, h1);

        if (strcmp(h256, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0") != 0) {
            fprintf(stderr, "FAIL [nist_1M_a] sha256: got %s\n", h256);
            failed = 1;
        }
        if (strcmp(h1, "34aa973cd4c4daa4f61eeb2bdbad27316534016f") != 0) {
            fprintf(stderr, "FAIL [nist_1M_a] sha1: got %s\n", h1);
            failed = 1;
        }
    }

    if (failed) return 1;
    printf("{\"self_test\":\"PASS\",\"vectors\":5,\"swhid_hello_lf\":\"swh:1:cnt:ce013625030ba8dba906f756967f9e9ca394464a\"}\n");
    return 0;
}

/* ==================== Deterministic JSON Output ==================== */

static void compute_manifest_sha256(const NotaryList *list, char out_hex[65]) {
    Sha256Ctx ctx;
    uint8_t dig[32];
    size_t i;

    sha256_init(&ctx);
    for (i = 0u; i < list->count; ++i) {
        sha256_update(&ctx, (const uint8_t *)list->items[i].sha256_hex, 64u);
        sha256_update(&ctx, (const uint8_t *)"  ", 2u);
        sha256_update(&ctx, (const uint8_t *)list->items[i].path, strlen(list->items[i].path));
        sha256_update(&ctx, (const uint8_t *)"\n", 1u);
    }
    sha256_final(&ctx, dig);
    to_hex(dig, 32u, out_hex);
}

static void emit_notary_commands(FILE *out, const char *repo_url, const char *sums_file) {
    char swh_cmd[1024];
    char ots_cmd[512];
    snprintf(swh_cmd, sizeof(swh_cmd),
             "curl -X POST https://archive.softwareheritage.org/api/1/origin/save/git/url/%s/",
             repo_url);
    snprintf(ots_cmd, sizeof(ots_cmd), "ots stamp %s", sums_file);

    fputs("  \"post_push_notary\": {\n", out);
    fputs("    \"software_heritage_save_cmd\": ", out);
    print_json_string(out, swh_cmd);
    fputs(",\n", out);
    fputs("    \"opentimestamps_cmd\": ", out);
    print_json_string(out, ots_cmd);
    fputs("\n  }\n", out);
}

static void usage(FILE *out, const char *prog) {
    fprintf(out,
            "Usage:\n"
            "  %s --self-test\n"
            "  %s [--repo URL] [--sums FILE] <file_or_dir> [...]\n",
            prog, prog);
}

int main(int argc, char **argv) {
    const char *repo_url = DEFAULT_REPO_URL;
    const char *sums_file = DEFAULT_SUMS_FILE;
    int i, arg_start = 1;
    int self_test = 0;
    NotaryList list;
    char manifest_sha256[65];
    uint64_t total_bytes = 0u;
    int single_file_mode = 0;

    memset(&list, 0, sizeof(list));

    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--self-test") == 0) {
            self_test = 1;
            arg_start = i + 1;
        } else if (strcmp(argv[i], "--repo") == 0 && i + 1 < argc) {
            repo_url = argv[++i];
            arg_start = i + 1;
        } else if (strcmp(argv[i], "--sums") == 0 && i + 1 < argc) {
            sums_file = argv[++i];
            arg_start = i + 1;
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            usage(stdout, argv[0]);
            return 0;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "error: unknown option '%s'\n", argv[i]);
            usage(stderr, argv[0]);
            return 2;
        } else {
            arg_start = i;
            break;
        }
    }

    if (self_test) {
        return run_self_test();
    }

    if (arg_start >= argc) {
        usage(stderr, argv[0]);
        return 2;
    }

    if (argc - arg_start == 1) {
        struct stat st;
        if (lstat(argv[arg_start], &st) == 0 && S_ISREG(st.st_mode)) {
            single_file_mode = 1;
        }
    }

    for (i = arg_start; i < argc; ++i) {
        struct stat st;
        if (lstat(argv[i], &st) != 0) {
            fprintf(stderr, "error: lstat('%s'): %s\n", argv[i], strerror(errno));
            notary_list_free(&list);
            return 1;
        }
        if (S_ISREG(st.st_mode)) {
            FileNotary item;
            if (hash_regular_file(argv[i], argv[i], &item) != 0 ||
                notary_list_push(&list, &item) != 0) {
                notary_list_free(&list);
                return 1;
            }
        } else if (S_ISDIR(st.st_mode)) {
            const char *prefix = (argc - arg_start > 1) ? argv[i] : "";
            if (walk_directory(argv[i], prefix, &list) != 0) {
                notary_list_free(&list);
                return 1;
            }
        } else {
            fprintf(stderr, "error: '%s' is neither a regular file nor a directory\n", argv[i]);
            notary_list_free(&list);
            return 1;
        }
    }

    if (list.count > 1u) {
        qsort(list.items, list.count, sizeof(FileNotary), cmp_notary_path);
    }

    for (size_t k = 0u; k < list.count; ++k) {
        total_bytes += list.items[k].bytes;
    }
    compute_manifest_sha256(&list, manifest_sha256);

    if (single_file_mode && list.count == 1u) {
        const FileNotary *f = &list.items[0];
        fputs("{\n", stdout);
        fputs("  \"schema\": \"copull-priority-swhid/1\",\n", stdout);
        fputs("  \"path\": ", stdout);
        print_json_string(stdout, f->path);
        fputs(",\n", stdout);
        fprintf(stdout, "  \"bytes\": %llu,\n", (unsigned long long)f->bytes);
        fprintf(stdout, "  \"sha256\": \"%s\",\n", f->sha256_hex);
        fprintf(stdout, "  \"swhid\": \"%s\",\n", f->swhid);
        emit_notary_commands(stdout, repo_url, sums_file);
        fputs("}\n", stdout);
    } else {
        fputs("{\n", stdout);
        fputs("  \"schema\": \"copull-priority-swhid/1\",\n", stdout);
        fprintf(stdout, "  \"file_count\": %llu,\n", (unsigned long long)list.count);
        fprintf(stdout, "  \"total_bytes\": %llu,\n", (unsigned long long)total_bytes);
        fprintf(stdout, "  \"manifest_sha256\": \"%s\",\n", manifest_sha256);
        fputs("  \"files\": [\n", stdout);
        for (size_t k = 0u; k < list.count; ++k) {
            const FileNotary *f = &list.items[k];
            fputs("    {\n", stdout);
            fputs("      \"path\": ", stdout);
            print_json_string(stdout, f->path);
            fputs(",\n", stdout);
            fprintf(stdout, "      \"bytes\": %llu,\n", (unsigned long long)f->bytes);
            fprintf(stdout, "      \"sha256\": \"%s\",\n", f->sha256_hex);
            fprintf(stdout, "      \"swhid\": \"%s\"\n", f->swhid);
            fprintf(stdout, "    }%s\n", (k + 1u < list.count) ? "," : "");
        }
        fputs("  ],\n", stdout);
        emit_notary_commands(stdout, repo_url, sums_file);
        fputs("}\n", stdout);
    }

    notary_list_free(&list);
    return 0;
}
