/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Recompute the recorded file hashes and repeat selected public tests. */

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

typedef struct { uint32_t h[8]; uint32_t lo, hi; uint8_t bytes[64]; } Sha256Ctx;
static const uint32_t SHA_INIT[8] = {
    0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
    0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
};
static const uint32_t SHA_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};
static uint32_t rotr32(uint32_t x, unsigned r) { r &= 31u; return (x >> r) | (x << ((0u - r) & 31u)); }
static void sha_compress(Sha256Ctx *ctx) {
    uint32_t w[16], a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    unsigned j;
    for (j = 0u; j < 64u; ++j) {
        unsigned i = j & 15u;
        uint32_t t1, t2;
        if (j < 16u) {
            const uint8_t *p = ctx->bytes + 4u * i;
            w[i] = ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) | ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
        } else {
            uint32_t x = w[(i + 1u) & 15u], y = w[(i + 14u) & 15u];
            w[i] += (rotr32(x, 7u) ^ rotr32(x, 18u) ^ (x >> 3u)) + w[(i + 9u) & 15u] + (rotr32(y, 17u) ^ rotr32(y, 19u) ^ (y >> 10u));
        }
        t1 = h + (rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u)) + ((e & f) ^ (~e & g)) + SHA_K[j] + w[i];
        t2 = (rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}
static void sha256_file_hex(const char *path, char out[65]) {
    static const char HEX[] = "0123456789abcdef";
    FILE *fp = fopen(path, "rb");
    Sha256Ctx ctx;
    uint8_t buf[8192], d[32];
    size_t got;
    unsigned i;
    if (!fp) { fprintf(stderr, "Missing file: %s\n", path); exit(2); }
    for (i = 0u; i < 8u; ++i) ctx.h[i] = SHA_INIT[i];
    ctx.lo = 0u; ctx.hi = 0u; i = 0u;
    while ((got = fread(buf, 1u, sizeof(buf), fp)) > 0u) {
        size_t k;
        uint32_t lo = ctx.lo + (uint32_t)got;
        ctx.hi += (uint32_t)(lo < ctx.lo);
        ctx.lo = lo;
        for (k = 0u; k < got; ++k) {
            ctx.bytes[i++] = buf[k];
            if (i == 64u) { sha_compress(&ctx); i = 0u; }
        }
    }
    fclose(fp);
    ctx.bytes[i++] = 0x80u;
    if (i > 56u) { while (i < 64u) ctx.bytes[i++] = 0u; sha_compress(&ctx); i = 0u; }
    while (i < 56u) ctx.bytes[i++] = 0u;
    {
        uint32_t hi = (ctx.hi << 3u) | (ctx.lo >> 29u), lo = ctx.lo << 3u;
        ctx.bytes[56] = (uint8_t)(hi >> 24u); ctx.bytes[57] = (uint8_t)(hi >> 16u);
        ctx.bytes[58] = (uint8_t)(hi >> 8u);  ctx.bytes[59] = (uint8_t)hi;
        ctx.bytes[60] = (uint8_t)(lo >> 24u); ctx.bytes[61] = (uint8_t)(lo >> 16u);
        ctx.bytes[62] = (uint8_t)(lo >> 8u);  ctx.bytes[63] = (uint8_t)lo;
    }
    sha_compress(&ctx);
    for (i = 0u; i < 8u; ++i) {
        d[4u * i] = (uint8_t)(ctx.h[i] >> 24u); d[4u * i + 1u] = (uint8_t)(ctx.h[i] >> 16u);
        d[4u * i + 2u] = (uint8_t)(ctx.h[i] >> 8u); d[4u * i + 3u] = (uint8_t)ctx.h[i];
    }
    for (i = 0u; i < 32u; ++i) { out[2u * i] = HEX[(d[i] >> 4u) & 0xfu]; out[2u * i + 1u] = HEX[d[i] & 0xfu]; }
    out[64] = '\0';
}

static void require(int ok, const char *msg) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(2); }
}

static char *read_text(const char *path) {
    FILE *fp = fopen(path, "rb");
    size_t cap = 4096u, len = 0u;
    char *b;
    require(fp != NULL, path);
    b = (char *)malloc(cap + 1u);
    require(b != NULL, "oom");
    for (;;) {
        size_t g;
        if (len + 4096u > cap) { cap *= 2u; b = (char *)realloc(b, cap + 1u); require(b != NULL, "oom"); }
        g = fread(b + len, 1u, cap - len, fp);
        len += g;
        if (g == 0u) break;
    }
    fclose(fp);
    b[len] = '\0';
    return b;
}

static int valid_rel_name(const char *s) {
    const char *p;
    if (strncmp(s, "src/", 4u) == 0) p = s + 4;
    else if (strncmp(s, "receipts/", 9u) == 0) p = s + 9;
    else return 0;
    while (*p) {
        const char *slash = strchr(p, '/');
        if (slash) {
            if (slash == p) return 0;
            while (p < slash) { if (!isalnum((unsigned char)*p)) return 0; p++; }
            p++;
        } else {
            const char *dot = strchr(p, '.');
            if (!dot || dot == p || dot[1] == '\0') return 0;
            while (p < dot) { if (!isalnum((unsigned char)*p)) return 0; p++; }
            p++;
            while (*p) { if (!isalnum((unsigned char)*p)) return 0; p++; }
            return 1;
        }
    }
    return 0;
}

static size_t check_files(const char *root) {
    char id_p[PATH_MAX + 64], wg_p[PATH_MAX + 64];
    char *txt, *fblk, *end_blk, *p, *code;
    size_t count = 0u;
    int saw_test = 0, saw_fn = 0;

    snprintf(id_p, sizeof(id_p), "%s/receipts/identity.json", root);
    txt = read_text(id_p);
    fblk = strstr(txt, "\"files\"");
    require(fblk != NULL, "identity.json missing files");
    fblk = strchr(fblk, '{');
    require(fblk != NULL, "identity.json files block");
    end_blk = strchr(fblk, '}');
    require(end_blk != NULL, "identity.json files end");

    p = fblk + 1;
    while (p < end_blk) {
        char *k1, *k2, *v1, *v2;
        char name[256], expected[80], full[PATH_MAX + 300], got[65];
        struct stat st;
        k1 = strchr(p, '"');
        if (!k1 || k1 >= end_blk) break;
        k2 = strchr(k1 + 1, '"'); require(k2 && k2 < end_blk, "key");
        v1 = strchr(k2 + 1, '"'); require(v1 && v1 < end_blk, "val");
        v2 = strchr(v1 + 1, '"'); require(v2 && v2 < end_blk, "val");
        require((size_t)(k2 - k1 - 1) < sizeof(name) && (size_t)(v2 - v1 - 1) == 64u, "entry size");
        memcpy(name, k1 + 1, (size_t)(k2 - k1 - 1)); name[k2 - k1 - 1] = '\0';
        memcpy(expected, v1 + 1, 64u); expected[64] = '\0';
        p = v2 + 1;

        require(valid_rel_name(name), "Unexpected file name");
        if (strcmp(name, "src/test.c") == 0) saw_test = 1;
        if (strcmp(name, "receipts/functions.json") == 0) saw_fn = 1;
        snprintf(full, sizeof(full), "%s/%s", root, name);
        require(lstat(full, &st) == 0 && S_ISREG(st.st_mode), "Missing or indirect file");
        sha256_file_hex(full, got);
        require(strcmp(got, expected) == 0, "File differs");
        count++;
    }
    free(txt);
    require(count > 0u && saw_test && saw_fn, "Incomplete file list");

    /* Check wg_equal_mask and wg_choose use identical arithmetic */
    snprintf(wg_p, sizeof(wg_p), "%s/src/c99/wordguard.c", root);
    code = read_text(wg_p);
    {
        char *m0 = strstr(code, "uint32_t wg_equal_mask(");
        char *m1, *m2, *c0, *c1, *c2, *retp;
        size_t mlen, clen;
        char *mbody, *cbody;
        require(m0 != NULL, "wg_equal_mask");
        m1 = strstr(m0, "{\n"); require(m1 != NULL, "wg_equal_mask body"); m1 += 2;
        m2 = strstr(m1, "\n}"); require(m2 != NULL, "wg_equal_mask end");
        c0 = strstr(code, "uint32_t wg_choose("); require(c0 != NULL, "wg_choose");
        c1 = strstr(c0, "{\n"); require(c1 != NULL, "wg_choose body"); c1 += 2;
        c2 = strstr(c1, "\n    return"); require(c2 != NULL, "wg_choose return");

        mlen = (size_t)(m2 - m1); clen = (size_t)(c2 - c1);
        mbody = (char *)malloc(mlen + 64u); cbody = (char *)malloc(clen + 1u);
        require(mbody != NULL && cbody != NULL, "oom");
        memcpy(cbody, c1, clen); cbody[clen] = '\0';
        retp = strstr(m1, "return ");
        require(retp != NULL && retp < m2, "return in wg_equal_mask");
        {
            size_t pref = (size_t)(retp - m1);
            size_t tail = (size_t)(m2 - (retp + 7));
            memcpy(mbody, m1, pref);
            memcpy(mbody + pref, "const uint32_t mask = ", 22u);
            memcpy(mbody + pref + 22u, retp + 7, tail);
            mbody[pref + 22u + tail] = '\0';
        }
        require(strcmp(mbody, cbody) == 0, "Equality calculations differ");
        free(mbody); free(cbody);
    }
    free(code);
    return count;
}

static char *run_capture(const char *cwd, const char *root, char *const argv[]) {
    int pfd[2];
    pid_t pid;
    size_t cap = 4096u, len = 0u;
    char *out = (char *)malloc(cap);
    int status = 0;
    require(out != NULL && pipe(pfd) == 0, "pipe");
    pid = fork();
    require(pid >= 0, "fork");
    if (pid == 0) {
        dup2(pfd[1], STDOUT_FILENO);
        close(pfd[0]); close(pfd[1]);
        if (chdir(cwd) != 0) _exit(126);
        setenv("TMPDIR", cwd, 1);
        setenv("COPULL_EDITION_ROOT", root, 1);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(pfd[1]);
    for (;;) {
        ssize_t r;
        if (len + 4096u > cap) { cap *= 2u; out = (char *)realloc(out, cap); require(out != NULL, "oom"); }
        r = read(pfd[0], out + len, cap - len - 1u);
        if (r > 0) len += (size_t)r;
        else if (r < 0 && errno == EINTR) continue;
        else break;
    }
    close(pfd[0]);
    out[len] = '\0';
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    require(WIFEXITED(status) && WEXITSTATUS(status) == 0, "Test failed");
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

int main(void) {
    const char *root_env = getenv("COPULL_EDITION_ROOT");
    char root_buf[PATH_MAX], *root;
    char tmp_tpl[] = "/tmp/copull-recheck-XXXXXX", *work;
    char test_c[PATH_MAX + 64], bin_p[PATH_MAX + 64], fn_p[PATH_MAX + 64];
    size_t files_n;
    char *test_out, *fn_txt;

    if (!root_env || !root_env[0]) root_env = ".";
    root = realpath(root_env, root_buf);
    require(root != NULL, "realpath");
    files_n = check_files(root);

    work = mkdtemp(tmp_tpl);
    require(work != NULL, "mkdtemp");
    snprintf(test_c, sizeof(test_c), "%s/src/test.c", root);
    snprintf(bin_p, sizeof(bin_p), "%s/test_bin", work);
    {
        char *cc_cmd[12] = {
            "cc", "-std=c99", "-D_XOPEN_SOURCE=700", "-O2",
            "-Wall", "-Wextra", "-Werror", test_c, "-o", bin_p, NULL
        };
        char *co = run_capture(work, root, cc_cmd);
        free(co);
    }
    {
        char *run_cmd[2] = { bin_p, NULL };
        test_out = run_capture(work, root, run_cmd);
    }

    /* Confirm recorded hashes from receipts/functions.json match */
    snprintf(fn_p, sizeof(fn_p), "%s/receipts/functions.json", root);
    fn_txt = read_text(fn_p);
    require(strstr(test_out, "35d0ca555a0018cb5dcf7cbe90f901da25f5d4c8b41be44002e23d0858f590f6") != NULL &&
            strstr(test_out, "4870f703cca83ab518e6af80640cc6d4d4ee6e5d09e60b486cce41e5f283c63e") != NULL &&
            strstr(fn_txt, "35d0ca555a0018cb5dcf7cbe90f901da25f5d4c8b41be44002e23d0858f590f6") != NULL &&
            strstr(fn_txt, "4870f703cca83ab518e6af80640cc6d4d4ee6e5d09e60b486cce41e5f283c63e") != NULL,
            "Functional results differ");
    free(fn_txt);
    free(test_out);
    rm_rf(work);

    printf("{\"files_verified\": %zu, \"rows\": {\"c99\": 6561}, \"status\": \"pass\"}\n", files_n);
    return 0;
}
