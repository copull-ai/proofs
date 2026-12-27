/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Build the freestanding SHA-256 WebAssembly module from C99 sources. */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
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
static uint32_t rotr32(uint32_t x, unsigned r) { return (x >> r) | (x << (32u - r)); }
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
static void sha256_hex(const uint8_t *data, size_t n, char out[65]) {
    static const char HEX[] = "0123456789abcdef";
    Sha256Ctx ctx;
    uint8_t d[32];
    unsigned i;
    for (i = 0u; i < 8u; ++i) ctx.h[i] = SHA_INIT[i];
    ctx.lo = 0u; ctx.hi = 0u; i = 0u;
    while (n--) {
        uint32_t lo = ctx.lo + 1u;
        ctx.hi += (uint32_t)(lo < ctx.lo);
        ctx.lo = lo;
        ctx.bytes[i++] = *data++;
        if (i == 64u) { sha_compress(&ctx); i = 0u; }
    }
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

static int run_cmd(char *const argv[]) {
    pid_t pid = fork();
    int status = 0;
    if (pid < 0) return -1;
    if (pid == 0) { execvp(argv[0], argv); _exit(127); }
    while (waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
    return (WIFEXITED(status) && WEXITSTATUS(status) == 0) ? 0 : -1;
}

static void write_str(const char *path, const char *s) {
    FILE *fp = fopen(path, "wb");
    if (!fp) { perror(path); exit(1); }
    fputs(s, fp);
    fclose(fp);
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
    const char *out_path = NULL;
    const char *clang = "clang";
    const char *linker = "wasm-ld";
    const char *root = getenv("COPULL_EDITION_ROOT");
    char tmp_tpl[] = "/tmp/copull-sha-wasm-XXXXXX", *work;
    char inc_c99[PATH_MAX + 64], p_hdr[PATH_MAX + 64];
    char src0[PATH_MAX + 64], src1[PATH_MAX + 64], obj0[PATH_MAX + 64], obj1[PATH_MAX + 64];
    char mod_p[PATH_MAX + 64];
    int i, fd;
    FILE *fp;
    uint8_t *buf;
    long fsz;
    char hex[65];
    const char *bname;

    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--clang") == 0 && i + 1 < argc) clang = argv[++i];
        else if (strcmp(argv[i], "--linker") == 0 && i + 1 < argc) linker = argv[++i];
        else if (argv[i][0] != '-' && !out_path) out_path = argv[i];
        else { fprintf(stderr, "Usage: build [--clang CLANG] [--linker WASM_LD] OUT.wasm\n"); return 2; }
    }
    if (!out_path) { fprintf(stderr, "Usage: build [--clang CLANG] [--linker WASM_LD] OUT.wasm\n"); return 2; }
    if (!root || !root[0]) root = ".";

    work = mkdtemp(tmp_tpl);
    if (!work) { perror("mkdtemp"); return 1; }

    snprintf(p_hdr, sizeof(p_hdr), "%s/stddef.h", work);
    write_str(p_hdr, "typedef __SIZE_TYPE__ size_t;\n#define NULL ((void *)0)\n");
    snprintf(p_hdr, sizeof(p_hdr), "%s/stdint.h", work);
    write_str(p_hdr, "typedef __UINT8_TYPE__ uint8_t;\ntypedef __UINT32_TYPE__ uint32_t;\n#define SIZE_MAX __SIZE_MAX__\n");
    snprintf(p_hdr, sizeof(p_hdr), "%s/limits.h", work);
    write_str(p_hdr, "#define CHAR_BIT __CHAR_BIT__\n#define UINT_MAX (2u * __INT_MAX__ + 1u)\n");

    snprintf(inc_c99, sizeof(inc_c99), "%s/src/c99", root);
    snprintf(src0, sizeof(src0), "%s/src/c99/sha256.c", root);
    snprintf(src1, sizeof(src1), "%s/src/wasm/wasm_bridge.c", root);
    snprintf(obj0, sizeof(obj0), "%s/sha256.o", work);
    snprintf(obj1, sizeof(obj1), "%s/wasm_bridge.o", work);
    snprintf(mod_p, sizeof(mod_p), "%s/module.wasm", work);

    for (i = 0; i < 2; ++i) {
        char *c_argv[20];
        int n = 0;
        c_argv[n++] = (char *)clang;
        c_argv[n++] = "--target=wasm32-unknown-unknown";
        c_argv[n++] = "-std=c99";
        c_argv[n++] = "-O2";
        c_argv[n++] = "-ffreestanding";
        c_argv[n++] = "-fno-builtin";
        c_argv[n++] = "-nostdinc";
        c_argv[n++] = "-I";
        c_argv[n++] = work;
        c_argv[n++] = "-I";
        c_argv[n++] = inc_c99;
        c_argv[n++] = "-Wall";
        c_argv[n++] = "-Wextra";
        c_argv[n++] = "-Werror";
        c_argv[n++] = "-c";
        c_argv[n++] = (i == 0) ? src0 : src1;
        c_argv[n++] = "-o";
        c_argv[n++] = (i == 0) ? obj0 : obj1;
        c_argv[n] = NULL;
        if (run_cmd(c_argv) != 0) { rm_rf(work); return 1; }
    }

    {
        char *l_argv[20];
        int n = 0;
        const char *lb = strrchr(linker, '/');
        lb = lb ? lb + 1 : linker;
        l_argv[n++] = (char *)linker;
        if (strncmp(lb, "wasm-ld", 7u) != 0) { l_argv[n++] = "-flavor"; l_argv[n++] = "wasm"; }
        l_argv[n++] = "--no-entry";
        l_argv[n++] = "--strip-all";
        l_argv[n++] = "--threads=1";
        l_argv[n++] = "--export-memory";
        l_argv[n++] = "--initial-memory=196608";
        l_argv[n++] = "--max-memory=196608";
        l_argv[n++] = "--export=sha_input";
        l_argv[n++] = "--export=sha_init";
        l_argv[n++] = "--export=sha_update";
        l_argv[n++] = "--export=sha_final";
        l_argv[n++] = obj0;
        l_argv[n++] = obj1;
        l_argv[n++] = "-o";
        l_argv[n++] = mod_p;
        l_argv[n] = NULL;
        if (run_cmd(l_argv) != 0) { rm_rf(work); return 1; }
    }

    fp = fopen(mod_p, "rb");
    if (!fp) { rm_rf(work); return 1; }
    fseek(fp, 0, SEEK_END); fsz = ftell(fp); fseek(fp, 0, SEEK_SET);
    if (fsz < 8) { fclose(fp); rm_rf(work); return 1; }
    buf = (uint8_t *)malloc((size_t)fsz);
    if (!buf || fread(buf, 1u, (size_t)fsz, fp) != (size_t)fsz) { free(buf); fclose(fp); rm_rf(work); return 1; }
    fclose(fp);
    if (memcmp(buf, "\0asm\1\0\0\0", 8u) != 0) {
        fprintf(stderr, "Invalid WebAssembly header\n");
        free(buf); rm_rf(work); return 1;
    }

    fd = open(out_path, O_CREAT | O_EXCL | O_WRONLY, 0644);
    if (fd < 0) { perror(out_path); free(buf); rm_rf(work); return 1; }
    if (write(fd, buf, (size_t)fsz) != (ssize_t)fsz) { close(fd); free(buf); rm_rf(work); return 1; }
    close(fd);

    sha256_hex(buf, (size_t)fsz, hex);
    bname = strrchr(out_path, '/');
    printf("%s %s\n", hex, bname ? bname + 1 : out_path);
    free(buf);
    rm_rf(work);
    return 0;
}
