/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Recognize the tested x86-64 zero-store patterns with GNU objdump. */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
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

static char *exec_capture(const char *cwd, const char *label, char *const argv[]) {
    int pfd[2];
    pid_t pid;
    size_t cap = 4096u, len = 0u;
    char *out = (char *)malloc(cap);
    int status = 0;
    char op[PATH_MAX + 64];
    FILE *fp;
    require(out != NULL && pipe(pfd) == 0, "pipe");
    pid = fork();
    require(pid >= 0, "fork");
    if (pid == 0) {
        dup2(pfd[1], STDOUT_FILENO);
        close(pfd[0]); close(pfd[1]);
        if (chdir(cwd) != 0) _exit(126);
        setenv("LC_ALL", "C", 1);
        setenv("TMPDIR", cwd, 1);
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
    require(WIFEXITED(status) && WEXITSTATUS(status) == 0, label);
    snprintf(op, sizeof(op), "%s/%s.out", cwd, label);
    fp = fopen(op, "wb");
    require(fp != NULL, op);
    if (len > 0u) fwrite(out, 1u, len, fp);
    fclose(fp);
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

static int cmp_int(const void *a, const void *b) {
    int ia = *(const int *)a, ib = *(const int *)b;
    return (ia > ib) - (ia < ib);
}

static void volatile_test(const char *root, const char *work, const char *lang,
                          const char *compiler, const char *opt, int first_entry) {
    char folder[PATH_MAX + 64], src_p[PATH_MAX + 96], inc_p[PATH_MAX + 64];
    char obj_p[PATH_MAX + 96], dis_p[PATH_MAX + 96];
    char opt_flag[16];
    const char *fname = (strcmp(lang, "c99") == 0) ? "check.c" : "check.cpp";
    FILE *fp;
    char *asm_txt, *body, *end_b, *p;
    int offsets[16], n_off = 0, sorted[16];
    char obj_sha[65], src_sha[65], dis_sha[65];

    snprintf(folder, sizeof(folder), "%s/%s%s", work, lang, opt);
    require(mkdir(folder, 0700) == 0, "mkdir");
    snprintf(src_p, sizeof(src_p), "%s/%s", folder, fname);
    fp = fopen(src_p, "wb");
    require(fp != NULL, src_p);
    if (strcmp(lang, "c99") == 0) {
        fputs("#include \"wordguard.c\"\nvoid local_wipe(void) {\n    uint32_t data[4];\n    wg_wipe(data, 4);\n}\n", fp);
    } else {
        fputs("#include \"wordguard.hpp\"\nextern \"C\" void local_wipe() {\n    uint32_t data[4];\n    wordguard::wipe(data, 4);\n}\n", fp);
    }
    fclose(fp);

    snprintf(opt_flag, sizeof(opt_flag), "-%s", opt);
    snprintf(inc_p, sizeof(inc_p), "%s/src/%s", root, lang);
    {
        char *cmd[24];
        int n = 0;
        char *co;
        cmd[n++] = (char *)compiler;
        cmd[n++] = opt_flag;
        if (strcmp(lang, "c99") == 0) {
            cmd[n++] = "-std=c99";
        } else {
            cmd[n++] = "-std=c++20";
            cmd[n++] = "-fno-rtti";
            cmd[n++] = "-fno-exceptions";
        }
        cmd[n++] = "-Wall"; cmd[n++] = "-Wextra"; cmd[n++] = "-Werror"; cmd[n++] = "-pedantic-errors";
        cmd[n++] = "-ffreestanding"; cmd[n++] = "-fno-builtin"; cmd[n++] = "-fno-stack-protector";
        cmd[n++] = "-ffunction-sections"; cmd[n++] = "-fno-asynchronous-unwind-tables"; cmd[n++] = "-mno-red-zone";
        cmd[n++] = "-I"; cmd[n++] = inc_p;
        cmd[n++] = "-c"; cmd[n++] = (char *)fname;
        cmd[n++] = "-o"; cmd[n++] = "check.o";
        cmd[n] = NULL;
        co = exec_capture(folder, "build", cmd);
        free(co);
    }

    {
        char *od_cmd[6] = { "objdump", "-drw", "-M", "intel", "check.o", NULL };
        asm_txt = exec_capture(folder, "check", od_cmd);
    }
    require(strstr(asm_txt, "elf64-x86-64") != NULL, "Expected x86-64 ELF");
    body = strstr(asm_txt, "<local_wipe>:");
    require(body != NULL, "Missing local_wipe");
    end_b = strstr(body, "\n\n");
    if (!end_b) end_b = body + strlen(body);

    p = body;
    while (p < end_b) {
        char *hit = strstr(p, "DWORD PTR [rsp");
        if (!hit || hit >= end_b) break;
        p = hit + 14;
        {
            int off = 0;
            if (*p == '+') {
                require(p[1] == '0' && p[2] == 'x', "hex offset");
                off = (int)strtol(p + 3, &p, 16);
            }
            if (strncmp(p, "],0x0", 5u) == 0 && n_off < 16) {
                offsets[n_off++] = off;
            }
        }
    }
    free(asm_txt);
    require(n_off == 4, "Expected four direct zero stores to a local array");
    memcpy(sorted, offsets, 4u * sizeof(int));
    qsort(sorted, 4u, sizeof(int), cmp_int);
    require(sorted[0] == 0 && sorted[1] == 4 && sorted[2] == 8 && sorted[3] == 12,
            "Expected offsets 0, 4, 8, 12");

    snprintf(obj_p, sizeof(obj_p), "%s/check.o", folder);
    snprintf(dis_p, sizeof(dis_p), "%s/check.out", folder);
    sha256_file_hex(obj_p, obj_sha);
    sha256_file_hex(src_p, src_sha);
    sha256_file_hex(dis_p, dis_sha);

    printf("%s\"%s%s\": {\"disassembly_sha256\": \"%s\", \"object_sha256\": \"%s\", \"source_sha256\": \"%s\", \"stack_offsets_bytes\": [%d, %d, %d, %d]}",
           first_entry ? "" : ", ", lang, opt, dis_sha, obj_sha, src_sha,
           offsets[0], offsets[1], offsets[2], offsets[3]);
}

int main(int argc, char **argv) {
    const char *root = getenv("COPULL_EDITION_ROOT");
    const char *cc = "gcc";
    const char *cxx = "g++";
    char tmp_tpl[] = "/tmp/copull-stores-XXXXXX", *work;
    int i;

    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--cc") == 0 && i + 1 < argc) cc = argv[++i];
        else if (strcmp(argv[i], "--cxx") == 0 && i + 1 < argc) cxx = argv[++i];
        else { fprintf(stderr, "Usage: stores [--cc GCC] [--cxx GXX]\n"); return 2; }
    }
    if (!root || !root[0]) root = ".";
    work = mkdtemp(tmp_tpl);
    require(work != NULL, "mkdtemp");

    printf("{\"builds\": 4, \"results\": {");
    volatile_test(root, work, "c99", cc, "O2", 1);
    volatile_test(root, work, "c99", cc, "O3", 0);
    volatile_test(root, work, "cpp20", cxx, "O2", 0);
    volatile_test(root, work, "cpp20", cxx, "O3", 0);
    printf("}, \"status\": \"pass\"}\n");

    rm_rf(work);
    return 0;
}
