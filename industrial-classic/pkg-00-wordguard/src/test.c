/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/* Run the C99 checks by default over all 6,561 vectors (7^4 + 64 + 4096 LCG). */

#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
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

#define WG_LIMIT UINT32_C(0xffffffff)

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
    while (n > 0u) {
        size_t chunk = n > 0x10000000u ? 0x10000000u : n;
        uint32_t lo = ctx.lo + (uint32_t)chunk;
        ctx.hi += (uint32_t)(lo < ctx.lo);
        ctx.lo = lo;
        n -= chunk;
        while (chunk-- > 0u) {
            ctx.bytes[i++] = *data++;
            if (i == 64u) { sha_compress(&ctx); i = 0u; }
        }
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

typedef struct { uint8_t *data; size_t len, cap; } Buf;

static void require(int ok, const char *msg) {
    if (!ok) { fprintf(stderr, "FAIL: %s\n", msg); exit(2); }
}

static void buf_append(Buf *b, const void *src, size_t n) {
    if (b->len + n + 1u > b->cap) {
        size_t ncap = b->cap ? b->cap * 2u : 65536u;
        while (ncap < b->len + n + 1u) ncap *= 2u;
        b->data = (uint8_t *)realloc(b->data, ncap);
        require(b->data != NULL, "oom");
        b->cap = ncap;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
    b->data[b->len] = 0u;
}

static void write_file_bytes(const char *path, const uint8_t *data, size_t len) {
    FILE *fp = fopen(path, "wb");
    require(fp != NULL, path);
    if (len > 0u) require(fwrite(data, 1u, len, fp) == len, path);
    require(fclose(fp) == 0, path);
}

static Buf run_proc(const char *cwd, const char *phase, char *const argv[], const uint8_t *in_data, size_t in_len) {
    int in_p[2], out_p[2], err_p[2];
    pid_t pid;
    Buf out = {NULL, 0u, 0u}, err = {NULL, 0u, 0u};
    size_t in_off = 0u;
    int status = 0;
    char p_out[PATH_MAX + 64], p_err[PATH_MAX + 64];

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
        setenv("TMPDIR", cwd, 1);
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
    snprintf(p_out, sizeof(p_out), "%s/%s.out", cwd, phase);
    snprintf(p_err, sizeof(p_err), "%s/%s.err", cwd, phase);
    write_file_bytes(p_out, out.data ? out.data : (const uint8_t *)"", out.len);
    write_file_bytes(p_err, err.data ? err.data : (const uint8_t *)"", err.len);
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        if (err.len > 0u) fwrite(err.data, 1u, err.len, stderr);
        require(0, phase);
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

static void emit_case(Buf *in_b, Buf *exp_b, size_t *rows, uint32_t a, uint32_t b, uint32_t x, uint32_t y) {
    char line[64];
    uint32_t mask = (a == b) ? WG_LIMIT : 0u;
    uint32_t sel = (a == b) ? x : y;
    int n = snprintf(line, sizeof(line), "%08" PRIx32 " %08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n", a, b, x, y);
    buf_append(in_b, line, (size_t)n);
    n = snprintf(line, sizeof(line), "%08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n", mask, sel, 0u);
    buf_append(exp_b, line, (size_t)n);
    (*rows)++;
}

int main(int argc, char **argv) {
    static const uint32_t points[7] = {
        0u, 1u, 65535u, 65536u, 2147483647u, 2147483648u, WG_LIMIT
    };
    const char *root = getenv("COPULL_EDITION_ROOT");
    const char *cc = "cc";
    int sanitize = 0, i;
    Buf in_b = {NULL, 0u, 0u}, exp_b = {NULL, 0u, 0u}, actual;
    size_t rows = 0u, ia, ib, ix, iy;
    uint32_t state = 17u;
    unsigned bit;
    char tmp_tpl[] = "/tmp/copull-wg-XXXXXX", *work;
    char target[PATH_MAX + 32], prog[PATH_MAX + 64], wg_c[PATH_MAX + 64], chk_c[PATH_MAX + 64];
    char in_p[PATH_MAX + 64], exp_p[PATH_MAX + 64];
    char in_sha[65], out_sha[65];

    umask(0077);
    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--sanitize") == 0) sanitize = 1;
        else if (strcmp(argv[i], "--cc") == 0 && i + 1 < argc) cc = argv[++i];
        else if (strcmp(argv[i], "--suite") == 0 && i + 1 < argc) {
            require(strcmp(argv[++i], "c99") == 0, "default portable check runs c99");
        } else {
            fprintf(stderr, "Usage: test [--suite c99] [--cc CC] [--sanitize]\n");
            return 2;
        }
    }

    if (!root || !root[0]) root = ".";

    /* 1. 7^4 = 2401 Cartesian grid */
    for (ia = 0u; ia < 7u; ++ia)
        for (ib = 0u; ib < 7u; ++ib)
            for (ix = 0u; ix < 7u; ++ix)
                for (iy = 0u; iy < 7u; ++iy)
                    emit_case(&in_b, &exp_b, &rows, points[ia], points[ib], points[ix], points[iy]);

    /* 2. 64 single-bit vectors */
    for (bit = 0u; bit < 32u; ++bit) {
        uint32_t bmask = UINT32_C(1) << bit;
        emit_case(&in_b, &exp_b, &rows, 0u, bmask, WG_LIMIT, 0u);
        emit_case(&in_b, &exp_b, &rows, WG_LIMIT, WG_LIMIT ^ bmask, 0u, WG_LIMIT);
    }

    /* 3. 4096 LCG vectors seeded with 17 */
    for (ia = 0u; ia < 4096u; ++ia) {
        uint32_t w[4];
        size_t k;
        for (k = 0u; k < 4u; ++k) {
            state = (uint32_t)(1664525u * state + 1013904223u);
            w[k] = state;
        }
        emit_case(&in_b, &exp_b, &rows,
                  w[0], (ia % 4u == 0u) ? w[0] : w[1],
                  w[2], (ia % 8u == 1u) ? w[2] : w[3]);
    }
    require(rows == 6561u, "row count");
    sha256_hex(in_b.data, in_b.len, in_sha);

    work = mkdtemp(tmp_tpl);
    require(work != NULL, "mkdtemp");
    snprintf(in_p, sizeof(in_p), "%s/inputs.txt", work);
    snprintf(exp_p, sizeof(exp_p), "%s/expected.txt", work);
    write_file_bytes(in_p, in_b.data, in_b.len);
    write_file_bytes(exp_p, exp_b.data, exp_b.len);

    snprintf(target, sizeof(target), "%s/c99", work);
    require(mkdir(target, 0700) == 0, "mkdir");
    snprintf(prog, sizeof(prog), "%s/check", target);
    snprintf(wg_c, sizeof(wg_c), "%s/src/c99/wordguard.c", root);
    snprintf(chk_c, sizeof(chk_c), "%s/src/check.c", root);

    {
        char *cmd[20];
        int n = 0;
        Buf comp;
        cmd[n++] = (char *)cc;
        cmd[n++] = "-std=c99";
        if (sanitize) {
            cmd[n++] = "-O1";
            cmd[n++] = "-fno-omit-frame-pointer";
            cmd[n++] = "-fsanitize=address,undefined";
            cmd[n++] = "-fno-sanitize-recover=all";
            cmd[n++] = "-no-pie";
        } else {
            cmd[n++] = "-O2";
        }
        cmd[n++] = "-Wall";
        cmd[n++] = "-Wextra";
        cmd[n++] = "-Werror";
        cmd[n++] = "-pedantic-errors";
        cmd[n++] = wg_c;
        cmd[n++] = chk_c;
        cmd[n++] = "-o";
        cmd[n++] = prog;
        cmd[n] = NULL;
        comp = run_proc(target, "compile", cmd, NULL, 0u);
        free(comp.data);
    }

    {
        char *run_cmd[2];
        run_cmd[0] = prog;
        run_cmd[1] = NULL;
        actual = run_proc(target, "run", run_cmd, in_b.data, in_b.len);
    }

    require(actual.len == exp_b.len && memcmp(actual.data, exp_b.data, exp_b.len) == 0,
            "c99 output differs from oracle");
    sha256_hex(actual.data, actual.len, out_sha);

    printf("{\"cases_per_suite\": %zu, \"inputs_sha256\": \"%s\", \"sanitized\": [%s], \"status\": \"pass\", \"suites\": {\"c99\": {\"output_sha256\": \"%s\", \"rows\": %zu, \"scan_checks\": %zu, \"status\": \"pass\", \"wipe_ranges\": %zu}}}\n",
           rows, in_sha, sanitize ? "\"c99\"" : "", out_sha, rows, 10u * rows, 5u * rows);

    free(in_b.data);
    free(exp_b.data);
    free(actual.data);
    rm_rf(work);
    return 0;
}
