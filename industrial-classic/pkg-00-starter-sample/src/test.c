/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Check the C99 implementation by default; select toolchains with --suite or --all.
 *
 * Build standalone from the edition root:
 *   cc -std=c99 -D_POSIX_C_SOURCE=200809L -O2 -Wall -Wextra -Werror \
 *      src/test.c src/oracle.c -o /tmp/test_starter && /tmp/test_starter
 */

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

#define RAMP_TOP  INT64_C(4294967295)
#define RAMP_BIAS INT64_C(2147483648)

extern int ramp_encode(int64_t value, uint32_t *out);
extern int ramp_decode(int64_t code, int64_t *out);
extern int ramp_step(int64_t previous, int64_t target, int64_t rise, int64_t fall, uint32_t *out);
typedef void (*ramp_row_cb)(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t y, void *ctx);
extern void ramp_boundary_rows(ramp_row_cb cb, void *ctx);

/* ==================== Portable SHA-256 ==================== */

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

static uint32_t sha_rotr(uint32_t x, unsigned r) { return (x >> r) | (x << (32u - r)); }
static uint32_t sha_load_be(const uint8_t *p) {
    return ((uint32_t)p[0] << 24u) | ((uint32_t)p[1] << 16u) | ((uint32_t)p[2] << 8u) | (uint32_t)p[3];
}
static void sha_store_be(uint8_t *p, uint32_t x) {
    p[0] = (uint8_t)(x >> 24u); p[1] = (uint8_t)(x >> 16u); p[2] = (uint8_t)(x >> 8u); p[3] = (uint8_t)x;
}
static void sha_compress(Sha256Ctx *ctx) {
    uint32_t w[16], a = ctx->h[0], b = ctx->h[1], c = ctx->h[2], d = ctx->h[3];
    uint32_t e = ctx->h[4], f = ctx->h[5], g = ctx->h[6], h = ctx->h[7];
    unsigned j;
    for (j = 0u; j < 64u; ++j) {
        unsigned i = j & 15u;
        uint32_t t1, t2;
        if (j < 16u) w[i] = sha_load_be(ctx->bytes + 4u * i);
        else {
            uint32_t x = w[(i + 1u) & 15u], y = w[(i + 14u) & 15u];
            w[i] += (sha_rotr(x, 7u) ^ sha_rotr(x, 18u) ^ (x >> 3u)) +
                    w[(i + 9u) & 15u] + (sha_rotr(y, 17u) ^ sha_rotr(y, 19u) ^ (y >> 10u));
        }
        t1 = h + (sha_rotr(e, 6u) ^ sha_rotr(e, 11u) ^ sha_rotr(e, 25u)) + ((e & f) ^ (~e & g)) + SHA_K[j] + w[i];
        t2 = (sha_rotr(a, 2u) ^ sha_rotr(a, 13u) ^ sha_rotr(a, 22u)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    ctx->h[0] += a; ctx->h[1] += b; ctx->h[2] += c; ctx->h[3] += d;
    ctx->h[4] += e; ctx->h[5] += f; ctx->h[6] += g; ctx->h[7] += h;
}
static void sha256_hex(const uint8_t *data, size_t n, char out[65]) {
    static const char HEX[] = "0123456789abcdef";
    Sha256Ctx ctx;
    uint8_t digest[32];
    unsigned i;
    for (i = 0u; i < 8u; ++i) ctx.h[i] = SHA_INIT[i];
    ctx.lo = 0u; ctx.hi = 0u;
    i = 0u;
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
    sha_store_be(ctx.bytes + 56u, (ctx.hi << 3u) | (ctx.lo >> 29u));
    sha_store_be(ctx.bytes + 60u, ctx.lo << 3u);
    sha_compress(&ctx);
    for (i = 0u; i < 8u; ++i) sha_store_be(digest + 4u * i, ctx.h[i]);
    for (i = 0u; i < 32u; ++i) {
        out[2u * i] = HEX[(digest[i] >> 4u) & 0xfu];
        out[2u * i + 1u] = HEX[digest[i] & 0xfu];
    }
    out[64] = '\0';
}

/* ==================== Buffers & Subprocess ==================== */

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} Buf;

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
        if (poll(fds, (nfds_t)nfds, -1) < 0) {
            if (errno == EINTR) continue;
            break;
        }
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
        fprintf(stderr, "%s failed (status=%d)\n", phase, status);
        if (err.len > 0u) fwrite(err.data, 1u, err.len, stderr);
        exit(2);
    }
    if (strcmp(phase, "run") == 0) {
        require(err.len == 0u, "Unexpected diagnostics from suite");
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

/* ==================== Fixture Generation ==================== */

typedef struct {
    Buf incoming;
    Buf results;
    size_t count;
    size_t feedback;
} FixtureCtx;

static void emit_row(FixtureCtx *fx, unsigned restart, uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t y) {
    int64_t expected = (int64_t)a + ((a < b && c != 0u) ? 1 : 0) - ((a > b && d != 0u) ? 1 : 0);
    uint32_t lo = a < b ? a : b;
    uint32_t hi = a > b ? a : b;
    int64_t diff = (int64_t)y - (int64_t)a;
    char line[64];
    int n;

    if (diff < 0) diff = -diff;
    require((int64_t)y == expected && y >= lo && y <= hi && diff <= 1, "Reference calculation failed");

    n = snprintf(line, sizeof(line), "%u %08" PRIx32 " %08" PRIx32 " %08" PRIx32 " %08" PRIx32 "\n", restart, a, b, c, d);
    require(n > 0 && (size_t)n < sizeof(line), "format");
    buf_append(&fx->incoming, line, (size_t)n);

    n = snprintf(line, sizeof(line), "%08" PRIx32 "\n", y);
    require(n > 0 && (size_t)n < sizeof(line), "format");
    buf_append(&fx->results, line, (size_t)n);

    fx->count++;
    fx->feedback += (1u - restart);
}

static void boundary_cb(uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t y, void *ctx) {
    emit_row((FixtureCtx *)ctx, 1u, a, b, c, d, y);
}

static void validate_reference(void) {
    static const int64_t bad_u[2] = { -1, RAMP_TOP + 1 };
    static const int64_t spoints[6] = { -RAMP_BIAS, -32768, -1, 0, 32767, RAMP_BIAS - 1 };
    static const int64_t bad_s[2] = { -RAMP_BIAS - 1, RAMP_BIAS };
    size_t i, j;
    for (i = 0u; i < 2u; ++i) {
        for (j = 0u; j < 4u; ++j) {
            int64_t a[4] = { 1, 5, 1, 1 };
            uint32_t out = 0u;
            a[j] = bad_u[i];
            require(!ramp_step(a[0], a[1], a[2], a[3], &out), "Invalid input accepted");
        }
    }
    for (i = 0u; i < 6u; ++i) {
        uint32_t enc = 0u;
        int64_t dec = 0;
        require(ramp_encode(spoints[i], &enc) && ramp_decode((int64_t)enc, &dec) && dec == spoints[i], "Signed round trip");
    }
    for (i = 0u; i < 2u; ++i) {
        uint32_t enc = 0u;
        require(!ramp_encode(bad_s[i], &enc), "Invalid signed input accepted");
    }
}

static void build_fixtures(FixtureCtx *fx) {
    static const uint32_t points[15] = {
        0u, 1u, 2u, 255u, 256u, 32767u, 32768u, 65535u, 65536u,
        0x7ffffffeu, 0x7fffffffu, 0x80000000u, 0x80000001u, 0xfffffffeu, 0xffffffffu
    };
    static const uint32_t grants[6] = { 0u, 1u, 2u, 65536u, 0x80000000u, 0xffffffffu };
    static const uint32_t seq_pairs[6][2] = {
        { 0u, 255u }, { 255u, 0u }, { 0xffffffffu, 0xffffffffu - 255u },
        { 0xffffffffu - 255u, 0xffffffffu }, { 0x80000000u - 128u, 0x80000000u + 127u },
        { 0x80000000u + 127u, 0x80000000u - 128u }
    };
    static const uint32_t starts[6] = { 0u, 1u, 0x7fffffffu, 0x80000000u, 0xfffffffeu, 0xffffffffu };
    uint32_t a, b, c, d, y = 0u, seed = 705u;
    size_t i, j, k, l;

    memset(fx, 0, sizeof(*fx));
    validate_reference();

    /* 1. Boundary rows (680) */
    ramp_boundary_rows(boundary_cb, fx);

    /* 2. Exhaustive 0..15^4 (65536) */
    for (a = 0u; a < 16u; ++a)
        for (b = 0u; b < 16u; ++b)
            for (c = 0u; c < 16u; ++c)
                for (d = 0u; d < 16u; ++d) {
                    require(ramp_step(a, b, c, d, &y), "step");
                    emit_row(fx, 1u, a, b, c, d, y);
                }

    /* 3. Edge grid 15x15x6x6 (8100) */
    for (i = 0u; i < 15u; ++i)
        for (j = 0u; j < 15u; ++j)
            for (k = 0u; k < 6u; ++k)
                for (l = 0u; l < 6u; ++l) {
                    require(ramp_step(points[i], points[j], grants[k], grants[l], &y), "step");
                    emit_row(fx, 1u, points[i], points[j], grants[k], grants[l], y);
                }

    /* 4. Deterministic LCG (8192) */
    for (i = 0u; i < 8192u; ++i) {
        uint32_t w[4];
        for (j = 0u; j < 4u; ++j) {
            seed = (uint32_t)(1664525u * seed + 1013904223u);
            w[j] = seed;
        }
        a = w[0];
        b = (i % 23u == 0u) ? a : w[1];
        c = (i % 5u == 0u) ? 0u : w[2];
        d = (i % 7u == 0u) ? 0u : w[3];
        require(ramp_step(a, b, c, d, &y), "step");
        emit_row(fx, 1u, a, b, c, d, y);
    }

    /* 5. Feedback trajectories (12 trajectories, 3084 rows, 3072 feedback) */
    for (i = 0u; i < 6u; ++i) {
        uint32_t state = seq_pairs[i][0], target = seq_pairs[i][1];
        for (j = 0u; j < 258u; ++j) {
            uint32_t next = 0u;
            require(ramp_step(state, target, 0xffffffffu, 2u, &next), "step");
            emit_row(fx, j == 0u ? 1u : 0u, state, target, 0xffffffffu, 2u, next);
            state = next;
        }
    }
    for (i = 0u; i < 6u; ++i) {
        uint32_t st = starts[i], state = st;
        uint32_t cmds[8][3];
        cmds[0][0] = 0xffffffffu; cmds[0][1] = 0u;          cmds[0][2] = 0xffffffffu;
        cmds[1][0] = 0xffffffffu; cmds[1][1] = 2u;          cmds[1][2] = 0u;
        cmds[2][0] = 0xffffffffu; cmds[2][1] = 0x80000000u; cmds[2][2] = 1u;
        cmds[3][0] = 0u;          cmds[3][1] = 1u;          cmds[3][2] = 0u;
        cmds[4][0] = 0u;          cmds[4][1] = 0u;          cmds[4][2] = 1u;
        cmds[5][0] = 0u;          cmds[5][1] = 0xffffffffu; cmds[5][2] = 0xffffffffu;
        cmds[6][0] = st;          cmds[6][1] = 1u;          cmds[6][2] = 1u;
        cmds[7][0] = st;          cmds[7][1] = 0u;          cmds[7][2] = 0u;
        for (j = 0u; j < 32u * 8u; ++j) {
            size_t ci = j & 7u;
            uint32_t next = 0u;
            require(ramp_step(state, cmds[ci][0], cmds[ci][1], cmds[ci][2], &next), "step");
            emit_row(fx, j == 0u ? 1u : 0u, state, cmds[ci][0], cmds[ci][1], cmds[ci][2], next);
            state = next;
        }
    }
}

int main(int argc, char **argv) {
    const char *root = getenv("COPULL_EDITION_ROOT");
    const char *cc = "cc";
    int sanitize = 0;
    char tmp_tpl[] = "/tmp/copull-starter-XXXXXX";
    char *work;
    char target[PATH_MAX + 32], prog[PATH_MAX + 64], in_p[PATH_MAX + 64], exp_p[PATH_MAX + 64];
    char word_h[PATH_MAX + 64], word_c[PATH_MAX + 64], check_c[PATH_MAX + 64];
    FixtureCtx fx;
    char in_sha[65], exp_sha[65], out_sha[65];
    Buf actual;
    int i;

    umask(0077);
    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--sanitize") == 0) sanitize = 1;
        else if (strcmp(argv[i], "--cc") == 0 && i + 1 < argc) cc = argv[++i];
        else if (strcmp(argv[i], "--suite") == 0 && i + 1 < argc) {
            require(strcmp(argv[++i], "c99") == 0, "Only c99 default suite in portable check");
        } else {
            fprintf(stderr, "Usage: test [--suite c99] [--cc CC] [--sanitize]\n");
            return 2;
        }
    }

    if (!root || !root[0]) root = ".";
    build_fixtures(&fx);
    sha256_hex(fx.incoming.data, fx.incoming.len, in_sha);
    sha256_hex(fx.results.data, fx.results.len, exp_sha);

    work = mkdtemp(tmp_tpl);
    require(work != NULL, "mkdtemp");
    snprintf(in_p, sizeof(in_p), "%s/input.txt", work);
    snprintf(exp_p, sizeof(exp_p), "%s/expected.txt", work);
    write_file_bytes(in_p, fx.incoming.data, fx.incoming.len);
    write_file_bytes(exp_p, fx.results.data, fx.results.len);

    snprintf(target, sizeof(target), "%s/c99", work);
    require(mkdir(target, 0700) == 0, "mkdir");
    snprintf(prog, sizeof(prog), "%s/check", target);
    snprintf(word_h, sizeof(word_h), "%s/src/c99/word.h", root);
    snprintf(word_c, sizeof(word_c), "%s/src/c99/word.c", root);
    snprintf(check_c, sizeof(check_c), "%s/src/check.c", root);

    {
        char *cmd[20];
        int n = 0;
        Buf comp_out;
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
        cmd[n++] = "-include";
        cmd[n++] = word_h;
        cmd[n++] = word_c;
        cmd[n++] = check_c;
        cmd[n++] = "-o";
        cmd[n++] = prog;
        cmd[n] = NULL;
        comp_out = run_proc(target, "compile", cmd, NULL, 0u);
        free(comp_out.data);
    }

    {
        char *run_cmd[2];
        run_cmd[0] = prog;
        run_cmd[1] = NULL;
        actual = run_proc(target, "run", run_cmd, fx.incoming.data, fx.incoming.len);
    }

    require(actual.len == fx.results.len && memcmp(actual.data, fx.results.data, fx.results.len) == 0,
            "c99 output differs from oracle");
    sha256_hex(actual.data, actual.len, out_sha);

    printf("{\"cases_per_suite\": %zu, \"expected_sha256\": \"%s\", \"feedback_per_suite\": %zu, \"inputs_sha256\": \"%s\", \"sanitized\": [%s], \"status\": \"pass\", \"suites\": {\"c99\": {\"output_sha256\": \"%s\", \"rows\": %zu, \"status\": \"pass\"}}}\n",
           fx.count, exp_sha, fx.feedback, in_sha, sanitize ? "\"c99\"" : "", out_sha, fx.count);

    free(actual.data);
    free(fx.incoming.data);
    free(fx.results.data);
    rm_rf(work);
    return 0;
}
