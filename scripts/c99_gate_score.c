/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Trismegistus ISO C99 Gate & 100-Point Elegance/Safety Scorer (`c99_gate_score.c`)
 *
 * The scorer itself is ISO C99 + POSIX.1-2008 (fork/exec, poll, dirent); the files it screens
 * are held to strict ISO C99.
 *
 * Screens handwritten and generated C99 (.c / .h) files across 5 orthogonal axes:
 *   [P1] De-Fortified Strict ISO C99 & Cross-OS Portability (30 pts: catches _XOPEN_SOURCE/realpath, GNUisms)
 *   [P2] Zero Narrowing, Sign-Conversion, Shadow & Undef Discipline (25 pts: -Wconversion -Wsign-conversion)
 *   [P3] Defensive UB & Allocation Hygiene (20 pts: unchecked malloc/calloc, unmasked 32-r shifts, unsafe libc)
 *   [P4] Scalar/Freestanding Modularity & Zero Mutable Global State (15 pts)
 *   [P5] Attribution, SPDX & Domain Contract Clarity (10 pts)
 *
 * Build:
 *   cc -std=c99 -D_XOPEN_SOURCE=700 -pedantic-errors -O2 -Wall -Wextra -Werror \
 *      -Wconversion -Wsign-conversion c99_gate_score.c -o c99_gate_score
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

static void die_msg(const char *msg) {
    fprintf(stderr, "STOP %s\n", msg);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    if (!p) die_msg("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    if (!q) die_msg("out of memory");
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

static int sl_contains(const StrList *l, const char *s) {
    size_t i;
    for (i = 0u; i < l->len; ++i) {
        if (strcmp(l->items[i], s) == 0) return 1;
    }
    return 0;
}

static void sl_push_unique(StrList *l, const char *s) {
    if (!sl_contains(l, s)) sl_push(l, s);
}

static void sl_free(StrList *l) {
    size_t i;
    for (i = 0u; i < l->len; ++i) free(l->items[i]);
    free(l->items);
    l->items = NULL;
    l->len = l->cap = 0u;
}

typedef struct {
    int exit_code;
    char *err;
} ProcRes;

static void append_buf(char **buf, size_t *len, size_t *cap, const char *src, size_t n) {
    if (*len + n + 1u > *cap) {
        size_t nc = (*cap) ? (*cap) * 2u : 4096u;
        while (nc < *len + n + 1u) nc *= 2u;
        *buf = (char *)xrealloc(*buf, nc);
        *cap = nc;
    }
    memcpy(*buf + *len, src, n);
    *len += n;
    (*buf)[*len] = '\0';
}

static ProcRes run_cc(char *const argv[]) {
    int err_p[2];
    pid_t pid;
    ProcRes res;
    size_t err_len = 0u, err_cap = 1u;
    int status = 0;

    res.exit_code = 127;
    res.err = xstrdup("");
    if (pipe(err_p) != 0) die_msg("pipe failed");
    pid = fork();
    if (pid < 0) die_msg("fork failed");
    if (pid == 0) {
        int dn = open("/dev/null", O_RDWR);
        if (dn >= 0) {
            dup2(dn, STDIN_FILENO);
            dup2(dn, STDOUT_FILENO);
            close(dn);
        }
        dup2(err_p[1], STDERR_FILENO);
        close(err_p[0]);
        close(err_p[1]);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(err_p[1]);
    for (;;) {
        char tmp[4096];
        ssize_t r = read(err_p[0], tmp, sizeof(tmp));
        if (r > 0) append_buf(&res.err, &err_len, &err_cap, tmp, (size_t)r);
        else if (r == 0 || errno != EINTR) break;
    }
    close(err_p[0]);
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) break;
    }
    res.exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : 128;
    return res;
}

static size_t count_substr(const char *hay, const char *needle) {
    size_t cnt = 0u, nlen = strlen(needle);
    const char *p = hay;
    if (nlen == 0u) return 0u;
    while ((p = strstr(p, needle)) != NULL) {
        cnt++;
        p += nlen;
    }
    return cnt;
}

/* Strip C comments & string literals (preserving newlines) for accurate static hygiene */
static char *strip_c_comments_and_strings(const uint8_t *src, size_t len) {
    char *out = (char *)xmalloc(len + 1u);
    size_t i = 0u, o = 0u;
    while (i < len) {
        unsigned char c = src[i];
        unsigned char n = (i + 1u < len) ? src[i + 1u] : 0u;
        if (c == '/' && n == '/') {
            i += 2u;
            while (i < len && src[i] != '\n') i++;
            continue;
        }
        if (c == '/' && n == '*') {
            i += 2u;
            while (i < len) {
                if (src[i] == '\n') out[o++] = '\n';
                if (src[i] == '*' && i + 1u < len && src[i + 1u] == '/') { i += 2u; break; }
                i++;
            }
            continue;
        }
        if (c == '"' || c == '\'') {
            unsigned char q = c;
            out[o++] = ' ';
            i++;
            while (i < len) {
                if (src[i] == '\\' && i + 1u < len) {
                    if (src[i + 1u] == '\n') out[o++] = '\n';
                    i += 2u;
                    continue;
                }
                if (src[i] == '\n') out[o++] = '\n';
                if (src[i] == q) { i++; break; }
                i++;
            }
            continue;
        }
        out[o++] = (char)c;
        i++;
    }
    out[o] = '\0';
    return out;
}

typedef struct {
    int is_external_sdk;
    int has_spdx;
    int has_author;
    int has_url;
    size_t lines;
    size_t unchecked_allocs;
    size_t unmasked_sub_shifts;
    size_t unsafe_libc;
    size_t mutable_file_statics;
    size_t max_func_lines;
    size_t func_count;
} CStaticMetrics;

static int is_ident_c(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

static int has_word_tok(const char *s, const char *w) {
    size_t wlen = strlen(w);
    const char *p = s;
    while ((p = strstr(p, w)) != NULL) {
        int left_ok = (p == s) || !is_ident_c(p[-1]);
        int right_ok = !is_ident_c(p[wlen]);
        if (left_ok && right_ok) return 1;
        p += wlen;
    }
    return 0;
}

static int has_split_lit(const char *hay, const char *a, const char *b) {
    char pat[32];
    snprintf(pat, sizeof(pat), "%s%s", a, b);
    return strstr(hay, pat) != NULL;
}

static CStaticMetrics analyze_c_static(const uint8_t *raw, size_t len) {
    CStaticMetrics m;
    const char *raw_s = (const char *)raw;
    char *clean = strip_c_comments_and_strings(raw, len);
    const char *p = clean;
    int brace_depth = 0;
    size_t cur_func_lines = 0u, line_no = 0u;
    StrList lines = {NULL, 0u, 0u};
    size_t idx;

    memset(&m, 0, sizeof(m));
    m.has_spdx = (strstr(raw_s, "SPDX-License-Identifier:") != NULL);
    m.has_author = (strstr(raw_s, "Natsuki Yamaguchi") != NULL);
    m.has_url = (strstr(raw_s, "https://copull.ai") != NULL ||
                 strstr(raw_s, "https://github.com/copull-ai/proofs") != NULL);
    if (has_split_lit(raw_s, "<a", "vr/") || has_split_lit(raw_s, "__AVR_", "ATmega") ||
        has_split_lit(raw_s, "\"sim", "struc.h\"") || has_split_lit(raw_s, "<sim", "struc.h>") ||
        has_split_lit(raw_s, "\"iec_", "std_lib.h\"") || has_split_lit(raw_s, "<iec_", "std_lib.h>")) {
        m.is_external_sdk = 1;
    }

    while (*p) {
        const char *nl = strchr(p, '\n');
        size_t l = nl ? (size_t)(nl - p) : strlen(p);
        char *ln = (char *)xmalloc(l + 1u);
        memcpy(ln, p, l);
        ln[l] = '\0';
        sl_push(&lines, ln);
        free(ln);
        if (!nl) break;
        p = nl + 1;
    }
    m.lines = lines.len;

    for (idx = 0u; idx < lines.len; ++idx) {
        const char *ln = lines.items[idx];
        size_t k;
        int prev_depth = brace_depth;
        line_no = idx + 1u;
        (void)line_no;

        /* Unsafe libc calls */
        if (has_word_tok(ln, "gets") || has_word_tok(ln, "sprintf") || has_word_tok(ln, "vsprintf")) {
            m.unsafe_libc++;
        }

        /* Unmasked (32 - r) or (32u - r) or (64u - r) shift pattern where variable follows '-' */
        {
            const char *sh = strstr(ln, "<<");
            if (!sh) sh = strstr(ln, ">>");
            if (sh && (strstr(sh, "32 - ") != NULL || strstr(sh, "32u - ") != NULL ||
                       strstr(sh, "64 - ") != NULL || strstr(sh, "64u - ") != NULL) &&
                strstr(sh, "& 31") == NULL && strstr(sh, "& 63") == NULL) {
                const char *minus = strchr(sh, '-');
                if (minus) {
                    const char *q = minus + 1;
                    while (*q == ' ' || *q == '\t') q++;
                    if (isalpha((unsigned char)*q) || *q == '_') {
                        m.unmasked_sub_shifts++;
                    }
                }
            }
        }

        /* Allocation NULL check within next 5 lines (ignoring xmalloc/xcalloc/xrealloc definitions) */
        if ((has_word_tok(ln, "malloc") || has_word_tok(ln, "calloc") || has_word_tok(ln, "realloc")) &&
            strstr(ln, "xmalloc") == NULL && strstr(ln, "xcalloc") == NULL && strstr(ln, "xrealloc") == NULL) {
            int checked = 0;
            size_t look;
            for (look = idx; look < lines.len && look <= idx + 5u; ++look) {
                const char * nxt = lines.items[look];
                if (strstr(nxt, "if (") != NULL || strstr(nxt, "if(") != NULL ||
                    strstr(nxt, "== NULL") != NULL || strstr(nxt, "!= NULL") != NULL) {
                    checked = 1;
                    break;
                }
            }
            if (!checked) m.unchecked_allocs++;
        }

        /* Top-level mutable static variable detection */
        if (brace_depth == 0 && has_word_tok(ln, "static") &&
            !has_word_tok(ln, "const") && strchr(ln, '(') == NULL && strchr(ln, ';') != NULL) {
            m.mutable_file_statics++;
        }

        for (k = 0u; ln[k] != '\0'; ++k) {
            if (ln[k] == '{') brace_depth++;
            else if (ln[k] == '}' && brace_depth > 0) brace_depth--;
        }
        if (prev_depth == 0 && brace_depth > 0) {
            m.func_count++;
            cur_func_lines = 1u;
        } else if (brace_depth > 0) {
            cur_func_lines++;
            if (cur_func_lines > m.max_func_lines) m.max_func_lines = cur_func_lines;
        }
    }

    sl_free(&lines);
    free(clean);
    return m;
}

static double clamp_d(double v, double lo, double hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static const char *c99_rank(double sc, int hard_fail) {
    if (hard_fail) return "F   [Portability / C99 Compile Error]";
    if (sc >= 95.0) return "SSS [Diamond C99]";
    if (sc >= 90.0) return "SS  [Platinum C99]";
    if (sc >= 85.0) return "S   [Trismegistus C99 Standard]";
    if (sc >= 75.0) return "A   [Solid - Polishable]";
    if (sc >= 60.0) return "B   [Needs C99 Hygiene]";
    return "C   [Fragile C]";
}

static void collect_auto_c_includes(const char *dir_buf, const StrList *user_inc, StrList *out) {
    static const char *const RELS[] = {
        "../c99", "../../c99", "../scripts", "../../scripts", "../../../scripts", "../phase1", "../phase2_3/c99"
    };
    size_t i;
    char cand[PATH_MAX + 64];
    struct stat st;
    sl_push_unique(out, dir_buf);
    for (i = 0u; i < sizeof(RELS) / sizeof(RELS[0]); ++i) {
        if (snprintf(cand, sizeof(cand), "%s/%s", dir_buf, RELS[i]) < (int)sizeof(cand) &&
            stat(cand, &st) == 0 && S_ISDIR(st.st_mode)) {
            sl_push_unique(out, cand);
        }
    }
    for (i = 0u; i < user_inc->len; ++i) sl_push_unique(out, user_inc->items[i]);
}

static int score_one_c_file(const char *path, const StrList *user_inc, const StrList *user_defs,
                            int gate_mode, int quiet_ok, double *out_score) {
    size_t len = 0u, plen = strlen(path);
    int is_header = (plen >= 2u && strcmp(path + plen - 2u, ".h") == 0);
    uint8_t *raw = read_file_all(path, &len);
    CStaticMetrics sm;
    int port_ok = 1;
    size_t conv_warns = 0u;
    char *port_err = NULL;
    char *conv_err = NULL;
    double p1, p2, p3, p4, p5, total;

    if (!raw) {
        fprintf(stderr, "STOP cannot read %s\n", path);
        return 1;
    }
    sm = analyze_c_static(raw, len);
    free(raw);

    if (!sm.is_external_sdk && !is_header) {
        char dir_buf[PATH_MAX];
        const char *slash = strrchr(path, '/');
        StrList incs = {NULL, 0u, 0u};
        char **argv1, **argv2;
        char *path_arg;
        size_t a1 = 0u, a2 = 0u, j, cap;
        ProcRes r1, r2;
        if (slash) {
            size_t dlen = (size_t)(slash - path);
            if (dlen >= sizeof(dir_buf)) dlen = sizeof(dir_buf) - 1u;
            memcpy(dir_buf, path, dlen);
            dir_buf[dlen] = '\0';
        } else {
            strcpy(dir_buf, ".");
        }
        collect_auto_c_includes(dir_buf, user_inc, &incs);
        cap = 24u + 2u * incs.len + 2u * user_defs->len;
        argv1 = (char **)xmalloc(cap * sizeof(char *));
        argv2 = (char **)xmalloc(cap * sizeof(char *));
        /* exec() takes mutable argv strings: pass a private copy instead of casting away const. */
        path_arg = xstrdup(path);

        /* Pass 1: De-Fortified Strict ISO C99 Portability Gate (catches missing _XOPEN_SOURCE / realpath!) */
        argv1[a1++] = "cc";
        argv1[a1++] = "-std=c99";
        argv1[a1++] = "-O2";
        argv1[a1++] = "-U_FORTIFY_SOURCE";
        argv1[a1++] = "-pedantic-errors";
        argv1[a1++] = "-Wall";
        argv1[a1++] = "-Wextra";
        argv1[a1++] = "-Werror";
        for (j = 0u; j < incs.len; ++j) { argv1[a1++] = "-I"; argv1[a1++] = incs.items[j]; }
        for (j = 0u; j < user_defs->len; ++j) { argv1[a1++] = "-D"; argv1[a1++] = user_defs->items[j]; }
        argv1[a1++] = "-fsyntax-only";
        argv1[a1++] = path_arg;
        argv1[a1] = NULL;
        r1 = run_cc(argv1);
        if (r1.exit_code != 0) {
            port_ok = 0;
            port_err = xstrdup(r1.err);
        }
        free(r1.err);

        /* Pass 2: Strict -Wconversion -Wsign-conversion -Wshadow -Wundef probe (with _XOPEN_SOURCE=700) */
        argv2[a2++] = "cc";
        argv2[a2++] = "-std=c99";
        argv2[a2++] = "-D_XOPEN_SOURCE=700";
        argv2[a2++] = "-O2";
        argv2[a2++] = "-pedantic";
        argv2[a2++] = "-Wall";
        argv2[a2++] = "-Wextra";
        argv2[a2++] = "-Wconversion";
        argv2[a2++] = "-Wsign-conversion";
        argv2[a2++] = "-Wshadow";
        argv2[a2++] = "-Wundef";
        for (j = 0u; j < incs.len; ++j) { argv2[a2++] = "-I"; argv2[a2++] = incs.items[j]; }
        for (j = 0u; j < user_defs->len; ++j) { argv2[a2++] = "-D"; argv2[a2++] = user_defs->items[j]; }
        argv2[a2++] = "-fsyntax-only";
        argv2[a2++] = path_arg;
        argv2[a2] = NULL;
        r2 = run_cc(argv2);
        conv_warns = count_substr(r2.err, "warning:");
        if (conv_warns > 0u) conv_err = xstrdup(r2.err);
        free(r2.err);
        free(argv1);
        free(argv2);
        free(path_arg);
        sl_free(&incs);
    }

    p1 = port_ok ? 30.0 : 0.0;
    p2 = clamp_d(25.0 - 5.0 * (double)conv_warns, 0.0, 25.0);
    p3 = clamp_d(20.0 - 5.0 * (double)sm.unchecked_allocs
                      - 3.0 * (double)sm.unmasked_sub_shifts
                      - 10.0 * (double)sm.unsafe_libc, 0.0, 20.0);
    p4 = 15.0;
    if (sm.mutable_file_statics > 0u) p4 -= 3.0 * (double)sm.mutable_file_statics;
    if (sm.max_func_lines > 220u) p4 -= clamp_d((double)(sm.max_func_lines - 220u) / 60.0, 0.0, 5.0);
    p4 = clamp_d(p4, 2.0, 15.0);

    p5 = (sm.has_spdx ? 4.0 : 0.0) + (sm.has_author ? 3.0 : 0.0) + (sm.has_url ? 3.0 : 0.0);
    total = p1 + p2 + p3 + p4 + p5;
    if (!port_ok) total = clamp_d(total, 0.0, 55.0);
    if (out_score) *out_score = total;

    if (!quiet_ok || !port_ok || total < 90.0) {
        printf("------------------------------------------------------------------------\n");
        printf("C99_SCORE %5.1f / 100.0  %s  %s (%zu lines%s)\n",
               total, c99_rank(total, !port_ok), path, sm.lines,
               sm.is_external_sdk ? ", external-SDK" : "");
        printf("  [P1] De-Fortified Portability : %4.1f / 30.0 | [P2] Zero Narrow/Sign Warn : %4.1f / 25.0 (warns=%zu)\n",
               p1, p2, conv_warns);
        printf("  [P3] Alloc & Shift UB Hygiene : %4.1f / 20.0 | [P4] Pure Modularity       : %4.1f / 15.0 (maxFn=%zuL, mutGlob=%zu)\n",
               p3, p4, sm.max_func_lines, sm.mutable_file_statics);
        printf("  [P5] SPDX & Canonical Stamp   : %4.1f / 10.0 (spdx=%d, author=%d, url=%d)\n",
               p5, sm.has_spdx, sm.has_author, sm.has_url);
        if (!port_ok) {
            printf("  +30.0 pt [CRITICAL FIX]: Define `#define _XOPEN_SOURCE 700` (or fix strict ISO C99 error under `-U_FORTIFY_SOURCE`)\n");
            if (port_err) printf("    Compiler: %.260s\n", port_err);
        }
        if (conv_warns > 0u) {
            printf("  +%.1f pt: Add explicit unsigned casts / `UINT32_C` to clear %zu `-Wconversion`/`-Wsign-conversion` warning(s)\n",
                   25.0 - p2, conv_warns);
            if (conv_err) printf("    Warning: %.260s\n", conv_err);
        }
        if (sm.unchecked_allocs > 0u)
            printf("  +%.1f pt: Add NULL checks (or `xmalloc`/`xcalloc`) to %zu allocation(s)\n",
                   (double)sm.unchecked_allocs * 5.0, sm.unchecked_allocs);
        if (sm.unmasked_sub_shifts > 0u)
            printf("  +%.1f pt: Replace `(32u - r)` shift with UB-free `((0u - r) & 31u)` at %zu site(s)\n",
                   (double)sm.unmasked_sub_shifts * 3.0, sm.unmasked_sub_shifts);
        if (!sm.has_spdx || !sm.has_author || !sm.has_url)
            printf("  +%.1f pt: Stamp full SPDX + `Natsuki Yamaguchi` + `https://copull.ai` header\n",
                   10.0 - p5);
    }

    free(port_err);
    free(conv_err);
    if (gate_mode && (!port_ok || conv_warns > 0u || sm.unsafe_libc > 0u)) return 1;
    return 0;
}

static void collect_c_files(const char *path, StrList *out) {
    struct stat st;
    if (stat(path, &st) != 0) return;
    if (S_ISREG(st.st_mode)) {
        size_t n = strlen(path);
        if ((n >= 2u && strcmp(path + n - 2u, ".c") == 0) ||
            (n >= 2u && strcmp(path + n - 2u, ".h") == 0)) {
            sl_push(out, path);
        }
    } else if (S_ISDIR(st.st_mode)) {
        DIR *d = opendir(path);
        struct dirent *e;
        if (!d) return;
        while ((e = readdir(d)) != NULL) {
            char sub[PATH_MAX];
            if (e->d_name[0] == '.') continue;
            if (snprintf(sub, sizeof(sub), "%s/%s", path, e->d_name) < (int)sizeof(sub)) {
                collect_c_files(sub, out);
            }
        }
        closedir(d);
    }
}

int main(int argc, char **argv) {
    int gate_mode = 0, quiet_ok = 0;
    StrList targets = {NULL, 0u, 0u};
    StrList user_inc = {NULL, 0u, 0u};
    StrList user_defs = {NULL, 0u, 0u};
    int i, rc = 0;
    size_t k, diamond_cnt = 0u, fail_cnt = 0u;
    double sum = 0.0;

    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--gate") == 0) gate_mode = 1;
        else if (strcmp(argv[i], "--issues-only") == 0) quiet_ok = 1;
        else if (strcmp(argv[i], "-I") == 0 && i + 1 < argc) sl_push_unique(&user_inc, argv[++i]);
        else if (strncmp(argv[i], "-I", 2u) == 0 && argv[i][2] != '\0') sl_push_unique(&user_inc, argv[i] + 2);
        else if (strcmp(argv[i], "-D") == 0 && i + 1 < argc) sl_push_unique(&user_defs, argv[++i]);
        else if (strncmp(argv[i], "-D", 2u) == 0 && argv[i][2] != '\0') sl_push_unique(&user_defs, argv[i] + 2);
        else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            printf("Usage: c99_gate_score [--gate] [--issues-only] [-I DIR ...] [-D MACRO ...] FILE_OR_DIR [...]\n");
            sl_free(&targets); sl_free(&user_inc); sl_free(&user_defs);
            return 0;
        } else collect_c_files(argv[i], &targets);
    }
    if (targets.len == 0u) {
        fprintf(stderr, "Usage: c99_gate_score [--gate] [--issues-only] [-I DIR ...] [-D MACRO ...] FILE_OR_DIR [...]\n");
        sl_free(&targets); sl_free(&user_inc); sl_free(&user_defs);
        return 2;
    }
    for (k = 0u; k < targets.len; ++k) {
        double sc = 0.0;
        if (score_one_c_file(targets.items[k], &user_inc, &user_defs, gate_mode, quiet_ok, &sc) != 0) {
            rc = 1;
            fail_cnt++;
        }
        if (sc >= 95.0) diamond_cnt++;
        sum += sc;
    }
    printf("========================================================================\n");
    printf("C99 COHORT SUMMARY: Avg %.1f / 100.0 across %zu files (SSS Diamond: %zu, Gate-Fail: %zu)\n",
           sum / (double)targets.len, targets.len, diamond_cnt, fail_cnt);
    sl_free(&targets);
    sl_free(&user_inc);
    sl_free(&user_defs);
    return rc;
}
