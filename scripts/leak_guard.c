/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Generic open-source repository hygiene and credential guard.
 * Strictly ISO C99 + POSIX.1-2008. Checks the file allowlist, safe file types
 * and permissions, no accidental private host paths, no credential/private-key
 * patterns (raw or Base64-encoded), and allowlisted public contact addresses.
 */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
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
#include <unistd.h>

#define MAX_FILE_BYTES (64u * 1024u * 1024u)

/* A release operator can link an additional local check. The public rules
 * still run on every layer. The extra check must return zero to accept it. */
#ifdef LEAK_GUARD_LOCAL_POLICY
extern int local_policy(const char *path, const uint8_t *buf, const uint8_t *lower,
                        size_t len, const char *layer);
#endif

typedef struct {
    size_t files_scanned;
    size_t incidents;
    int silent;
} GuardCtx;

/* Split generic public patterns across two halves so this source file never
 * matches its own literal scanner rules. */
typedef struct {
    const char *a;
    const char *b;
    const char *label;
} SplitRule;

static const SplitRule GENERIC_RULES[] = {
    { "/ho", "me/", "host_home_path" },
    { "/us", "ers/", "host_users_path" },
    { "\\us", "ers\\", "host_win_users_path" },
    { "begin open", "ssh private key", "ssh_priv_key" },
    { "begin rsa ", "private key", "rsa_priv_key" },
    { "begin pri", "vate key", "priv_key" },
    { "-----be", "gin ", "pem_header" },
    { "gh", "p_", "github_classic_pat" },
    { "gh", "o_", "github_oauth_token" },
    { "gh", "s_", "github_server_token" },
    { "github_", "pat_", "github_fine_grained_pat" },
    { "sk-", "ant-", "api_key_prefix" },
    { "sk-", "proj-", "api_key_prefix" },
    { "cloudflare_", "api_token", "cloudflare_var" },
    { "author", "ized_keys", "ssh_auth_keys" },
    { "client_", "secret", "oauth_secret" },
    { "recov", "ery-key", "recov_key" },
    { "xox", "b-", "slack_bot_token" },
    { "xox", "p-", "slack_user_token" },
    { "ssh-ed25519 ", "aaaa", "ssh_ed25519_key" },
    { "ssh-rsa ", "aaaa", "ssh_rsa_key" },
    { "sm", "75", "nonpublic_target" },
    { "sm_", "75", "nonpublic_target" },
    { "cu", "bin", "nonpublic_object" },
};

static void record_incident(GuardCtx *ctx, const char *path, const char *screen, const char *detail) {
    ctx->incidents++;
    if (!ctx->silent) {
        fprintf(stderr, "HYGIENE [%s] %s: %s\n", screen, path, detail);
    }
}

static int has_split_substr(const uint8_t *hay, size_t hlen, const char *a, const char *b) {
    char pat[64];
    size_t la = strlen(a), lb = strlen(b), plen = la + lb;
    const uint8_t *p = hay, *end;
    if (plen == 0u || plen > hlen || plen >= sizeof(pat)) return 0;
    memcpy(pat, a, la);
    memcpy(pat + la, b, lb);
    end = hay + (hlen - plen + 1u);
    while (p < end) {
        const uint8_t *hit = (const uint8_t *)memchr(p, (int)(unsigned char)pat[0], (size_t)(end - p));
        if (!hit) break;
        if (memcmp(hit, pat, plen) == 0) return 1;
        p = hit + 1;
    }
    return 0;
}

static int is_ascii_upper_alnum(uint8_t c) {
    return (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
}

static int has_aws_key(const uint8_t *buf, size_t len) {
    size_t i;
    if (len < 20u) return 0;
    for (i = 0u; i + 20u <= len; ++i) {
        if (buf[i] == 'A' && buf[i + 1u] == 'K' && buf[i + 2u] == 'I' && buf[i + 3u] == 'A') {
            int ok = 1;
            size_t k;
            if (i > 0u && isalnum((unsigned char)buf[i - 1u])) continue;
            if (i + 20u < len && isalnum((unsigned char)buf[i + 20u])) continue;
            for (k = 4u; k < 20u; ++k) {
                if (!is_ascii_upper_alnum(buf[i + k])) { ok = 0; break; }
            }
            if (ok) return 1;
        }
    }
    return 0;
}

static int is_email_local_char(uint8_t c) {
    return isalnum((unsigned char)c) || c == '.' || c == '_' || c == '%' || c == '+' || c == '-';
}

static int is_email_domain_char(uint8_t c) {
    return isalnum((unsigned char)c) || c == '.' || c == '-';
}

static int ends_with_ci(const char *s, size_t slen, const char *suffix) {
    size_t n = strlen(suffix), i;
    if (slen < n) return 0;
    for (i = 0u; i < n; ++i) {
        if (tolower((unsigned char)s[slen - n + i]) != tolower((unsigned char)suffix[i])) return 0;
    }
    return 1;
}

static int identifier_byte(uint8_t c) {
    return isalnum((unsigned char)c) || c == '_' || c == '$' || c >= 128u;
}

/* A local check can ask whether a match lies inside a standard spelling.
 * The match position is in the original bytes. Keep names case-sensitive
 * and check both boundaries, including the dash of a compiler option.
 * No spelling suppresses a scan of the rest of the line or file. */
int public_code_token(const uint8_t *text, size_t n, size_t pos) {
    static const char *const identifiers[] = {
        "memcpy", "wmemcpy", "__builtin_memcpy", "memcmp", "strcmp"
    };
    static const char flag[] = "-mcpu";
    size_t i, start = pos, end;
    if (pos >= n || !identifier_byte(text[pos])) return 0;
    end = pos + 1u;
    while (start && identifier_byte(text[start - 1u])) --start;
    while (end < n && identifier_byte(text[end])) ++end;
    if (start && text[start - 1u] == '-') {
        --start;
        if (start && (identifier_byte(text[start - 1u]) || text[start - 1u] == '-')) return 0;
        if (end < n && !isspace(text[end]) && !strchr("=\"'\x60,)]", text[end])) return 0;
        return end - start == sizeof flag - 1u && !memcmp(text + start, flag, sizeof flag - 1u);
    }
    for (i = 0u; i < sizeof identifiers / sizeof identifiers[0]; ++i) {
        size_t len = strlen(identifiers[i]);
        if (end - start == len && !memcmp(text + start, identifiers[i], len)) return 1;
    }
    return 0;
}

static int is_allowed_email(const char *email, size_t elen) {
    static const char *const ALLOWED[] = {
        "contact@copull.ai",
        "info@copull.ai",
        "security@copull.ai",
    };
    size_t i;
    for (i = 0u; i < sizeof(ALLOWED) / sizeof(ALLOWED[0]); ++i) {
        if (strlen(ALLOWED[i]) == elen) {
            size_t j;
            int eq = 1;
            for (j = 0u; j < elen; ++j) {
                if (tolower((unsigned char)email[j]) != (unsigned char)ALLOWED[i][j]) { eq = 0; break; }
            }
            if (eq) return 1;
        }
    }
    if (ends_with_ci(email, elen, "@users.noreply.github.com") ||
        ends_with_ci(email, elen, "@noreply.github.com")) {
        return 1;
    }
    return 0;
}

static int is_printable_text(const uint8_t *buf, size_t len) {
    size_t i;
    for (i = 0u; i < len; ++i) {
        uint8_t c = buf[i];
        if (c == 0u || (c < 0x20u && c != '\n' && c != '\r' && c != '\t') || c == 0x7fu) return 0;
    }
    return 1;
}

static void scan_emails(GuardCtx *ctx, const char *path, const uint8_t *buf, size_t len, const char *layer) {
    size_t i;
    for (i = 0u; i < len; ++i) {
        size_t lstart, rend, llen, rlen, dot_pos, last_dot, j;
        int has_alnum = 0, label_len = 0, bad_domain = 0;
        char email[320];

        if (buf[i] != '@') continue;
        /* In a C string that emits a decorator, the preceding escaped
         * newline contributes no local part to an email address. */
        if (i >= 3u && !memcmp(buf + i - 3u, "\"\\n", 3u) &&
            ends_with_ci(path, strlen(path), ".c") && !strcmp(layer, "raw")) {
            static const char decorator[] = "@cudaq.kernel\\ndef ";
            if (len - i >= sizeof decorator - 1u &&
                !memcmp(buf + i, decorator, sizeof decorator - 1u)) continue;
        }
        lstart = i;
        while (lstart > 0u && is_email_local_char(buf[lstart - 1u]) && (i - lstart) < 64u) lstart--;
        llen = i - lstart;
        if (llen == 0u || buf[lstart] == '.' || buf[i - 1u] == '.') continue;
        for (j = lstart; j < i; ++j) {
            if (isalnum((unsigned char)buf[j])) { has_alnum = 1; break; }
        }
        if (!has_alnum) continue;

        rend = i + 1u;
        while (rend < len && is_email_domain_char(buf[rend]) && (rend - (i + 1u)) < 253u) rend++;
        rlen = rend - (i + 1u);
        if (rlen < 4u || buf[i + 1u] == '.' || buf[i + 1u] == '-' ||
            buf[rend - 1u] == '.' || buf[rend - 1u] == '-') continue;

        dot_pos = 0u;
        last_dot = 0u;
        for (j = i + 1u; j < rend; ++j) {
            if (buf[j] == '.') {
                if (label_len == 0 || buf[j - 1u] == '-') { bad_domain = 1; break; }
                dot_pos++;
                last_dot = j;
                label_len = 0;
            } else {
                if (label_len == 0 && buf[j] == '-') { bad_domain = 1; break; }
                label_len++;
            }
        }
        if (bad_domain || dot_pos == 0u) continue;
        {
            size_t tld_len = rend - (last_dot + 1u);
            int tld_ok = (tld_len >= 2u && tld_len <= 24u);
            for (j = last_dot + 1u; tld_ok && j < rend; ++j) {
                if (!isalpha((unsigned char)buf[j])) tld_ok = 0;
            }
            if (!tld_ok) continue;
        }
        if (rend < len && (isalnum((unsigned char)buf[rend]) || buf[rend] == '-')) continue;
        if (llen + 1u + rlen >= sizeof(email)) continue;
        memcpy(email, buf + lstart, llen + 1u + rlen);
        email[llen + 1u + rlen] = '\0';
        if (!is_allowed_email(email, llen + 1u + rlen)) {
            char msg[128];
            snprintf(msg, sizeof(msg), "unexpected email address in %s layer", layer);
            record_incident(ctx, path, "email", msg);
            return;
        }
    }
}

static void scan_layer(GuardCtx *ctx, const char *path, const uint8_t *buf, size_t len, const char *layer) {
    uint8_t *low;
    size_t i;
    size_t n_rules = sizeof(GENERIC_RULES) / sizeof(GENERIC_RULES[0]);

    if (len == 0u) return;
    low = (uint8_t *)malloc(len);
    if (!low) {
        fprintf(stderr, "FATAL: out of memory scanning %s\n", path);
        exit(2);
    }
    for (i = 0u; i < len; ++i) {
        uint8_t c = buf[i];
        low[i] = (c >= 'A' && c <= 'Z') ? (uint8_t)(c | 32u) : c;
    }

#ifdef LEAK_GUARD_LOCAL_POLICY
    if (local_policy(path, buf, low, len, layer) != 0)
        record_incident(ctx, "(redacted)", "local", layer);
#endif

    for (i = 0u; i < n_rules; ++i) {
        if (has_split_substr(low, len, GENERIC_RULES[i].a, GENERIC_RULES[i].b)) {
            char msg[128];
            snprintf(msg, sizeof(msg), "%s in %s layer", GENERIC_RULES[i].label, layer);
            record_incident(ctx, path, "pattern", msg);
            break;
        }
    }

    if (has_aws_key(buf, len)) {
        char msg[96];
        snprintf(msg, sizeof(msg), "aws_access_key in %s layer", layer);
        record_incident(ctx, path, "credential", msg);
    }

    if (is_printable_text(buf, len)) {
        scan_emails(ctx, path, buf, len, layer);
    }
    free(low);
}

static int b64_val(uint8_t c) {
    if (c >= 'A' && c <= 'Z') return (int)(c - 'A');
    if (c >= 'a' && c <= 'z') return (int)(c - 'a' + 26);
    if (c >= '0' && c <= '9') return (int)(c - '0' + 52);
    if (c == '+' || c == '-') return 62;
    if (c == '/' || c == '_') return 63;
    return -1;
}

static void scan_base64_chunks(GuardCtx *ctx, const char *path, const uint8_t *buf, size_t len) {
    size_t i = 0u;
    while (i < len) {
        size_t start, digits_end, run_len;
        if (b64_val(buf[i]) < 0) { i++; continue; }
        start = i;
        while (i < len && b64_val(buf[i]) >= 0) i++;
        digits_end = i;
        while (i < len && buf[i] == '=') i++;
        run_len = digits_end - start;
        if (run_len < 24u) continue;
        {
            size_t cap = (run_len * 3u) / 4u + 4u;
            uint8_t *dec = (uint8_t *)malloc(cap);
            size_t phase;
            if (!dec) { fprintf(stderr, "FATAL: out of memory in base64 decoder\n"); exit(2); }
            for (phase = 0u; phase < 4u && phase < run_len; ++phase) {
                size_t out = 0u, k;
                uint32_t acc = 0u;
                int bits = 0;
                for (k = start + phase; k < digits_end; ++k) {
                    int v = b64_val(buf[k]);
                    acc = (acc << 6u) | (uint32_t)v;
                    bits += 6;
                    if (bits >= 8) {
                        bits -= 8;
                        dec[out++] = (uint8_t)((acc >> (unsigned)bits) & 0xffu);
                    }
                }
                if (out >= 16u && is_printable_text(dec, out)) {
                    scan_layer(ctx, path, dec, out, "base64");
                }
            }
            free(dec);
        }
    }
}

static void scan_buffer(GuardCtx *ctx, const char *path, const uint8_t *buf, size_t len) {
    scan_layer(ctx, path, buf, len, "raw");
    scan_base64_chunks(ctx, path, buf, len);
}

static int has_suffix_ci(const char *s, const char *suf) {
    return ends_with_ci(s, strlen(s), suf);
}

static void check_filename_policy(GuardCtx *ctx, const char *rel, const char *base, int depth, int is_dir) {
    if (base[0] == '.') {
        int allowed = 0;
        if (depth == 0) {
            if (is_dir && strcmp(base, ".github") == 0) allowed = 1;
            else if (!is_dir && strcmp(base, ".gitignore") == 0) allowed = 1;
        }
        if (!allowed) record_incident(ctx, rel, "policy", "disallowed hidden dotfile or dotdir");
    }
    if (!is_dir) {
        if (has_suffix_ci(base, ".py") ||
             has_suffix_ci(base, ".pyc") || has_suffix_ci(base, ".pyo")) {
            record_incident(ctx, rel, "policy", "unexpected Python source or bytecode");
        }
    }
    scan_layer(ctx, rel, (const uint8_t *)rel, strlen(rel), "path");
}

static int cmp_strptr(const void *a, const void *b) {
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static void scan_file(GuardCtx *ctx, const char *full, const char *rel, const struct stat *st) {
    FILE *fp;
    uint8_t *buf;
    size_t sz, got;

    if (st->st_size < 0 || (uint64_t)st->st_size > MAX_FILE_BYTES) {
        record_incident(ctx, rel, "form", "file exceeds maximum scan size");
        return;
    }
    sz = (size_t)st->st_size;
    fp = fopen(full, "rb");
    if (!fp) { record_incident(ctx, rel, "io", "cannot open file"); return; }
    buf = (uint8_t *)malloc(sz > 0u ? sz : 1u);
    if (!buf) { fclose(fp); fprintf(stderr, "FATAL: out of memory reading %s\n", rel); exit(2); }
    got = sz > 0u ? fread(buf, 1u, sz, fp) : 0u;
    fclose(fp);
    if (got != sz) { free(buf); record_incident(ctx, rel, "io", "short read"); return; }
    ctx->files_scanned++;
    scan_buffer(ctx, rel, buf, sz);
    free(buf);
}

static void walk_tree(GuardCtx *ctx, const char *root, const char *rel_dir, int depth) {
    char dir_path[PATH_MAX];
    DIR *dir;
    struct dirent *ent;
    char **names = NULL;
    size_t n_names = 0u, cap = 0u, i;

    if (rel_dir[0] == '\0') snprintf(dir_path, sizeof(dir_path), "%s", root);
    else snprintf(dir_path, sizeof(dir_path), "%s/%s", root, rel_dir);

    dir = opendir(dir_path);
    if (!dir) { record_incident(ctx, rel_dir[0] ? rel_dir : ".", "io", "cannot open directory"); return; }

    while ((ent = readdir(dir)) != NULL) {
        char *copy;
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
        if (depth == 0 && strcmp(ent->d_name, ".git") == 0) continue;
        if (n_names == cap) {
            size_t ncap = cap ? cap * 2u : 32u;
            char **tmp = (char **)realloc(names, ncap * sizeof(char *));
            if (!tmp) { closedir(dir); fprintf(stderr, "FATAL: out of memory\n"); exit(2); }
            names = tmp; cap = ncap;
        }
        copy = (char *)malloc(strlen(ent->d_name) + 1u);
        if (!copy) { closedir(dir); fprintf(stderr, "FATAL: out of memory\n"); exit(2); }
        strcpy(copy, ent->d_name);
        names[n_names++] = copy;
    }
    closedir(dir);

    if (n_names > 1u) qsort(names, n_names, sizeof(char *), cmp_strptr);

    for (i = 0u; i < n_names; ++i) {
        char full[PATH_MAX], rel[PATH_MAX];
        struct stat st;
        int n1, n2;

        if (rel_dir[0] == '\0') n1 = snprintf(rel, sizeof(rel), "%s", names[i]);
        else n1 = snprintf(rel, sizeof(rel), "%s/%s", rel_dir, names[i]);
        n2 = snprintf(full, sizeof(full), "%s/%s", root, rel);
        if (n1 < 0 || (size_t)n1 >= sizeof(rel) || n2 < 0 || (size_t)n2 >= sizeof(full)) {
            record_incident(ctx, names[i], "form", "path exceeds PATH_MAX");
            free(names[i]);
            continue;
        }
        if (lstat(full, &st) != 0) { record_incident(ctx, rel, "io", "lstat failed"); free(names[i]); continue; }
        if (S_ISLNK(st.st_mode)) { record_incident(ctx, rel, "form", "symlink is forbidden"); free(names[i]); continue; }
        if ((st.st_mode & (S_ISUID | S_ISGID | 01000u | S_IWOTH)) != 0u) {
            record_incident(ctx, rel, "mode", "unsafe setuid/setgid/sticky/world-writable mode");
        }
        if (S_ISDIR(st.st_mode)) {
            check_filename_policy(ctx, rel, names[i], depth, 1);
            walk_tree(ctx, root, rel, depth + 1);
        } else if (S_ISREG(st.st_mode)) {
            check_filename_policy(ctx, rel, names[i], depth, 0);
            scan_file(ctx, full, rel, &st);
        } else {
            record_incident(ctx, rel, "form", "special file is forbidden");
        }
        free(names[i]);
    }
    free(names);
}

static int test_public_names(int *passed) {
    char buf[192];
    GuardCtx tctx;
    /* Public platform names are ordinary text. No prefix or extension may
     * exempt an adjacent hazard from either the content or path check. */
    {
        static const char *const names[] = { "CUDA", "CUDA-Q", "cudaq", "CuDa" };
        size_t test;
        for (test = 0u; test < sizeof names / sizeof names[0]; ++test) {
            memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
            snprintf(buf, sizeof(buf), "%s.md", names[test]);
            check_filename_policy(&tctx, buf, buf, 0, 0);
            scan_buffer(&tctx, "example.md", (const uint8_t *)names[test], strlen(names[test]));
            if (tctx.incidents != 0u) { fprintf(stderr, "SELF-TEST FAIL: public platform\n"); return 0; }

            snprintf(buf, sizeof(buf), "%s%s%s.txt", names[test], "Cu", "Bin");
            check_filename_policy(&tctx, buf, buf, 0, 0);
            if (tctx.incidents != 1u) { fprintf(stderr, "SELF-TEST FAIL: mixed path\n"); return 0; }
            ++*passed;
            scan_buffer(&tctx, "example.md", (const uint8_t *)buf, strlen(buf));
            if (tctx.incidents != 2u) { fprintf(stderr, "SELF-TEST FAIL: mixed text\n"); return 0; }
            ++*passed;
        }
    }

    {
        static const char *const code[] = { "memcpy", "wmemcpy", "__builtin_memcpy", "strcmp", "-mcpu" };
        size_t k;
        for (k = 0u; k < sizeof code / sizeof code[0]; ++k) {
            size_t pos = code[k][0] == '-' ? 1u : 0u;
            size_t len = strlen(code[k]);
            while (pos < len) {
                if (!public_code_token((const uint8_t *)code[k], len, pos++)) return 0;
            }
            snprintf(buf, sizeof buf, "prefix%s", code[k]);
            if (public_code_token((const uint8_t *)buf, strlen(buf), 7u)) return 0;
            snprintf(buf, sizeof buf, "%s_extra", code[k]);
            if (public_code_token((const uint8_t *)buf, strlen(buf), 1u)) return 0;
        }
    }

    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof buf, "\"\\n%s\\ndef f():\" -mcpu=cortex-m4 memcpy(x,y,n); strcmp(x,y);", "@cudaq.kernel");
    scan_buffer(&tctx, "source.c", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents) { fprintf(stderr, "SELF-TEST FAIL: source syntax\n"); return 0; }
    scan_buffer(&tctx, "note.md", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents != 1u) { fprintf(stderr, "SELF-TEST FAIL: non-source text\n"); return 0; }
    ++*passed;
    snprintf(buf, sizeof buf, "n%s", "@cudaq.kernel");
    scan_buffer(&tctx, "source.c", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents != 2u) { fprintf(stderr, "SELF-TEST FAIL: mailbox\n"); return 0; }
    ++*passed;
    snprintf(buf, sizeof buf, "\"\\n%s\\ndef f():\" %s%s", "@cudaq.kernel", "tester@", "example.org");
    scan_buffer(&tctx, "source.c", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents != 3u) { fprintf(stderr, "SELF-TEST FAIL: adjacent mailbox\n"); return 0; }
    ++*passed;
    return 1;
}

static int run_self_test(void) {
    char buf[128];
    GuardCtx tctx;
    int passed = 0;

    /* 1. Private host path */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "build=%s%sdev/work", "/ho", "me/");
    scan_buffer(&tctx, "selftest/path.txt", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: host path\n"); return 0; }
    passed++;

    /* 2. Base64-encoded private host path */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "blob=%s%s", "L2hvbWUvZGV2L3ByaXZh", "dGUvZmlsZS50eHQ=");
    scan_buffer(&tctx, "selftest/b64.txt", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: base64 host path\n"); return 0; }
    passed++;

    /* 3. Fake credential prefix */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "token=%s%s0123456789abcdef0123456789abcdef0123", "gh", "p_");
    scan_buffer(&tctx, "selftest/token.txt", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: credential token\n"); return 0; }
    passed++;

    /* 4. Fake PEM private key header */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "-----%s%s-----", "BEGIN PRI", "VATE KEY");
    scan_buffer(&tctx, "selftest/key.pem", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: private key header\n"); return 0; }
    passed++;

    /* 5. Disallowed Python filename */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "scripts/helper.%s", "py");
    check_filename_policy(&tctx, buf, buf + 8, 1, 0);
    if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: python filename\n"); return 0; }
    passed++;

    /* 6. Unexpected non-public email address */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "author: %s%s", "tester@", "example.org");
    scan_buffer(&tctx, "selftest/email.txt", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: unexpected email\n"); return 0; }
    passed++;

    /* The same restriction applies to nested packages and bytecode. */
    {
        const char *names[] = {"check.PY", "sample.pyc", "sample.pyo"};
        size_t test;
        for (test = 0; test < sizeof names / sizeof names[0]; ++test) {
            memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
            snprintf(buf, sizeof(buf), "certificates/example/%s", names[test]);
            check_filename_policy(&tctx, buf, names[test], 2, 0);
            if (tctx.incidents == 0u) { fprintf(stderr, "SELF-TEST FAIL: nested script\n"); return 0; }
            passed++;
        }
    }

    /* A device name or device object is disallowed in both paths and content. */
    {
        const char *const prefix[] = { "Sm", "sM_", "CU" };
        const char *const suffix[] = { "75", "75", "bIn" };
        size_t test;
        for (test = 0u; test < sizeof prefix / sizeof prefix[0]; ++test) {
            memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
            snprintf(buf, sizeof(buf), "check-%s%s.txt", prefix[test], suffix[test]);
            scan_buffer(&tctx, "selftest/target.txt", (const uint8_t *)buf, strlen(buf));
            if (tctx.incidents != 1u) { fprintf(stderr, "SELF-TEST FAIL: target text\n"); return 0; }
            passed++;
            memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
            check_filename_policy(&tctx, buf, buf, 0, 0);
            if (tctx.incidents != 1u) { fprintf(stderr, "SELF-TEST FAIL: target name\n"); return 0; }
            passed++;
        }
    }

    if (!test_public_names(&passed)) return 0;

    /* Positive controls (clean public text must report 0 incidents) */
    memset(&tctx, 0, sizeof(tctx)); tctx.silent = 1;
    snprintf(buf, sizeof(buf), "Public contact: contact@copull.ai (ISO C99 + Lean 4.36.0)\n"
             "NVIDIA CUDA-Q, @cudaq.kernel, <cudaq.h>, OpenQASM 3.0");
    scan_buffer(&tctx, "selftest/clean.md", (const uint8_t *)buf, strlen(buf));
    if (tctx.incidents != 0u) { fprintf(stderr, "SELF-TEST FAIL: clean control flagged\n"); return 0; }

    printf("leak_guard self-test: PASS (%d/26 synthetic hazards blocked, clean controls accepted)\n", passed);
    return 1;
}

int main(int argc, char **argv) {
    const char *root = ".";
    int do_self_test = 0, i;
    GuardCtx ctx;

    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--self-test") == 0) do_self_test = 1;
        else if (strcmp(argv[i], "--root") == 0 && i + 1 < argc) root = argv[++i];
        else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            printf("Usage: leak_guard [--self-test] [--root DIR]\n");
            return 0;
        } else {
            fprintf(stderr, "Unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    if (do_self_test && !run_self_test()) return 2;

    memset(&ctx, 0, sizeof(ctx));
    walk_tree(&ctx, root, "", 0);
    printf("leak_guard scan: %zu files checked, %zu incidents\n", ctx.files_scanned, ctx.incidents);
    return ctx.incidents == 0u ? 0 : 2;
}
