/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Portable ISO C99 checker for the Lean-generated kernel slices embedded in the
 * C99 programs in certificates/ and pure-math/c99/. Standard C library only.
 *
 * A slice starts at an empty or static inline definition of LEAN_EXPORT or at
 *   / * Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) * /
 * (written here with spaces inside the comment delimiters) and ends at the next
 * line beginning with "#pragma GCC diagnostic pop". It consists of
 *   1. a freestanding prolog that stands in for the Lean runtime header (fixed-width
 *      primitives such as lean_uint64_add; everything up to the first line beginning
 *      with "#pragma GCC diagnostic push"), which this tool does not examine, and
 *   2. forward declarations and function definitions whose first token is a linkage
 *      macro COPULL_Q_<symbol> or LEAN_EXPORT itself.
 * For every such definition this tool requires that the text obtained by replacing
 * the linkage macro with LEAN_EXPORT occurs, line for line from the signature to the
 * closing brace, in one of the given `lean -c` outputs. After the prolog nothing but
 * preprocessor lines, blank lines, those declarations and those definitions may occur.
 *
 * Build:
 *   cc -std=c99 -pedantic-errors -O2 -Wall -Wextra -Werror slice_verbatim.c -o slice_verbatim
 *
 * Usage (from the repository root; the generated names of private functions contain the
 * module name, so the module root must be the directory of the proof):
 *   lean --root=pure-math/proof -o /tmp/Knuth.olean -c /tmp/Knuth.c pure-math/proof/Knuth.lean
 *   ./slice_verbatim pure-math/c99/knuth_torus_cert.c /tmp/Knuth.c
 *   ./slice_verbatim --self-test
 *
 * Exit status: 0 when every embedded definition is verbatim, 1 otherwise, 2 on usage
 * or input errors.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SLICE_MARK "/* Lean 4.36.0 Unmodified Scalar Slice (lean -c verbatim function bodies) */"
#define SLICE_PUSH "#pragma GCC diagnostic push"
#define SLICE_POP "#pragma GCC diagnostic pop"
#define LINK_PREFIX "COPULL_Q_"
#define GEN_PREFIX "LEAN_EXPORT "
#define MAX_GENERATED 8u

typedef struct {
    char *text;    /* owned buffer; every line is NUL-terminated in place */
    char **line;   /* owned array of pointers into text */
    size_t count;
} Lines;

typedef struct {
    size_t regions;
    size_t functions;
    size_t body_lines;
    size_t declarations;
    size_t failures;
} Tally;

static void lines_free(Lines *ls) {
    free(ls->text);
    free(ls->line);
    ls->text = NULL;
    ls->line = NULL;
    ls->count = 0u;
}

/* Split an owned NUL-terminated buffer into lines ('\n' or "\r\n" ends a line). */
static int lines_split(char *text, size_t len, Lines *out) {
    size_t n = 1u, i, k = 0u;
    for (i = 0u; i < len; ++i) {
        if (text[i] == '\n') ++n;
    }
    out->text = text;
    out->line = (char **)malloc(n * sizeof(char *));
    if (!out->line) return -1;
    out->line[k++] = text;
    for (i = 0u; i < len; ++i) {
        if (text[i] == '\n') {
            text[i] = '\0';
            if (i > 0u && text[i - 1u] == '\r') text[i - 1u] = '\0';
            out->line[k++] = text + i + 1u;
        }
    }
    out->count = k;
    return 0;
}

static int lines_from_string(const char *s, Lines *out) {
    size_t len = strlen(s);
    char *copy = (char *)malloc(len + 1u);
    if (!copy) return -1;
    memcpy(copy, s, len + 1u);
    if (lines_split(copy, len, out) != 0) {
        free(copy);
        out->text = NULL;
        return -1;
    }
    return 0;
}

static int lines_from_file(const char *path, Lines *out) {
    FILE *f = fopen(path, "rb");
    char *buf = NULL;
    size_t cap = 0u, len = 0u;
    out->text = NULL;
    out->line = NULL;
    out->count = 0u;
    if (!f) return -1;
    for (;;) {
        size_t got;
        if (cap - len < 65536u) {
            size_t ncap = cap ? cap * 2u : 131072u;
            char *nbuf = (char *)realloc(buf, ncap + 1u);
            if (!nbuf) { free(buf); fclose(f); return -1; }
            buf = nbuf;
            cap = ncap;
        }
        got = fread(buf + len, 1u, cap - len, f);
        len += got;
        if (got == 0u) break;
    }
    if (ferror(f)) { free(buf); fclose(f); return -1; }
    fclose(f);
    if (!buf) return -1;
    buf[len] = '\0';
    if (lines_split(buf, len, out) != 0) { free(buf); out->text = NULL; return -1; }
    return 0;
}

static int starts_with(const char *s, const char *prefix) {
    return strncmp(s, prefix, strlen(prefix)) == 0;
}

static int ends_with_char(const char *s, char c) {
    size_t n = strlen(s);
    return n > 0u && s[n - 1u] == c;
}

/* Net brace depth change of one line. Generated kernel code contains no string or
   character literal with a brace; a literal would only make the check stricter. */
static long brace_delta(const char *s) {
    long d = 0;
    for (; *s; ++s) {
        if (*s == '{') ++d;
        else if (*s == '}') --d;
    }
    return d;
}

/* Index one past the last line of the definition starting at `head`, or 0 if the
   braces do not close before `limit`. */
static size_t definition_end(const Lines *ls, size_t head, size_t limit) {
    long depth = brace_delta(ls->line[head]);
    size_t i = head;
    while (depth > 0) {
        ++i;
        if (i >= limit) return 0u;
        depth += brace_delta(ls->line[i]);
    }
    return depth == 0 ? i + 1u : 0u;
}

/* Does the definition cert[head, end) occur in `gen` with LEAN_EXPORT as its linkage? */
static int occurs_in(const Lines *cert, size_t head, size_t end, const Lines *gen) {
    const char *sig = strchr(cert->line[head], ' ');
    size_t glen = strlen(GEN_PREFIX), p;
    if (!sig) return 0;
    ++sig;
    for (p = 0u; p < gen->count; ++p) {
        size_t k;
        if (!starts_with(gen->line[p], GEN_PREFIX)) continue;
        if (strcmp(gen->line[p] + glen, sig) != 0) continue;
        if (gen->count - p < end - head) continue;
        for (k = 1u; k < end - head; ++k) {
            if (strcmp(gen->line[p + k], cert->line[head + k]) != 0) break;
        }
        if (k == end - head) return 1;
    }
    return 0;
}

static void report_line(const char *label, const char *what, size_t line_no, const char *text) {
    fprintf(stderr, "%s:%lu: %s: %.100s\n", label, (unsigned long)line_no, what, text);
}

#define DIRECT_MARK "#define LEAN_EXPORT static inline"
#define EXTERNAL_MARK "#define LEAN_EXPORT"

static int direct_marker(const char *s) {
    return !strcmp(s, DIRECT_MARK) || !strcmp(s, EXTERNAL_MARK);
}

/* Check one region cert[start, stop): `start` is the marker line, `stop` the pop line. */
static void check_region(const char *label, const Lines *cert, size_t start, size_t stop,
                         const Lines *gens, size_t n_gens, Tally *t) {
    const int direct = direct_marker(cert->line[start]);
    const char *prefix = direct ? GEN_PREFIX : LINK_PREFIX;
    size_t i = start + 1u;
    while (i < stop && !starts_with(cert->line[i], SLICE_PUSH)) ++i;
    if (i >= stop) {
        report_line(label, "slice has no diagnostic push line after its prolog", start + 1u, cert->line[start]);
        ++t->failures;
        return;
    }
    while (i < stop) {
        const char *s = cert->line[i];
        if (s[0] == '\0' || s[0] == '#') { ++i; continue; }
        if (!direct && starts_with(s, LINK_PREFIX) && ends_with_char(s, ';')) { ++t->declarations; ++i; continue; }
        if (starts_with(s, prefix) && ends_with_char(s, '{')) {
            size_t end = definition_end(cert, i, stop), g;
            int found = 0;
            if (end == 0u) {
                report_line(label, "unterminated definition", i + 1u, s);
                ++t->failures;
                return;
            }
            for (g = 0u; g < n_gens && !found; ++g) found = occurs_in(cert, i, end, &gens[g]);
            if (!found) {
                report_line(label, "definition is not verbatim in the given lean -c output", i + 1u, s);
                ++t->failures;
            }
            ++t->functions;
            t->body_lines += end - i;
            i = end;
            continue;
        }
        report_line(label, "unexpected line inside slice", i + 1u, s);
        ++t->failures;
        ++i;
    }
}

static void check_certifier(const char *label, const Lines *cert,
                            const Lines *gens, size_t n_gens, Tally *t) {
    size_t i = 0u;
    while (i < cert->count) {
        if (strcmp(cert->line[i], SLICE_MARK) == 0 || direct_marker(cert->line[i])) {
            size_t before = t->functions;
            size_t j = i + 1u;
            while (j < cert->count && !starts_with(cert->line[j], SLICE_POP)) ++j;
            if (j >= cert->count) {
                report_line(label, "slice has no diagnostic pop line", i + 1u, cert->line[i]);
                ++t->failures;
                return;
            }
            ++t->regions;
            check_region(label, cert, i, j, gens, n_gens, t);
            if (t->functions == before && t->failures == 0u) {
                report_line(label, "no definitions in slice", i + 1u, cert->line[i]);
                ++t->failures;
            }
            i = j;
        }
        ++i;
    }
}

static int self_test_case(const char *cert_text, const char *gen_text,
                          size_t want_functions, size_t want_failures) {
    Lines cert, gen;
    Tally t;
    int ok;
    memset(&t, 0, sizeof(t));
    if (lines_from_string(cert_text, &cert) != 0) return 0;
    if (lines_from_string(gen_text, &gen) != 0) { lines_free(&cert); return 0; }
    check_certifier("self-test", &cert, &gen, 1u, &t);
    ok = (t.functions == want_functions) && ((t.failures != 0u) == (want_failures != 0u));
    lines_free(&cert);
    lines_free(&gen);
    return ok;
}

/* Run one self-test case on the slice text `head` followed by `tail`. */
static int self_test_join(const char *head, const char *tail, const char *gen_text,
                          size_t want_functions, size_t want_failures) {
    char buf[1024];
    size_t hl = strlen(head), tl = strlen(tail);
    if (hl + tl + 1u > sizeof(buf)) return 0;
    memcpy(buf, head, hl);
    memcpy(buf + hl, tail, tl + 1u);
    return self_test_case(buf, gen_text, want_functions, want_failures);
}

static int self_test(void) {
    static const char GEN[] =
        "LEAN_EXPORT uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x;\n}\n}\n"
        "LEAN_EXPORT uint64_t l_g(uint64_t x){\n{\nreturn l_f(x);\n}\n}\n";
    static const char HEAD[] =
        SLICE_MARK "\n#define SHIM 1\n" SLICE_PUSH "\n"
        "COPULL_Q_l_f uint64_t l_f(uint64_t x);\n";
    static const char GOOD[] =
        "COPULL_Q_l_f uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x;\n}\n}\n"
        "COPULL_Q_l_g uint64_t l_g(uint64_t x){\n{\nreturn l_f(x);\n}\n}\n" SLICE_POP "\n";
    static const char DIRECT[] =
        DIRECT_MARK "\n" SLICE_PUSH "\n"
        GEN_PREFIX "uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x;\n}\n}\n" SLICE_POP "\n";
    static const char EDITED[] =
        "COPULL_Q_l_f uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x + 1;\n}\n}\n" SLICE_POP "\n";
    static const char EXTRA[] =
        "COPULL_Q_l_f uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x;\n}\n}\n"
        "static uint64_t extra(void) { return 0; }\n" SLICE_POP "\n";
    static const char OPEN[] =
        "COPULL_Q_l_f uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x;\n}\n" SLICE_POP "\n";
    int ok = 1;
    fputs("self-test: the five rejected cases print their diagnostics on stderr\n", stdout);
    ok = ok && self_test_join(HEAD, GOOD, GEN, 2u, 0u);
    ok = ok && self_test_case(DIRECT, GEN, 1u, 0u);
    ok = ok && self_test_case(EXTERNAL_MARK "\n" SLICE_PUSH "\n"
            GEN_PREFIX "uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x;\n}\n}\n" SLICE_POP "\n",
            GEN, 1u, 0u);
    ok = ok && self_test_case(EXTERNAL_MARK "\n" SLICE_PUSH "\n"
            GEN_PREFIX "uint64_t l_f(uint64_t x){\n_start:\n{\nreturn x + 1;\n}\n}\n" SLICE_POP "\n",
            GEN, 1u, 1u);
    ok = ok && self_test_case(DIRECT_MARK "\n" SLICE_PUSH "\n" SLICE_POP "\n", GEN, 0u, 1u);
    ok = ok && self_test_join(HEAD, EDITED, GEN, 1u, 1u);
    ok = ok && self_test_join(HEAD, EXTRA, GEN, 1u, 1u);
    ok = ok && self_test_join(HEAD, OPEN, GEN, 0u, 1u);
    fputs(ok ? "self-test ok: 2 accepted, 4 rejected as intended\n" : "self-test FAILED\n", stdout);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    Lines cert;
    Lines gens[MAX_GENERATED];
    Tally t;
    size_t n_gens, g;
    int rc = 0;
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) return self_test();
    if (argc < 3 || (size_t)(argc - 2) > MAX_GENERATED) {
        fprintf(stderr, "usage: %s CERTIFIER.c LEAN_C_OUTPUT.c [LEAN_C_OUTPUT.c ...]\n"
                        "       %s --self-test\n", argv[0], argv[0]);
        return 2;
    }
    n_gens = (size_t)(argc - 2);
    memset(&t, 0, sizeof(t));
    if (lines_from_file(argv[1], &cert) != 0) {
        fprintf(stderr, "cannot read %s\n", argv[1]);
        return 2;
    }
    for (g = 0u; g < n_gens; ++g) {
        if (lines_from_file(argv[2u + g], &gens[g]) != 0) {
            fprintf(stderr, "cannot read %s\n", argv[2u + g]);
            n_gens = g;
            rc = 2;
            break;
        }
    }
    if (rc == 0) {
        check_certifier(argv[1], &cert, gens, n_gens, &t);
        if (t.regions == 0u) {
            fprintf(stderr, "%s: no embedded slice found\n", argv[1]);
            rc = 1;
        } else if (t.failures != 0u) {
            fprintf(stderr, "%s: %lu problem(s)\n", argv[1], (unsigned long)t.failures);
            rc = 1;
        } else {
            printf("ok  %s  %lu slice(s), %lu definitions (%lu lines) verbatim, %lu forward declarations\n",
                   argv[1], (unsigned long)t.regions, (unsigned long)t.functions,
                   (unsigned long)t.body_lines, (unsigned long)t.declarations);
        }
    }
    for (g = 0u; g < n_gens; ++g) lines_free(&gens[g]);
    lines_free(&cert);
    return rc;
}
