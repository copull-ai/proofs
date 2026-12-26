/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
/*
 * Trismegistus Crystal Elegance Scorer (ISO C99 + POSIX.1-2008 driver for a Lean 4.36.0 Kernel AST
 * & Generated-C Probe). Temporary directories are created under $TMPDIR (default /tmp).
 *
 * Computes a deterministic, gaming-resistant 100.0-point Elegance Score (SSS / SS / S / A / B / C)
 * directly from the compiled Lean 4.36.0 .olean Expr DAG, generated C99 scalar ABI (`lean -c`),
 * and lexical option hygiene, outputting positive `+X.X pt` distillation quests for agents.
 *
 * Build:
 *   cc -std=c99 -D_XOPEN_SOURCE=700 -pedantic-errors -O2 -Wall -Wextra -Werror \
 *      -Wconversion -Wsign-conversion elegance_score.c -lm -o elegance_score
 */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <math.h>
#include <poll.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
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
    if (n < 0 || (size_t)n >= cap) die_msg("temporary directory path too long");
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

static double now_monotonic_sec(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0.0;
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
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

/* ==================== Lexical Option Hygiene Analyzer ==================== */

typedef struct {
    int has_max_heartbeats;
    int has_max_rec_depth;
    int dup_options;
    int mid_file_options;
    int linter_suppressions;
} LexMetrics;

static int is_ident_char(unsigned char c) {
    return isalnum(c) || c == '_' || c == '\'';
}

static int is_decl_starter(const char *tok) {
    static const char *const S[] = {
        "namespace", "section", "def", "abbrev", "theorem", "lemma",
        "example", "structure", "inductive", "class", "instance",
        "mutual", "private", "protected", "noncomputable", "open",
        "export", "universe", "variable", "end", NULL
    };
    size_t i;
    for (i = 0u; S[i] != NULL; ++i) {
        if (strcmp(tok, S[i]) == 0) return 1;
    }
    return 0;
}

static int next_code_tok(const uint8_t *src, size_t len, size_t *pos,
                         int *prev_ident, int allow_dots, char out_tok[128]) {
    int block_depth = 0;
    size_t i = *pos;
    while (i < len) {
        unsigned char c = src[i];
        unsigned char next = (i + 1u < len) ? src[i + 1u] : 0u;
        if (block_depth > 0) {
            if (c == '/' && next == '-') { block_depth++; i += 2u; }
            else if (c == '-' && next == '/') { block_depth--; i += 2u; }
            else i++;
            *prev_ident = 0;
            continue;
        }
        if (c == '/' && next == '-') { block_depth = 1; i += 2u; *prev_ident = 0; continue; }
        if (c == '-' && next == '-') {
            i += 2u;
            while (i < len && src[i] != '\n') i++;
            *prev_ident = 0;
            continue;
        }
        if (c == 'r' && !(*prev_ident) && (next == '#' || next == '"')) {
            size_t hashes = 0u, j = i + 1u;
            while (j < len && src[j] == '#') { hashes++; j++; }
            if (j < len && src[j] == '"') {
                j++;
                while (j < len) {
                    if (src[j] == '"') {
                        size_t k = 0u;
                        while (k < hashes && j + 1u + k < len && src[j + 1u + k] == '#') k++;
                        if (k == hashes) { j += 1u + hashes; break; }
                    }
                    j++;
                }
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
        if (c == 0xc2u && (next == 0xabu || next == 0xbbu)) { i += 2u; *prev_ident = 0; continue; }
        if (is_ident_char(c)) {
            size_t tlen = 0u;
            while (i < len) {
                unsigned char tc = src[i];
                unsigned char tn = (i + 1u < len) ? src[i + 1u] : 0u;
                if (tc == 0xc2u && (tn == 0xabu || tn == 0xbbu)) { i += 2u; continue; }
                if (is_ident_char(tc) || (allow_dots && tc == '.')) {
                    if (tlen + 1u < 128u) out_tok[tlen++] = (char)tc;
                    i++;
                } else break;
            }
            out_tok[tlen] = '\0';
            *prev_ident = 1;
            *pos = i;
            return 1;
        }
        if (c == '@') {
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

static LexMetrics analyze_lexical(const uint8_t *src, size_t len) {
    LexMetrics m;
    size_t pos = 0u;
    int prev_ident = 0, seen_decl = 0;
    StrList seen_opts = {NULL, 0u, 0u};
    char tok[128];
    memset(&m, 0, sizeof(m));

    while (next_code_tok(src, len, &pos, &prev_ident, 0, tok) > 0) {
        if (strcmp(tok, "set_option") == 0) {
            char opt[128], val[128];
            size_t k;
            if (next_code_tok(src, len, &pos, &prev_ident, 1, opt) <= 0) break;
            if (strstr(opt, "maxHeartbeats") != NULL || strcmp(opt, "synthInstance.maxSize") == 0)
                m.has_max_heartbeats = 1;
            if (strstr(opt, "maxRecDepth") != NULL)
                m.has_max_rec_depth = 1;
            if (seen_decl) m.mid_file_options++;
            for (k = 0u; k < seen_opts.len; ++k) {
                if (strcmp(seen_opts.items[k], opt) == 0) { m.dup_options++; break; }
            }
            sl_push_unique(&seen_opts, opt);
            if (strncmp(opt, "linter.", 7u) == 0) {
                size_t save_pos = pos;
                int save_prev = prev_ident;
                if (next_code_tok(src, len, &pos, &prev_ident, 0, val) > 0 && strcmp(val, "false") == 0) {
                    m.linter_suppressions++;
                } else {
                    pos = save_pos;
                    prev_ident = save_prev;
                }
            }
        } else if (tok[0] == '@' || is_decl_starter(tok)) {
            seen_decl = 1;
        }
    }
    sl_free(&seen_opts);
    return m;
}

/* ==================== Generated C99 (`lean -c`) Scalar Purity Analyzer ==================== */

typedef struct {
    size_t scalar_candidates;
    size_t scalar_clean;
    size_t once_thunks;
    size_t unproved_scalar_exports;
} CMetrics;

static int is_scalar_c_sig_prefix(const char *line) {
    static const char *const PREF[] = {
        "LEAN_EXPORT uint8_t l_",
        "LEAN_EXPORT uint16_t l_",
        "LEAN_EXPORT uint32_t l_",
        "LEAN_EXPORT uint64_t l_",
        NULL
    };
    size_t i;
    for (i = 0u; PREF[i] != NULL; ++i) {
        if (strncmp(line, PREF[i], strlen(PREF[i])) == 0) return 1;
    }
    return 0;
}

static void analyze_generated_c(const char *c_text, CMetrics *cm) {
    const char *p = c_text;
    cm->scalar_candidates = 0u;
    cm->scalar_clean = 0u;
    cm->once_thunks = 0u;

    while (*p) {
        const char *nl = strchr(p, '\n');
        size_t llen = nl ? (size_t)(nl - p) : strlen(p);
        char line[1024];
        size_t cpy = llen < sizeof(line) - 1u ? llen : sizeof(line) - 1u;
        memcpy(line, p, cpy);
        line[cpy] = '\0';

        if (strstr(line, "lean_uint64_once(") != NULL ||
            strstr(line, "lean_uint32_once(") != NULL ||
            strstr(line, "lean_uint16_once(") != NULL ||
            strstr(line, "lean_uint8_once(") != NULL) {
            cm->once_thunks++;
        }

        if (is_scalar_c_sig_prefix(line) &&
            strstr(line, "___boxed") == NULL &&
            strstr(line, "___closed__") == NULL &&
            strchr(line, ';') == NULL &&
            strchr(line, '{') != NULL) {
            int has_boxed_arg = (strstr(line, "lean_object*") != NULL);
            int dirty_body = has_boxed_arg;
            int brace_depth = 0;
            const char *q = p;
            for (; *q; ++q) {
                if (*q == '{') brace_depth++;
                else if (*q == '}') {
                    brace_depth--;
                    if (brace_depth == 0) { q++; break; }
                }
            }
            if (!dirty_body) {
                size_t blen = (size_t)(q - p);
                char *body = (char *)xmalloc(blen + 1u);
                memcpy(body, p, blen);
                body[blen] = '\0';
                if (strstr(body, "lean_object*") != NULL ||
                    strstr(body, "lean_alloc_ctor") != NULL ||
                    strstr(body, "lean_inc") != NULL ||
                    strstr(body, "lean_dec") != NULL ||
                    strstr(body, "lean_nat_") != NULL ||
                    strstr(body, "lean_int_") != NULL ||
                    strstr(body, "_once(") != NULL) {
                    dirty_body = 1;
                }
                free(body);
            }
            cm->scalar_candidates++;
            if (!dirty_body) cm->scalar_clean++;
            p = q;
            continue;
        }
        if (!nl) break;
        p = nl + 1;
    }
}

/* ==================== Subprocess Runner ==================== */

typedef struct {
    int exit_code;
    char *out;
    char *err;
} ProcRes;

static void proc_free(ProcRes *r) {
    free(r->out);
    free(r->err);
    r->out = r->err = NULL;
}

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

static ProcRes run_cmd(char *const argv[], const char *lean_path) {
    int out_p[2], err_p[2];
    pid_t pid;
    ProcRes res;
    size_t out_len = 0u, out_cap = 1u, err_len = 0u, err_cap = 1u;
    struct pollfd fds[2];
    int open_cnt = 2, status = 0;

    res.exit_code = 127;
    res.out = xstrdup("");
    res.err = xstrdup("");

    if (pipe(out_p) != 0 || pipe(err_p) != 0) die_msg("pipe failed");
    pid = fork();
    if (pid < 0) die_msg("fork failed");
    if (pid == 0) {
        int dn = open("/dev/null", O_RDONLY);
        if (dn >= 0) { dup2(dn, STDIN_FILENO); close(dn); }
        dup2(out_p[1], STDOUT_FILENO);
        dup2(err_p[1], STDERR_FILENO);
        close(out_p[0]); close(out_p[1]);
        close(err_p[0]); close(err_p[1]);
        if (lean_path) setenv("LEAN_PATH", lean_path, 1);
        execvp(argv[0], argv);
        _exit(127);
    }
    close(out_p[1]);
    close(err_p[1]);
    fds[0].fd = out_p[0]; fds[0].events = POLLIN;
    fds[1].fd = err_p[0]; fds[1].events = POLLIN;
    while (open_cnt > 0) {
        int pr = poll(fds, 2, -1);
        int k;
        if (pr < 0) { if (errno == EINTR) continue; break; }
        for (k = 0; k < 2; ++k) {
            if (fds[k].fd < 0) continue;
            if (fds[k].revents & (POLLIN | POLLHUP | POLLERR)) {
                char tmp[4096];
                ssize_t r = read(fds[k].fd, tmp, sizeof(tmp));
                if (r > 0) {
                    if (k == 0) append_buf(&res.out, &out_len, &out_cap, tmp, (size_t)r);
                    else append_buf(&res.err, &err_len, &err_cap, tmp, (size_t)r);
                } else {
                    close(fds[k].fd);
                    fds[k].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) break;
    }
    res.exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : 128;
    return res;
}

/* ==================== Lean 4.36.0 Kernel AST ScoreProbe ==================== */

static void write_score_probe(FILE *fp, const char *stem, const StrList *explicit_roots) {
    size_t i;
    fprintf(fp,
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
        "partial def exprDagNodes (e : Expr) : Nat := Id.run do\n"
        "  let mut seen : Std.HashSet UInt64 := {}\n"
        "  let mut st : Array Expr := #[e]\n"
        "  let mut cnt : Nat := 0\n"
        "  while !st.isEmpty do\n"
        "    let cur := st.back!\n"
        "    st := st.pop\n"
        "    let h := cur.hash\n"
        "    if seen.contains h then continue\n"
        "    seen := seen.insert h\n"
        "    cnt := cnt + 1\n"
        "    match cur with\n"
        "    | .app f a => st := (st.push f).push a\n"
        "    | .lam _ t b _ => st := (st.push t).push b\n"
        "    | .forallE _ t b _ => st := (st.push t).push b\n"
        "    | .letE _ t v b _ => st := ((st.push t).push v).push b\n"
        "    | .mdata _ b => st := st.push b\n"
        "    | .proj _ _ b => st := st.push b\n"
        "    | _ => pure ()\n"
        "  return cnt\n\n"
        "def xrayUnusedHyps (type value : Expr) : MetaM Nat :=\n"
        "  forallTelescope type fun xs concl => do\n"
        "    let body := (mkAppN value xs).headBeta\n"
        "    let mut unused := 0\n"
        "    for i in [0:xs.size] do\n"
        "      let x := xs[i]!\n"
        "      let ty ← inferType x\n"
        "      if ← isProp ty then\n"
        "        let fv := x.fvarId!\n"
        "        let mut dep := body.containsFVar fv || concl.containsFVar fv\n"
        "        for j in [i+1:xs.size] do\n"
        "          if (← inferType xs[j]!).containsFVar fv then dep := true\n"
        "        if !dep then unused := unused + 1\n"
        "    return unused\n\n"
        "def countPassThroughDataBinders (type : Expr) : MetaM Nat :=\n"
        "  forallTelescope type fun xs concl => do\n"
        "    let mut pass := 0\n"
        "    for i in [0:xs.size] do\n"
        "      let x := xs[i]!\n"
        "      let ty ← inferType x\n"
        "      if !(← isProp ty) && !(← isClass? ty).isSome then\n"
        "        let fv := x.fvarId!\n"
        "        let mut used := concl.containsFVar fv\n"
        "        for j in [i+1:xs.size] do\n"
        "          if (← inferType xs[j]!).containsFVar fv then used := true\n"
        "        if !used then pass := pass + 1\n"
        "    return pass\n\n"
        "partial def splitConjuncts (e : Expr) : Array Expr :=\n"
        "  match e.consumeMData with\n"
        "  | .app (.app (.const `And _) a) b => splitConjuncts a ++ splitConjuncts b\n"
        "  | other => #[other]\n\n"
        "def checkRootConjCohesion (ownSet : NameSet) (type : Expr) : MetaM Bool :=\n"
        "  forallTelescope type fun _ concl => do\n"
        "    let parts := splitConjuncts concl\n"
        "    if parts.size <= 1 then return true\n"
        "    let mut sets : Array NameSet := #[]\n"
        "    for p in parts do\n"
        "      let mut s : NameSet := {}\n"
        "      for c in p.getUsedConstants do\n"
        "        if ownSet.contains c then s := s.insert c\n"
        "      sets := sets.push s\n"
        "    let mut unionPrev : NameSet := sets[0]!\n"
        "    for k in [1:sets.size] do\n"
        "      let cur := sets[k]!\n"
        "      if !unionPrev.isEmpty && !cur.isEmpty then\n"
        "        let mut shared := false\n"
        "        for n in cur.toList do\n"
        "          if unionPrev.contains n then shared := true\n"
        "        if !shared then return false\n"
        "      for n in cur.toList do unionPrev := unionPrev.insert n\n"
        "    return true\n\n"
        "def instLvl (lps : List Name) (e : Expr) : Expr :=\n"
        "  e.instantiateLevelParams lps ((List.range lps.length).map fun i => Level.param (Name.mkNum `_u i))\n\n"
        "def isWordType (e : Expr) : Bool :=\n"
        "  let cs := e.getUsedConstants\n"
        "  cs.contains `UInt64 || cs.contains `UInt32 || cs.contains `UInt16 || cs.contains `UInt8\n\n"
        "#eval show MetaM Unit from do\n"
        "  let env ← getEnv\n"
        "  let some idx := env.getModuleIdx? `%s | throwError \"module not found\"\n",
        stem, stem);

    fprintf(fp, "  let explicitRoots : Array Name := #[");
    for (i = 0u; i < explicit_roots->len; ++i) {
        if (i > 0u) fprintf(fp, ", ");
        fprintf(fp, "`%s", explicit_roots->items[i]);
    }
    fprintf(fp, "]\n");

    fprintf(fp,
        "  let mut ownSet : NameSet := {}\n"
        "  let mut userThms : Array Name := #[]\n"
        "  let mut userDefs : Array Name := #[]\n"
        "  let mut dirtyAxiomDecls : Nat := 0\n"
        "  for (name, c) in env.constants.map₁.toList do\n"
        "    if env.getModuleIdxFor? name != some idx then continue\n"
        "    ownSet := ownSet.insert name\n"
        "    let axs ← Lean.collectAxioms name\n"
        "    if !axs.isEmpty then dirtyAxiomDecls := dirtyAxiomDecls + 1\n"
        "    let user := privateToUserName name\n"
        "    if user.isInternalDetail then continue\n"
        "    if (← findDeclarationRanges? name).isNone then continue\n"
        "    if env.isProjectionFn name || isAuxRecursor env name || isNoConfusion env name || isInductSynthAux env user then continue\n"
        "    match c with\n"
        "    | .thmInfo _ => userThms := userThms.push name\n"
        "    | .defnInfo _ => userDefs := userDefs.push name\n"
        "    | _ => pure ()\n"
        "  let mut indeg : NameMap Nat := {}\n"
        "  for n in userThms ++ userDefs do\n"
        "    if let some c := env.find? n then\n"
        "      let mut seenD : NameSet := {}\n"
        "      for d in depsOf c do\n"
        "        if d != n && ownSet.contains d && !seenD.contains d then\n"
        "          seenD := seenD.insert d\n"
        "          indeg := indeg.insert d ((indeg.find? d |>.getD 0) + 1)\n"
        "  let roots : Array Name := if !explicitRoots.isEmpty then explicitRoots else\n"
        "    let pubSinks := userThms.filter fun n => !isPrivateName n && (indeg.find? n |>.getD 0) == 0\n"
        "    if !pubSinks.isEmpty then pubSinks else userThms.filter fun n => !isPrivateName n\n"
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
        "  let totalUser := userThms.size + userDefs.size\n"
        "  let mut deadCount := 0\n"
        "  let mut unusedHyps := 0\n"
        "  let mut dupCount := 0\n");
    fprintf(fp,
        "  let mut thmBuckets : Std.HashMap UInt64 (Array Expr) := {}\n"
        "  let mut defBuckets : Std.HashMap UInt64 (Array (Expr × Expr)) := {}\n"
        "  let mut proofDagTotal := 0\n"
        "  let mut maxSingleThmDag := 0\n"
        "  let mut internalEdges := 0\n"
        "  let mut unprovedWordDefs := 0\n"
        "  for n in userThms do\n"
        "    if !reach.contains n then deadCount := deadCount + 1\n"
        "    if let some (.thmInfo t) := env.find? n then\n"
        "      let u ← try xrayUnusedHyps t.type t.value catch _ => pure 0\n"
        "      unusedHyps := unusedHyps + u\n"
        "      let nt := instLvl t.levelParams t.type\n"
        "      let h := nt.hash\n"
        "      let arr := thmBuckets.getD h #[]\n"
        "      if arr.any (fun x => x == nt) then dupCount := dupCount + 1\n"
        "      else thmBuckets := thmBuckets.insert h (arr.push nt)\n"
        "      let vn := exprDagNodes t.value\n"
        "      proofDagTotal := proofDagTotal + vn\n"
        "      if vn > maxSingleThmDag then maxSingleThmDag := vn\n"
        "      internalEdges := internalEdges + (indeg.find? n |>.getD 0)\n"
        "  for n in userDefs do\n"
        "    if !reach.contains n then deadCount := deadCount + 1\n"
        "    if let some (.defnInfo v) := env.find? n then\n"
        "      let nt := instLvl v.levelParams v.type\n"
        "      let nv := instLvl v.levelParams v.value\n"
        "      let h := mixHash nt.hash nv.hash\n"
        "      let arr := defBuckets.getD h #[]\n"
        "      if arr.any (fun (a, b) => a == nt && b == nv) then dupCount := dupCount + 1\n"
        "      else defBuckets := defBuckets.insert h (arr.push (nt, nv))\n"
        "      proofDagTotal := proofDagTotal + exprDagNodes v.value\n"
        "      let idg := indeg.find? n |>.getD 0\n"
        "      internalEdges := internalEdges + idg\n"
        "      if !isPrivateName n && isWordType v.type && idg == 0 && !roots.contains n then\n"
        "        unprovedWordDefs := unprovedWordDefs + 1\n"
        "  let mut rootTypeDag := 0\n"
        "  let mut passThrough := 0\n"
        "  let mut disjointConjRoots := 0\n"
        "  for r in roots do\n"
        "    if let some c := env.find? r then\n"
        "      rootTypeDag := rootTypeDag + exprDagNodes c.type\n"
        "      let pt ← try countPassThroughDataBinders c.type catch _ => pure 0\n"
        "      passThrough := passThrough + pt\n"
        "      let coh ← try checkRootConjCohesion ownSet c.type catch _ => pure true\n"
        "      if !coh then disjointConjRoots := disjointConjRoots + 1\n"
        "  IO.println s!\"SCORE_METRICS totalUser={totalUser} thms={userThms.size} defs={userDefs.size} roots={roots.size} dead={deadCount} dirtyAx={dirtyAxiomDecls} unusedHyps={unusedHyps} dups={dupCount} passThrough={passThrough} rootDag={rootTypeDag} proofDag={proofDagTotal} maxThmDag={maxSingleThmDag} edges={internalEdges} disjointConj={disjointConjRoots} unprovedWord={unprovedWordDefs}\"\n");
}

/* ==================== Score Computation & Coaching ==================== */

typedef struct {
    unsigned long total_user, thms, defs, roots, dead, dirty_ax;
    unsigned long unused_hyps, dups, pass_through, root_dag, proof_dag;
    unsigned long max_thm_dag, edges, disjoint_conj, unproved_word;
} KernelMetrics;

static int parse_kv_ulong(const char *line, const char *key, unsigned long *out) {
    char pat[64];
    const char *p;
    snprintf(pat, sizeof(pat), "%s=", key);
    p = strstr(line, pat);
    if (!p) return 0;
    p += strlen(pat);
    *out = strtoul(p, NULL, 10);
    return 1;
}

static int parse_kernel_metrics(const char *out, KernelMetrics *km) {
    const char *line = strstr(out, "SCORE_METRICS ");
    if (!line) return 0;
    memset(km, 0, sizeof(*km));
    return parse_kv_ulong(line, "totalUser", &km->total_user) &&
           parse_kv_ulong(line, "thms", &km->thms) &&
           parse_kv_ulong(line, "defs", &km->defs) &&
           parse_kv_ulong(line, "roots", &km->roots) &&
           parse_kv_ulong(line, "dead", &km->dead) &&
           parse_kv_ulong(line, "dirtyAx", &km->dirty_ax) &&
           parse_kv_ulong(line, "unusedHyps", &km->unused_hyps) &&
           parse_kv_ulong(line, "dups", &km->dups) &&
           parse_kv_ulong(line, "passThrough", &km->pass_through) &&
           parse_kv_ulong(line, "rootDag", &km->root_dag) &&
           parse_kv_ulong(line, "proofDag", &km->proof_dag) &&
           parse_kv_ulong(line, "maxThmDag", &km->max_thm_dag) &&
           parse_kv_ulong(line, "edges", &km->edges) &&
           parse_kv_ulong(line, "disjointConj", &km->disjoint_conj) &&
           parse_kv_ulong(line, "unprovedWord", &km->unproved_word);
}

static double clamp_d(double v, double lo, double hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static const char *rank_badge(double score, unsigned long dirty_ax) {
    if (dirty_ax > 0ul) return "F   [Axiom Contaminated]";
    if (score >= 95.0) return "SSS [Diamond Crystal]";
    if (score >= 90.0) return "SS  [Platinum Crystal]";
    if (score >= 85.0) return "S   [Trismegistus Standard]";
    if (score >= 75.0) return "A   [Solid - Distillable]";
    if (score >= 60.0) return "B   [Heavy - Needs Distillation]";
    return "C   [Brute-Force Draft]";
}

typedef struct {
    double p1_cone, p1, p2_hyp, p2_dup, p2_pass, p2;
    double rho, reuse_ratio, p3, p4_once, p4_scalar, p4_speed, p4, p5, total;
} ScoreBreakdown;

static void print_elegance_report(const char *src_path, size_t lines_cnt, double compile_sec,
                                  const LexMetrics *lm, const CMetrics *cm, const KernelMetrics *km,
                                  const ScoreBreakdown *sb, int json_mode) {
    if (json_mode) {
        printf("{\"file\":\"%s\",\"lines\":%zu,\"score\":%.2f,\"rank\":\"%s\","
               "\"p1_cone_header\":%.2f,\"p2_sharp_unique\":%.2f,\"p3_dag_compression\":%.2f,"
               "\"p4_scalar_speed\":%.2f,\"p5_semantic_bridge\":%.2f,"
               "\"total_user\":%lu,\"roots\":%lu,\"dead\":%lu,\"dups\":%lu,\"unused_hyps\":%lu,"
               "\"rho_dag\":%.2f,\"reuse_ratio\":%.2f,\"scalar_clean\":%zu,\"scalar_total\":%zu,"
               "\"once_thunks\":%zu,\"unproved_word\":%lu,\"compile_sec\":%.2f}\n",
               src_path, lines_cnt, sb->total, rank_badge(sb->total, km->dirty_ax),
               sb->p1, sb->p2, sb->p3, sb->p4, sb->p5,
               km->total_user, km->roots, km->dead, km->dups, km->unused_hyps,
               sb->rho, sb->reuse_ratio, cm->scalar_clean, cm->scalar_candidates,
               cm->once_thunks, km->unproved_word, compile_sec);
        return;
    }
    printf("========================================================================\n");
    printf("ELEGANCE %5.1f / 100.0  %s\n", sb->total, rank_badge(sb->total, km->dirty_ax));
    printf("Source : %s (%zu lines, %.2fs, %lu decls -> %lu roots)\n",
           src_path, lines_cnt, compile_sec, km->total_user, km->roots);
    printf("------------------------------------------------------------------------\n");
    printf("  [P1] Cone & Header Purity   : %5.1f / 25.0  (dead=%lu/%lu, maxHB=%d, dupOpt=%d)\n",
           sb->p1, km->dead, km->total_user, lm->has_max_heartbeats, lm->dup_options + lm->mid_file_options);
    printf("  [P2] Sharp & Zero-Dup       : %5.1f / 25.0  (unusedHyp=%lu, dup=%lu, passThru=%lu)\n",
           sb->p2, km->unused_hyps, km->dups, km->pass_through);
    printf("  [P3] Kernel DAG Compression : %5.1f / 20.0  (proof/stmt DAG=%.1fx, reuse=%.2fx, maxThm=%lu)\n",
           sb->p3, sb->rho, sb->reuse_ratio, km->max_thm_dag);
    printf("  [P4] Scalar M5 & Velocity   : %5.1f / 15.0  (scalarC=%zu/%zu, once=%zu, time=%.2fs)\n",
           sb->p4, cm->scalar_clean, cm->scalar_candidates, cm->once_thunks, compile_sec);
    printf("  [P5] Semantic Bridge Unity  : %5.1f / 15.0  (dirtyAx=%lu, disjointAnd=%lu, unprovedM5=%lu)\n",
           sb->p5, km->dirty_ax, km->disjoint_conj, km->unproved_word);
    if (sb->total >= 99.0) return;
    printf("  --- Positive Upgrade Quests (+pts to reach SSS Diamond) ---\n");
    if (lm->has_max_heartbeats || lm->has_max_rec_depth)
        printf("  +%.1f pt: Distill slow steps so default heartbeats (200k) & recDepth suffice\n",
               (lm->has_max_heartbeats ? 5.0 : 0.0) + (lm->has_max_rec_depth ? 2.5 : 0.0));
    if (lm->dup_options > 0 || lm->mid_file_options > 0)
        printf("  +2.5 pt: Consolidate `set_option` once at the very top of the file\n");
    if (km->dead > 0ul)
        printf("  +%.1f pt: Prune %lu unreachable helper declaration(s) outside the root cone\n",
               15.0 - sb->p1_cone, km->dead);
    if (km->unused_hyps > 0ul)
        printf("  +%.1f pt: Strengthen %lu theorem(s) by dropping unused hypothesis binders\n",
               10.0 - sb->p2_hyp, km->unused_hyps);
    if (km->dups > 0ul)
        printf("  +%.1f pt: Unify %lu alpha-equivalent duplicate theorem/definition(s)\n",
               10.0 - sb->p2_dup, km->dups);
    if (km->pass_through > 0ul)
        printf("  +%.1f pt: Remove %lu unused pass-through parameter(s) from root theorem statements\n",
               5.0 - sb->p2_pass, km->pass_through);
    if (20.0 - sb->p3 >= 0.8)
        printf("  +%.1f pt: Compress proof DAG (%.1fx -> <=14x) via polymorphic M1 / Collider witness reuse\n",
               20.0 - sb->p3, sb->rho);
    if (cm->once_thunks > 0u)
        printf("  +%.1f pt: Replace %zu closed function constant(s) with immediate literals + `rfl` (`0` once-thunks)\n",
               3.0 - sb->p4_once, cm->once_thunks);
    if (cm->scalar_candidates > cm->scalar_clean)
        printf("  +%.1f pt: Unbox %zu dirty word kernel(s) so generated C has `0` `lean_object*`\n",
               5.0 - sb->p4_scalar, cm->scalar_candidates - cm->scalar_clean);
    if (7.0 - sb->p4_speed >= 0.5)
        printf("  +%.1f pt: Accelerate verification (%.2fs -> <=1.8s) via unboxed `UInt64` SWAR / `rfl`\n",
               7.0 - sb->p4_speed, compile_sec);
    if (km->unproved_word > 0ul)
        printf("  +%.1f pt: Connect %lu exported word kernel(s) (`indeg=0`) to a soundness theorem\n",
               (double)km->unproved_word * 2.5 <= 10.0 ? (double)km->unproved_word * 2.5 : 10.0, km->unproved_word);
    if (km->disjoint_conj > 0ul)
        printf("  +%.1f pt: Replace %lu side-by-side `And` root(s) with a unified M4+M5->M7 implication\n",
               (double)km->disjoint_conj * 3.0, km->disjoint_conj);
}

static int score_one_lean_file(const char *lean_bin, const char *src_path,
                               const StrList *explicit_roots, int json_mode,
                               double *out_score) {
    size_t slen = 0u, clen = 0u, lines_cnt = 1u, k;
    uint8_t *raw = read_file_all(src_path, &slen);
    uint8_t *c_raw;
    LexMetrics lm;
    CMetrics cm;
    KernelMetrics km;
    ScoreBreakdown sb;
    char tmp_tpl[PATH_MAX];
    char *work;
    char *lean_arg, *src_arg;
    const char *base, *dot;
    char stem[256];
    char olean_p[PATH_MAX], c_p[PATH_MAX], probe_p[PATH_MAX];
    char *argv_c[8];
    char *argv_p[3];
    ProcRes pc, pp;
    FILE *pfp;
    double t0, compile_sec, p1_opt, p3_comp, p3_reuse, p5_ax, p5_bridge;

    if (!raw) {
        fprintf(stderr, "STOP cannot read %s\n", src_path);
        return 1;
    }
    for (k = 0u; k < slen; ++k) {
        if (raw[k] == '\n') lines_cnt++;
    }
    lm = analyze_lexical(raw, slen);
    free(raw);

    base = strrchr(src_path, '/');
    base = base ? base + 1 : src_path;
    dot = strrchr(base, '.');
    if (!dot || (size_t)(dot - base) >= sizeof(stem)) die_msg("invalid .lean filename");
    memcpy(stem, base, (size_t)(dot - base));
    stem[dot - base] = '\0';

    make_tmp_template(tmp_tpl, sizeof(tmp_tpl), "trism-escore-XXXXXX");
    work = mkdtemp(tmp_tpl);
    if (!work) die_msg("mkdtemp failed");
    snprintf(olean_p, sizeof(olean_p), "%s/%s.olean", work, stem);
    snprintf(c_p, sizeof(c_p), "%s/%s.c", work, stem);
    snprintf(probe_p, sizeof(probe_p), "%s/ScoreProbe.lean", work);

    /* exec() takes mutable argv strings: pass private copies instead of casting away const. */
    lean_arg = xstrdup(lean_bin);
    src_arg = xstrdup(src_path);
    argv_c[0] = lean_arg;
    argv_c[1] = "-j1";
    argv_c[2] = "-o";
    argv_c[3] = olean_p;
    argv_c[4] = "-c";
    argv_c[5] = c_p;
    argv_c[6] = src_arg;
    argv_c[7] = NULL;

    t0 = now_monotonic_sec();
    pc = run_cmd(argv_c, NULL);
    compile_sec = now_monotonic_sec() - t0;
    if (pc.exit_code != 0) {
        fprintf(stderr, "STOP Lean 4.36.0 compile failed for %s:\n%s%s\n", src_path, pc.out, pc.err);
        proc_free(&pc);
        free(lean_arg);
        free(src_arg);
        unlink(olean_p);
        unlink(c_p);
        rmdir(work);
        return 1;
    }
    proc_free(&pc);

    memset(&cm, 0, sizeof(cm));
    c_raw = read_file_all(c_p, &clen);
    if (c_raw) {
        analyze_generated_c((const char *)c_raw, &cm);
        free(c_raw);
    }

    pfp = fopen(probe_p, "wb");
    if (!pfp) die_msg("cannot write ScoreProbe.lean");
    write_score_probe(pfp, stem, explicit_roots);
    fclose(pfp);

    argv_p[0] = lean_arg;
    argv_p[1] = probe_p;
    argv_p[2] = NULL;
    pp = run_cmd(argv_p, work);
    free(lean_arg);
    free(src_arg);

    unlink(probe_p);
    unlink(olean_p);
    unlink(c_p);
    rmdir(work);

    if (pp.exit_code != 0 || !parse_kernel_metrics(pp.out, &km)) {
        fprintf(stderr, "STOP ScoreProbe failed for %s:\n%s%s\n", src_path, pp.out, pp.err);
        proc_free(&pp);
        return 1;
    }
    proc_free(&pp);

    memset(&sb, 0, sizeof(sb));
    p1_opt = 10.0;
    if (lm.has_max_heartbeats) p1_opt -= 5.0;
    if (lm.has_max_rec_depth) p1_opt -= 2.5;
    if (lm.dup_options > 0 || lm.mid_file_options > 0) p1_opt -= 2.5;
    if (lm.linter_suppressions > 0) p1_opt -= 1.5 * (double)lm.linter_suppressions;
    p1_opt = clamp_d(p1_opt, 0.0, 10.0);

    if (km.total_user == 0ul) {
        sb.p1_cone = 15.0;
    } else {
        double reach_frac = (double)(km.total_user - (km.dead <= km.total_user ? km.dead : km.total_user)) /
                            (double)km.total_user;
        sb.p1_cone = 15.0 * reach_frac * reach_frac;
    }
    sb.p1 = p1_opt + sb.p1_cone;

    sb.p2_hyp = clamp_d(10.0 - 3.5 * (double)km.unused_hyps, 0.0, 10.0);
    sb.p2_dup = (km.total_user == 0ul) ? 10.0 : clamp_d(10.0 * (1.0 - 4.0 * ((double)km.dups / (double)km.total_user)), 0.0, 10.0);
    sb.p2_pass = clamp_d(5.0 - 2.0 * (double)km.pass_through, 0.0, 5.0);
    sb.p2 = sb.p2_hyp + sb.p2_dup + sb.p2_pass;

    sb.rho = (double)km.proof_dag / (double)(km.root_dag > 0ul ? km.root_dag : 1ul);
    p3_comp = (sb.rho <= 14.0) ? 12.0 : clamp_d(12.0 / (1.0 + log(sb.rho / 14.0) / 2.6), 1.0, 12.0);
    {
        unsigned long internal_cnt = km.total_user > km.roots ? (km.total_user - km.roots) : 0ul;
        if (internal_cnt == 0ul) {
            sb.reuse_ratio = 2.0;
            p3_reuse = 8.0;
        } else {
            sb.reuse_ratio = (double)km.edges / (double)internal_cnt;
            p3_reuse = clamp_d(8.0 * (sb.reuse_ratio / 1.75), 1.5, 8.0);
        }
        if (km.max_thm_dag > 2500ul) {
            double mega_pen = clamp_d(log((double)km.max_thm_dag / 2500.0) * 1.5, 0.0, 3.0);
            p3_reuse = clamp_d(p3_reuse - mega_pen, 0.5, 8.0);
        }
    }
    sb.p3 = p3_comp + p3_reuse;

    sb.p4_once = (cm.once_thunks == 0u) ? 3.0 : clamp_d(3.0 - 1.5 * (double)cm.once_thunks, 0.0, 3.0);
    sb.p4_scalar = (cm.scalar_candidates > 0u) ? 5.0 * ((double)cm.scalar_clean / (double)cm.scalar_candidates) : 4.2;
    sb.p4_speed = (compile_sec <= 1.8) ? 7.0 : clamp_d(7.0 / (1.0 + log(compile_sec / 1.8) / 2.2), 0.5, 7.0);
    sb.p4 = sb.p4_once + sb.p4_scalar + sb.p4_speed;

    p5_ax = (km.dirty_ax == 0ul) ? 5.0 : 0.0;
    p5_bridge = 10.0;
    if (km.disjoint_conj > 0ul) p5_bridge -= 3.0 * (double)km.disjoint_conj;
    if (km.unproved_word > 0ul) p5_bridge -= 2.5 * (double)km.unproved_word;
    sb.p5 = p5_ax + clamp_d(p5_bridge, 0.0, 10.0);

    sb.total = sb.p1 + sb.p2 + sb.p3 + sb.p4 + sb.p5;
    if (km.dirty_ax > 0ul) sb.total = clamp_d(sb.total - 40.0, 0.0, 59.9);
    if (out_score) *out_score = sb.total;
    print_elegance_report(src_path, lines_cnt, compile_sec, &lm, &cm, &km, &sb, json_mode);
    return 0;
}

static void find_default_lean(char out_bin[PATH_MAX]) {
    const char *home = getenv("HOME");
    if (home) {
        int n = snprintf(out_bin, PATH_MAX, "%s/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean", home);
        if (n > 0 && (size_t)n < PATH_MAX && access(out_bin, X_OK) == 0) return;
    }
    strcpy(out_bin, "lean");
}

int main(int argc, char **argv) {
    int json_mode = 0;
    StrList roots = {NULL, 0u, 0u};
    StrList files = {NULL, 0u, 0u};
    char lean_bin[PATH_MAX];
    int i, rc = 0;
    double sum = 0.0;
    size_t cnt = 0u;

    find_default_lean(lean_bin);

    for (i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) {
            json_mode = 1;
        } else if (strcmp(argv[i], "--root") == 0 && i + 1 < argc) {
            sl_push_unique(&roots, argv[++i]);
        } else if (strcmp(argv[i], "--lean") == 0 && i + 1 < argc) {
            strncpy(lean_bin, argv[++i], sizeof(lean_bin) - 1u);
            lean_bin[sizeof(lean_bin) - 1u] = '\0';
        } else if (strcmp(argv[i], "--help") == 0 || strcmp(argv[i], "-h") == 0) {
            printf("Usage: elegance_score [--json] [--lean PATH] [--root THM ...] FILE.lean [FILE2.lean ...]\n");
            sl_free(&roots);
            sl_free(&files);
            return 0;
        } else {
            sl_push(&files, argv[i]);
        }
    }

    if (files.len == 0u) {
        fprintf(stderr, "Usage: elegance_score [--json] [--lean PATH] [--root THM ...] FILE.lean [FILE2.lean ...]\n");
        sl_free(&roots);
        sl_free(&files);
        return 2;
    }

    for (cnt = 0u; cnt < files.len; ++cnt) {
        double sc = 0.0;
        if (score_one_lean_file(lean_bin, files.items[cnt], &roots, json_mode, &sc) != 0) {
            rc = 1;
        } else {
            sum += sc;
        }
    }

    if (!json_mode && files.len > 1u && rc == 0) {
        printf("========================================================================\n");
        printf("COHORT AVERAGE ELEGANCE: %5.1f / 100.0 across %zu crystals\n",
               sum / (double)files.len, files.len);
    }

    sl_free(&roots);
    sl_free(&files);
    return rc;
}
