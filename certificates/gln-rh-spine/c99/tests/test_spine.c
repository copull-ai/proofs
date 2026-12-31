/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi
 * https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Run from the package directory with a fresh .test-output directory.
 * The command driver, parsers and search are exactly the production code.
 */
#define SPINE_LIBRARY
#include "../ndjson_spine_extractor.c"

#define SCRATCH ".test-output/tmp"
#define PACKED ".test-output/graph.csr"
#define WITNESS_FILE ".test-output/paths.tsv"
#define OWNERS "tests/manifest.tsv"
#define PORT_FILE "tests/ports.tsv"
#define UNIT_FILE "tests/units.tsv"
#define GRAPH_FILE "data/rh.tsv"
#define GOAL_NAME "GaussianFoundations.Main.riemann"
#define INPUT "--graph", GRAPH_FILE
#define GOAL "--root", GOAL_NAME, "--mode", "value", "--terminals", "data/endpoints.tsv"
#define WHERE "--catalog", "data/rh30.tsv", "--units", "data/units.tsv", "--sources", "data/sources.tsv"
#define AUDIT(m,u,p) "audit", "--manifest", m, "--units", u, "--ports", p
#define PROFILE(a,b,d) "profile", "--columns", a, "--queries", b, "--codes", d
#define UNIT_ARGS "--units","data/units.tsv","--fixed-after","29"
#define CUT_ARGS "--keep-core","--cost","link"
#define PIN_RH "2d34c4f7c4f2595fd16ddd258736e55ab429362b296139ecc9eb78b567bcce28"
#define PIN_SIG "8c3382dc36744217db00a70eb7a78920ea85a3b56b31e0b0226f2d6be511ce55"
#define PIN_SUB "c47099c98abdf67674e4f5f5374afc4f7f14b297697f0ecf0a7e1895e75209f6"
#define PIN_SMALL "f28acbca85c560cb3bbefc99a267c4b1273977b67cb57b51eadda2c919e17068"
#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "failure at %d: %s\n", __LINE__, #expr); exit(EXIT_FAILURE); \
} } while (0)
#define RUN(code,part,...) do { \
    char *args[] = {"test", __VA_ARGS__}; \
    command(__LINE__, (code), (part), NULL, (int)(sizeof args / sizeof args[0]), args); \
} while (0)
#define EXACT(path,...) do { \
    char *args[] = {"test", __VA_ARGS__}; \
    command(__LINE__, 0, "", (path), (int)(sizeof args / sizeof args[0]), args); \
} while (0)
enum { FIXTURE_LIMIT = 256 * 1024 };

static char *read_bytes(FILE *in, size_t *len)
{
    char *text = (char *)malloc(FIXTURE_LIMIT + 1u);
    size_t size;
    CHECK(text != NULL && in != NULL);
    size = fread(text, 1, FIXTURE_LIMIT, in);
    CHECK(!ferror(in) && feof(in) && fclose(in) == 0);
    text[size] = '\0';
    if (len != NULL) *len = size;
    return text;
}

static char *data_file(const char *path, size_t *bytes)
{
    return read_bytes(fopen(path, "rb"), bytes);
}

static void identical(const char *a, const char *b)
{
    size_t x, y;
    char *first = data_file(a, &x), *second = data_file(b, &y);
    CHECK(x == y && memcmp(first, second, x) == 0);
    free(first);
    free(second);
}

static void command(int line, int expected, const char *part, const char *exact,
                    int argc, char **argv)
{
    Context c = {0};
    char *output;
    int actual;
    c.report = tmpfile();
    CHECK(c.report != NULL);
    c.errors = c.report;
    actual = execute(&c, argc, argv);
    release(&c);
    CHECK(fflush(c.report) == 0 && fseek(c.report, 0, SEEK_SET) == 0);
    output = read_bytes(c.report, NULL);
    if (actual != expected || strstr(output, part) == NULL) {
        fprintf(stderr, "line %d, wanted %d and '%s', got %d and '%s'\n",
                line, expected, part, actual, output);
        exit(EXIT_FAILURE);
    }
    if (exact != NULL) {
        char *gold = data_file(exact, NULL);
        CHECK(same(output, gold));
        free(gold);
    }
    free(output);
}

static void fixture(const void *p, size_t bytes)
{
    FILE *f = fopen(SCRATCH, "wb");
    CHECK(f != NULL && fwrite(p, 1, bytes, f) == bytes && fclose(f) == 0);
}

static void write_text(const char *p)
{
    fixture(p, strlen(p));
}

static void rewrite(const char *path, const char *old, const char *replacement)
{
    char *text = data_file(path, NULL);
    const char *hit = strstr(text, old);
    FILE *f;
    size_t count;
    CHECK(hit != NULL);
    count = (size_t)(hit - text);
    f = fopen(SCRATCH, "wb");
    CHECK(f != NULL && fwrite(text, 1, count, f) == count);
    CHECK(fputs(replacement, f) >= 0 && fputs(hit + strlen(old), f) >= 0);
    CHECK(fclose(f) == 0);
    free(text);
}

static void digest_test(void)
{
    Digest d = initial_digest();
    char hex[65];
    unsigned i;
    finish_digest(&d, hex);
    CHECK(same(hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"));
    d = initial_digest();
    absorb(&d, "abc", 3);
    finish_digest(&d, hex);
    CHECK(same(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
    d = initial_digest();
    for (i = 0; i < 1000000; ++i) absorb(&d, "a", 1);
    finish_digest(&d, hex);
    CHECK(same(hex, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"));
}

static void real_spine(void)
{
    RUN(0, PIN_RH, "pack", INPUT, "--output", PACKED);
    RUN(6, "already exists", "pack", INPUT, "--output", PACKED);
    RUN(0, "reachable=686 terminals=18 vertices=30 edges=29 forced=1 omitted=374",
        "spine", INPUT, GOAL, WHERE, "--budget", "30", "--witness", WITNESS_FILE);
    identical("data/paths.tsv", WITNESS_FILE);
    RUN(0, "boundary=8 interior=22", "verify", "--graph", PACKED, GOAL,
        "--witness", "data/paths.tsv", WHERE, "--budget", "30",
        "--pin", PIN_RH, "--objective", "shortest");
    RUN(0, "listed_sources=22 unlisted_sources=8", "spine", INPUT, GOAL, WHERE,
        "--objective", "minimum");
    RUN(4, "OVER_BUDGET", "spine", INPUT, GOAL, "--budget", "29");
    RUN(4, "OVER_BUDGET", "verify", INPUT, "--witness", WITNESS_FILE, "--budget", "29");
    RUN(5, "UNKNOWN", "spine", INPUT, GOAL, "--steps", "28");
    RUN(0, "OPTIMUM", "spine", INPUT, GOAL, "--steps", "29");
    RUN(5, "UNKNOWN", "verify", INPUT, "--witness", WITNESS_FILE, "--steps", "0");
    RUN(2, "wrong requested root", "verify", INPUT, "--witness", WITNESS_FILE,
        "--root", "GaussianFoundations.Join.weilBound");
    RUN(2, "wrong requested mode", "verify", INPUT, "--witness", WITNESS_FILE,
        "--mode", "type");
    RUN(2, "wrong requested objective", "verify", INPUT, "--witness", WITNESS_FILE,
        "--objective", "minimum");
    write_text(GOAL_NAME);
    RUN(2, "wrong requested endpoints", "verify", INPUT, "--witness", WITNESS_FILE,
        "--terminals", SCRATCH);
    RUN(0, "vertices=1 edges=0", "spine", INPUT, "--root", GOAL_NAME,
        "--terminals", SCRATCH, "--steps", "0");
    rewrite(GRAPH_FILE, "\t3384\n", "\t3383\n");
    rewrite(SCRATCH, "e\t2\t4\tvalue\n", "");
    RUN(3, "UNREACHABLE", "spine", "--graph", SCRATCH, GOAL);
    RUN(2, "fingerprint", "verify", "--graph", SCRATCH, "--witness", WITNESS_FILE);
    rewrite(GRAPH_FILE, "\t3384\n", "\t3385\n");
    rewrite(SCRATCH, "e\t1\t2\tvalue\n", "e\t1\t2\tvalue\ne\t1\t5\tvalue\n");
    RUN(0, "forced=0 omitted=375", "spine", "--graph", SCRATCH, GOAL);
    RUN(2, "fingerprint", "verify", "--graph", SCRATCH, "--witness", WITNESS_FILE);
    RUN(2, "pin", "fingerprint", "--graph", SCRATCH, "--pin", PIN_RH);
    rewrite(GRAPH_FILE, "Other.1153\n", "Unselected\n");
    RUN(2, "fingerprint", "verify", "--graph", SCRATCH, "--witness", WITNESS_FILE);
    rewrite("data/rh30.tsv", "1292907\t828983885", "1292907\t1");
    RUN(2, "outside unit", "spine", INPUT, GOAL, "--catalog", SCRATCH,
        "--units", "data/units.tsv");
    rewrite("data/sources.tsv", "\t129\t135\t1\t23", "\t129\t135\t1\t22");
    RUN(2, "omitted edge count", "spine", INPUT, GOAL, "--catalog", "data/rh30.tsv",
        "--units", "data/units.tsv", "--sources", SCRATCH);
    CHECK(remove(PACKED) == 0 && remove(WITNESS_FILE) == 0);
}

static void witnesses(void)
{
    char file[] = "tests/shared.tsv";
    RUN(0, "vertices=4 edges=3", "spine", "--graph", file, "--root", "Root",
        "--terminals", "tests/xy.tsv", "--witness", WITNESS_FILE, "--budget", "4");
    RUN(4, "OVER_BUDGET", "spine", "--graph", file, "--root", "Root",
        "--terminals", "tests/xy.tsv", "--budget", "3");
    RUN(0, "VERIFIED", "verify", "--graph", file, "--witness", WITNESS_FILE);
    rewrite(WITNESS_FILE, "w\t5\t4\t2", "w\t5\t1\t1");
    RUN(2, "nonshortest", "verify", "--graph", file, "--witness", SCRATCH);
    rewrite(WITNESS_FILE, "w\t6\t4", "w\t6\t2");
    RUN(2, "parent or depth", "verify", "--graph", file, "--witness", SCRATCH);
    rewrite(WITNESS_FILE, "w\t1\t0", "w\t1\t4");
    RUN(2, "root must", "verify", "--graph", file, "--witness", SCRATCH);
    rewrite(WITNESS_FILE, "w\t5\t4\t2\t1", "w\t5\t4\t2\t0");
    RUN(2, "terminal count", "verify", "--graph", file, "--witness", SCRATCH);
    rewrite(WITNESS_FILE, "w\t6\t4\t2\t1\tY", "w\t6\t4\t2\t1\tX");
    RUN(2, "name mismatch", "verify", "--graph", file, "--witness", SCRATCH);
    rewrite(WITNESS_FILE, "w\t6", "w\t5");
    RUN(2, "vertex order", "verify", "--graph", file, "--witness", SCRATCH);
    write_text("spine-v1\t" PIN_SMALL "\tvalue\tshortest\t1\t5\t2\n"
               "w\t1\t0\t0\t0\tRoot\nw\t2\t1\t1\t0\tA\nw\t3\t1\t1\t0\tB\n"
               "w\t5\t2\t2\t1\tX\nw\t6\t3\t2\t1\tY\n");
    RUN(2, "not minimum", "verify", "--graph", file, "--witness", SCRATCH);
    rewrite(SCRATCH, "w\t5\t2", "w\t5\t3");
    RUN(2, "missing directed", "verify", "--graph", file, "--witness", SCRATCH);
    RUN(0, "vertices=9 edges=8", "spine", "--graph", "tests/longer.tsv", "--root",
        "Root", "--terminals", "tests/abcd.tsv", "--objective", "shortest");
    RUN(0, "vertices=7 edges=6", "spine", "--graph", "tests/longer.tsv", "--root",
        "Root", "--terminals", "tests/abcd.tsv", "--objective", "minimum");
    CHECK(remove(WITNESS_FILE) == 0);
}

static void provider_tests(void)
{
    RUN(0, "kept=11 cut=1", AUDIT(OWNERS, UNIT_FILE, PORT_FILE));
    RUN(0, "5018c00960220dbd41cc9c6d953f5ea37d9e2b5458430afed6b39a2dea556014",
        "pack", "--manifest", OWNERS, "--output", PACKED);
    RUN(0, "provider=matched", AUDIT(PACKED, UNIT_FILE, PORT_FILE));
    RUN(0, "vertices=6 edges=5", "spine", "--manifest", OWNERS, "--root", "Goal",
        "--terminals", "tests/endpoints.tsv", "--witness", WITNESS_FILE);
    RUN(0, "VERIFIED", "verify", "--manifest", PACKED, "--witness", WITNESS_FILE);
    RUN(0, "Bridge\t3\t2\t1\t0\t2\nGoal\t3\t2\t2\t0\t2\n", "rank", "--manifest", OWNERS,
        "--scope", "statement", "--roots", "tests/roots.tsv");
    write_text("Sim.s:1\r\n");
    RUN(3, "UNREACHABLE", "spine", "--manifest", OWNERS, "--root", "Bridge",
        "--terminals", SCRATCH, "--mode", "value");
    RUN(0, "vertices=2", "spine", "--manifest", OWNERS, "--root", "Bridge",
        "--terminals", SCRATCH, "--mode", "statement");
    RUN(0, "vertices=2", "spine", "--manifest", OWNERS, "--root", "Bridge",
        "--terminals", SCRATCH, "--mode", "type");
    write_text("Sim.n:1");
    RUN(3, "UNREACHABLE", "spine", "--manifest", OWNERS, "--root", "Bridge",
        "--terminals", SCRATCH, "--mode", "statement");
    RUN(0, "vertices=2", "spine", "--manifest", OWNERS, "--root", "Bridge",
        "--terminals", SCRATCH, "--mode", "both");
    rewrite(OWNERS, "Claim\tProof1", "Claim\tProof9");
    RUN(2, "fingerprint", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    RUN(2, "fingerprint", "verify", "--manifest", SCRATCH, "--witness", WITNESS_FILE);
    rewrite(OWNERS, "4294967297", "18446744073709551600");
    RUN(2, "addition overflow", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "4294967397", "4294967307");
    RUN(2, "overlapping extent", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "Mut.right\t1", "Mut.right\t2");
    RUN(2, "split mutual", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "e\t3\t2\tvalue", "e\t3\t12\tvalue");
    RUN(2, "later producer", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "Tree\t1\t8", "Tree\t2\t8");
    RUN(2, "split mutual", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "def\tMut.right", "thm\tMut.right");
    RUN(2, "families", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "ind\tTree\t", "ctor\tTree\t");
    RUN(2, "families", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "Claim\tProof1", "Claim\t-");
    RUN(2, "body", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(OWNERS, "e\t10\t8\ttype", "e\t10\t8\tvalue");
    RUN(2, "fingerprint", AUDIT(SCRATCH, UNIT_FILE, PORT_FILE));
    rewrite(UNIT_FILE, "Sol001\t14", "Sol001\t13");
    RUN(2, "outside unit", AUDIT(OWNERS, SCRATCH, PORT_FILE));
    rewrite(UNIT_FILE, "Sol001\t14\t6\t9", "Sol001\t14\t6\t8");
    RUN(2, "totals", AUDIT(OWNERS, SCRATCH, PORT_FILE));
    CHECK(remove(PACKED) == 0 && remove(WITNESS_FILE) == 0);
}

static void port_mutations(void)
{
    const char *changes[][3] = {
        {"\tClaim\t", "\tFalseClaim\t", "signature"},
        {"u,v\tClaim", "v,u\tClaim", "signature"},
        {"Bridge\tthm\tsafe", "Bridge\tthm\tunsafe", "signature"},
        {"Bridge\tthm", "Bridge\taxiom", "signature"},
        {"10\tcut", "10\tkeep", "signature"},
        {"\tProof1\t-", "\tProof9\t-", "anchor"},
        {"\tProof1\t-", "\tProof1\tProof1", "anchor"},
        {"TW\tFW\tFW", "TW\tFW\t-", "anchor"},
        {"2\t1\t10\tcut", "2\t0\t10\tcut", "wrong provider"},
        {"\tCore.Rule\tthm", "\tCore.Rule\tdef", "signature"},
        {"Proof0\tProof0", "Proof0\t-", "anchor"},
        {"Sim.s:1", "Sim.n:1", "signature"},
        {"p\t2\t1\t8\tkeep\tSim.s:1\tdef\tsafe\tu\tTS\tFS\tFS\n", "", "provider"},
        {"p\t2\t1\t4\tkeep\tMut.right\tdef\tsafe\tu,v\tTRight\tFRight\tFRight\n", "", "provider"},
        {"p\t2\t1\t5\tkeep\tTree\tind\tsafe\tu\tIT\t-\t-\n", "", "provider"},
        {"p\t2\t1\t6\tkeep\tTree.leaf\tctor\tsafe\tu\tITC\t-\t-\n", "", "provider"},
        {"p\t2\t1\t7\tkeep\tTree.rec\trec\tsafe\tu,v\tITR\t-\t-\n", "", "provider"},
        {"p\t2\t1\t10\tcut", "p\t2\t1\t9\tkeep\tSim.n:1\tdef\tsafe\tu\tTN\tFN\tFN\n"
         "p\t2\t1\t10\tcut", "provider"},
        {"TW\tFW\tFW\n", "TW\tFW\tFW\nextra\n", "trailing"},
        {"5018c0", "5018c1", "fingerprint"}
    };
    size_t i;
    for (i = 0; i < sizeof changes / sizeof changes[0]; ++i) {
        rewrite(PORT_FILE, changes[i][0], changes[i][1]);
        RUN(2, changes[i][2], AUDIT(OWNERS, UNIT_FILE, SCRATCH));
    }
}

static void binary_inputs(void)
{
    char *bytes;
    size_t len, i;
    /* Six vertices with a 4-byte root and five one-byte names. */
    const size_t offsets = 24 + 6 * 9 + 9;
    const size_t arcs = offsets + 7 * 8;
    RUN(0, PIN_SMALL, "pack", "--graph", "tests/shared.tsv", "--output", PACKED);
    bytes = data_file(PACKED, &len);
    CHECK(len == arcs + 7 * 5);
    for (i = 0; i < len; ++i) {
        fixture(bytes, i);
        RUN(2, "REJECT", "fingerprint", "--graph", SCRATCH);
    }
    for (i = 0; i < len; ++i) {
        bytes[i] = (char)((unsigned char)bytes[i] ^ 128u);
        fixture(bytes, len);
        RUN(2, "REJECT", "fingerprint", "--graph", SCRATCH, "--pin", PIN_SMALL);
        bytes[i] = (char)((unsigned char)bytes[i] ^ 128u);
    }
    fixture(bytes, len + 1);
    RUN(2, "trailing", "fingerprint", "--graph", SCRATCH);
    bytes[arcs + 5] = bytes[arcs];
    fixture(bytes, len);
    RUN(2, "duplicate", "fingerprint", "--graph", SCRATCH);
    bytes[offsets + 16] = 1;
    fixture(bytes, len);
    RUN(2, "offsets", "fingerprint", "--graph", SCRATCH);
    bytes[33] = 0;
    fixture(bytes, len);
    RUN(2, "field byte", "fingerprint", "--graph", SCRATCH);
    memset(bytes + 29, 255, 4);
    fixture(bytes, len);
    RUN(2, "field length", "fingerprint", "--graph", SCRATCH);
    free(bytes);
    CHECK(remove(PACKED) == 0);
}

static void malformed_inputs(void)
{
    static const char *const invalid[] = {
        "", "graph-v1\t0\t0\n", "graph-v1\t1\t0\n", "graph-v1\t200001\t0\n",
        "graph-v1\t1\t2000001\n", "graph-v1\t1\t0\nv\t1\t1\tthm\tX\n\n",
        "graph-v1\t1\t0\nv\t1\t1\tthm\tX\r", "graph-v1\t1\t0\nv\t1\t1\tthm\t\n",
        "graph-v1\t-1\t0\n", "graph-v1\t+1\t0\n", "graph-v1\t1\t0\textra\n",
        "graph-v1\t1\t0\nv\t0\t1\tthm\tX\n", "graph-v1\t1\t0\nv\t1\t0\tthm\tX\n",
        "graph-v1\t1\t0\nv\t1\t1\tbad\tX\n", "graph-v1\t1\t0\nv\t1\t1\tthm\tX\1\n",
        "graph-v1\t2\t0\nv\t1\t1\tthm\tX\nv\t2\t2\tthm\tX\n",
        "graph-v1\t2\t0\nv\t1\t2\tdef\tX\nv\t2\t2\tdef\tY\n",
        "graph-v1\t1\t1\nv\t1\t1\tthm\tX\ne\t1\t1\tvalue\n",
        "graph-v1\t1\t1\nv\t1\t1\tthm\tX\ne\t1\t2\tvalue\n",
        "graph-v1\t1\t1\nv\t1\t1\tthm\tX\ne\t1\t1\tstatement\n",
        "graph-v1\t1\t0\nv\t1\t1\tthm\tX\ne\t1\t1\ttype\n"
    };
    char long_line[MAX_FIELD + 2];
    const char nul[] = "graph-v1\t1\t0\nv\t1\t1\tthm\tX\0Y\n";
    size_t i;
    for (i = 0; i < sizeof invalid / sizeof invalid[0]; ++i) {
        write_text(invalid[i]);
        RUN(2, "REJECT", "fingerprint", "--graph", SCRATCH);
    }
    fixture(nul, sizeof nul - 1);
    RUN(2, "control", "fingerprint", "--graph", SCRATCH);
    memset(long_line, 'a', sizeof long_line);
    fixture(long_line, sizeof long_line);
    RUN(2, "field too long", "fingerprint", "--graph", SCRATCH);
    rewrite("tests/shared.tsv", "e\t2\t5\tvalue", "e\t2\t1\ttype");
    RUN(2, "cycle across", "fingerprint", "--graph", SCRATCH);
    rewrite("tests/shared.tsv", "e\t2\t5\tvalue", "e\t1\t3\ttype");
    RUN(2, "duplicate", "fingerprint", "--graph", SCRATCH);
    write_text("X\nX\n");
    RUN(2, "duplicate selection", "spine", "--graph", "tests/shared.tsv",
        "--root", "Root", "--terminals", SCRATCH);
    write_text("Absent\n");
    RUN(2, "absent", "spine", INPUT, "--root", GOAL_NAME, "--terminals", SCRATCH);
    write_text("");
    RUN(2, "empty selection", "spine", INPUT, "--root", GOAL_NAME, "--terminals", SCRATCH);
    RUN(2, "option", "spine", INPUT, GOAL, "--root", GOAL_NAME);
    RUN(2, "not applicable", "fingerprint", INPUT, "--budget", "30");
    RUN(2, "number", "spine", INPUT, GOAL, "--budget", "18446744073709551616");
    RUN(2, "number", "spine", INPUT, GOAL, "--steps", "-1");
    RUN(2, "missing option", "spine", INPUT, GOAL, "--budget");
    RUN(2, "choose one", "spine", INPUT, GOAL, "--manifest", OWNERS);
    RUN(2, "missing option", "spine", INPUT);
    RUN(6, "cannot open", "verify", INPUT, "--witness", ".test-output/absent");
}

static void table_tests(void)
{
    EXACT("data/plans.tsv", "partition", UNIT_ARGS, CUT_ARGS);
    RUN(0, "4\t15\t188\t9\t117\t9\t3,4,5\n", "partition", "--units",
        "tests/small-units.tsv", "--fixed-after", "3", CUT_ARGS);
    RUN(2, "cut", "partition", "--units", "tests/small-units.tsv",
        "--fixed-after", "5", CUT_ARGS);
    RUN(2, "keep-core", "partition", UNIT_ARGS, "--cost", "link");
    RUN(2, "keep-core", "partition", UNIT_ARGS, "--keep-core", "--cost", "time");
    RUN(0, "app_lower=2 lam_lower=2 lower=2 feasible=2\n"
        "app_excess=484446507 lam_excess=13032495\n"
        "A rows=850000000 app_free=303010171 lam_free=26771265\n"
        "B rows=897852599 app_free=256904923 lam_free=26333236\n",
        "capacity", UNIT_ARGS, "--capacity", "data/capacity.tsv");
    rewrite("data/capacity.tsv", "816836901", "816836900");
    RUN(2, "accounting", "capacity", UNIT_ARGS, "--capacity", SCRATCH);
    rewrite("data/capacity.tsv", "40775628", "70000000");
    rewrite(SCRATCH, "971868", "30196240");
    rewrite(SCRATCH, "33236932", "60000000");
    rewrite(SCRATCH, "897852599", "924615667");
    RUN(2, "exceeds capacity", "capacity", UNIT_ARGS, "--capacity", SCRATCH);
    rewrite("data/capacity.tsv", "33236932", "209126157");
    rewrite(SCRATCH, "897852599", "1073741824");
    RUN(2, "exceeds capacity", "capacity", UNIT_ARGS, "--capacity", SCRATCH);
    RUN(2, "unit cut", "capacity", "--units", "data/units.tsv", "--fixed-after", "28",
        "--capacity", "data/capacity.tsv");
    rewrite("data/units.tsv", "Sol002", "Sol001");
    RUN(2, "tag", "partition", "--units", SCRATCH, "--fixed-after", "29", CUT_ARGS);
    rewrite("data/units.tsv", "30000000", "1000000");
    RUN(2, "interval", "partition", "--units", SCRATCH, "--fixed-after", "29", CUT_ARGS);
    write_text("units-v1\t3\nCore\t1\t1\t1\nSol001\t3\t2\t9223372036854775807\n"
               "Sol002\t4\t1\t1\n");
    RUN(0, "3\t13\t18446744073709551615\t", "partition", "--units", SCRATCH,
        "--fixed-after", "1", CUT_ARGS);
    rewrite(SCRATCH, "Sol002\t4\t1\t1", "Sol002\t4\t1\t2");
    RUN(2, "addition overflow", "partition", "--units", SCRATCH,
        "--fixed-after", "1", CUT_ARGS);
    rewrite(SCRATCH, "9223372036854775807", "9223372036854775808");
    RUN(2, "product overflow", "partition", "--units", SCRATCH,
        "--fixed-after", "1", CUT_ARGS);
    RUN(0, "minimum_fixed=8", PROFILE("data/columns.tsv", "data/queries.tsv",
        "data/codes.tsv"));
    RUN(0, "minimum_fixed=8", PROFILE("data/columns.tsv", "tests/queries-alt.tsv",
        "tests/codes-alt.tsv"));
    rewrite("data/columns.tsv", "00000300", "00000200");
    RUN(2, "equivalence", PROFILE(SCRATCH, "data/queries.tsv", "data/codes.tsv"));
    rewrite("data/columns.tsv", "00000004", "00000008");
    RUN(2, "duplicate", PROFILE(SCRATCH, "data/queries.tsv", "data/codes.tsv"));
    rewrite("data/queries.tsv", "1d006000", "00000001");
    RUN(2, "not in column", PROFILE("data/columns.tsv", SCRATCH, "data/codes.tsv"));
    rewrite("data/codes.tsv", "Results.ramanujan\t12", "Results.ramanujan\t13");
    RUN(2, "code mismatch", PROFILE("data/columns.tsv", "data/queries.tsv", SCRATCH));
}

/* Brute force over every vertex subset. An admissible subgraph contains a
 * rooted tree from the root to all its reachable terminals. Compare distance
 * vectors from repeated relaxation, without using the production queue. */
enum { VMAX = 5, SUBSETS = 32 };
typedef struct {
    Graph graph;
    Vertex nodes[VMAX + 1];
    size_t off[VMAX + 2];
    Edge edges[VMAX * VMAX];
    unsigned matrix[VMAX][VMAX];
} Example;

static void build_example(Example *ex, unsigned n, unsigned bits, int cyclic)
{
    unsigned i, j;
    size_t m = 0;
    Graph *g = &ex->graph;
    g->v = ex->nodes;
    g->edges = ex->edges;
    g->off = ex->off;
    g->n = n;
    for (i = 0; i < n; ++i) {
        g->v[i + 1].kind = DEF;
        g->v[i + 1].group = cyclic ? 1u : i + 1;
        g->off[i + 1] = m;
        for (j = 0; j < n; ++j) {
            ex->matrix[i][j] = 0;
            if (i == j || (!cyclic && j < i)) continue;
            if (bits & 1u) {
                ex->matrix[i][j] = 1;
                g->edges[m].to = j + 1;
                g->edges[m++].role = VALUE;
            }
            bits >>= 1;
        }
    }
    g->m = m;
    g->off[n + 1] = m;
}

static void distances(const Example *ex, unsigned n, unsigned subset, unsigned *out)
{
    unsigned pass, i, j;
    for (i = 0; i < n; ++i) out[i] = i == 0 ? 0 : n;
    for (pass = 0; pass < n; ++pass)
        for (i = 0; i < n; ++i)
            for (j = 0; j < n; ++j)
                if (ex->matrix[i][j] && (subset & (1u << j)) && out[j] > out[i] + 1)
                    out[j] = out[i] + 1;
}

static void enumerate_coverage(const Example *ex, unsigned n, unsigned *reach, unsigned *shortest)
{
    unsigned full[VMAX], local[VMAX], subset, i;
    distances(ex, n, (1u << n) - 1, full);
    for (subset = 1; subset < (1u << n); subset += 2) {
        distances(ex, n, subset, local);
        reach[subset] = 0;
        shortest[subset] = 0;
        for (i = 0; i < n; ++i) {
            if (local[i] < n) {
                reach[subset] |= 1u << i;
                if (local[i] == full[i]) shortest[subset] |= 1u << i;
            }
        }
    }
}

static size_t oracle(unsigned n, const unsigned *coverage, unsigned goals)
{
    unsigned subset, best = n + 1;
    for (subset = 1; subset < (1u << n); subset += 2)
        if ((goals & coverage[subset]) == goals && bit_count(subset) < best)
            best = bit_count(subset);
    return best > n ? 0 : best;
}

static size_t attempt(Context *c, const Graph *g, const Request *r)
{
    if (setjmp(c->handler) != 0) {
        CHECK(c->status == UNREACHABLE);
        return 0;
    }
    return solve(c, g, r, DEFAULT_STEPS, g->n, NULL).count;
}

static size_t actual_tree(const Graph *g, unsigned goals, int minimum)
{
    Context c = {0};
    unsigned char targets[VMAX + 1] = {0};
    Request r = {1, VALUE, minimum, {targets, bit_count(goals)}};
    size_t i, value;
    for (i = 1; i <= g->n; ++i) targets[i] = (unsigned char)((goals >> (i - 1)) & 1u);
    value = attempt(&c, g, &r);
    release(&c);
    return value;
}

static unsigned exhaustive_graphs(unsigned n, int cyclic)
{
    unsigned graphs = 1u << (cyclic ? n * (n - 1) : n * (n - 1) / 2);
    unsigned reach[SUBSETS], shortest[SUBSETS], mask, goals, count = 0;
    Example ex = {0};
    for (mask = 0; mask < graphs; ++mask) {
        build_example(&ex, n, mask, cyclic);
        enumerate_coverage(&ex, n, reach, shortest);
        for (goals = 1; goals < (1u << n); ++goals) {
            CHECK(actual_tree(&ex.graph, goals, 0) == oracle(n, shortest, goals));
            CHECK(actual_tree(&ex.graph, goals, 1) == oracle(n, reach, goals));
            count += 2;
        }
    }
    return count;
}

/* Independent partition oracle: try every subset of internal cuts and sum
 * individual group/constant products across each block, without prefixes. */
enum { UNIT_LIMIT = 6 };

static unsigned check_plans(Context *c, unsigned n, unsigned code, unsigned cut)
{
    static const unsigned choices[4][2] = {{1,1}, {1,4}, {2,3}, {4,5}};
    unsigned g[UNIT_LIMIT], k[UNIT_LIMIT], ends[UNIT_LIMIT + 1] = {0};
    unsigned mask, i, j;
    uint64_t minimum[UNIT_LIMIT + 1] = {0};
    const Cell *dp;
    Units u = {0};
    u.n = n;
    for (i = 0; i < n; ++i) {
        g[i] = choices[code & 3u][0];
        k[i] = choices[code & 3u][1];
        code >>= 2;
        u.g[i + 1] = u.g[i] + g[i];
        u.k[i + 1] = u.k[i] + k[i];
        u.last[i + 1] = u.last[i] + g[i] + 1;
    }
    for (mask = 0; mask < (1u << (n - 1)); ++mask) {
        unsigned blocks = 1 + bit_count(mask);
        uint64_t cost = 0;
        if (!(mask & (1u << (cut - 1)))) continue;
        for (i = 0; i < n; ++i) {
            cost += g[i] * k[i];
            for (j = i + 1; j < n && !(mask & (1u << (j - 1))); ++j)
                cost += g[i] * k[j] + g[j] * k[i];
        }
        if (minimum[blocks] == 0 || cost < minimum[blocks]) {
            minimum[blocks] = cost;
            ends[blocks] = mask;
        }
    }
    dp = optimize(c, &u, cut);
    CHECK(!dp[n + 1 + n].feasible);
    for (i = 2; i <= n; ++i) {
        Plan p = recover(c, &u, dp, i, cut);
        unsigned positions = 0;
        CHECK(p.cost == minimum[i] && p.ends[i - 1] == n);
        for (j = 0; j < i - 1; ++j) positions |= 1u << (p.ends[j] - 1);
        CHECK(positions == ends[i]);
    }
    return n - 1;
}

static unsigned one_instance(Context *c, unsigned n, unsigned code, unsigned cut)
{
    if (setjmp(c->handler) != 0) {
        fprintf(stderr, "partition input failed: %u %u %u\n", n, code, cut);
        exit(EXIT_FAILURE);
    }
    return check_plans(c, n, code, cut);
}

static unsigned exhaustive_plans(void)
{
    unsigned n, code, cut, count = 0;
    for (n = 2; n <= UNIT_LIMIT; ++n) {
        for (code = 0; code < (1u << (2 * n)); ++code) {
            for (cut = 1; cut < n; ++cut) {
                Context c = {0};
                count += one_instance(&c, n, code, cut);
                release(&c);
            }
        }
    }
    return count;
}

/* Reachability after barring a single vertex or edge. This stack walk
 * does not depend on distances, predecessor lists or the search algorithm. */
static int lost_terminal(const Graph *g, const Request *r, size_t barred,
                         size_t skip, size_t *stack, unsigned char *seen)
{
    size_t i, n = 0;
    memset(seen, 0, g->n + 1);
    if (r->root == barred) return 1;
    seen[r->root] = 1;
    stack[n++] = r->root;
    while (n > 0) {
        size_t v = stack[--n], j;
        for (j = g->off[v]; j < g->off[v + 1]; ++j) {
            size_t u = g->edges[j].to;
            if (j != skip && u != barred && !seen[u]) {
                seen[u] = 1;
                stack[n++] = u;
            }
        }
    }
    for (i = 1; i <= g->n; ++i)
        if (r->terminals.marked[i] && !seen[i]) return 1;
    return 0;
}

/* Place each printed omission back into its original CSR slot. Each
 * outgoing arc of the selected vertices must occur on exactly one side. */
static void reunite(Context *c, const Graph *g, const Request *r, const Tree *tree)
{
    size_t i, edges = 0, external = 0;
    unsigned char *seen = ARRAY(c, g->m, unsigned char);
    open_input(c, WITNESS_FILE);
    expect(c, 3, "omitted-v1");
    CHECK(same(c->col[1], PIN_RH) && number(c, c->col[2], g->m) == 374);
    while (row(c, 6)) {
        size_t u = index_of(c, c->col[1], g->n);
        size_t v = index_of(c, c->col[2], g->n);
        size_t j = g->off[u];
        while (j < g->off[u + 1] && g->edges[j].to != v) ++j;
        CHECK(j < g->off[u + 1] && !seen[j] && same(c->col[0], "e"));
        CHECK(same(c->col[3], "value") && same(c->col[4], g->v[u].name) &&
              same(c->col[5], g->v[v].name));
        seen[j] = 1;
        ++external;
    }
    close_input(c);
    for (i = 1; i <= g->n; ++i) {
        size_t j;
        for (j = g->off[i]; j < g->off[i + 1]; ++j) {
            size_t v = g->edges[j].to;
            CHECK(g->edges[j].role == VALUE);
            CHECK(seen[j] + (tree->parent[v] == i) == included(r, tree, i));
            if (included(r, tree, i)) ++edges;
        }
    }
    CHECK(external == 374 && edges == 403);
}

static void deletion_walk(Context *c)
{
    Graph *g;
    Request r;
    Tree tree;
    size_t *stack, i, vertices = 0, edges = 0, depth = 0;
    unsigned char *seen;
    g = load_graph(c, GRAPH_FILE, 0);
    CHECK(g->n == 1153 && g->groups == 1150 && g->m == 3384 && same(g->sha, PIN_RH));
    tree = read_witness(c, g, &r, "data/paths.tsv");
    CHECK(r.root == lookup(c, g, GOAL_NAME) && r.mode == VALUE && !r.minimum);
    r.terminals = selection(c, g, "data/endpoints.tsv");
    CHECK(r.terminals.count == 18);
    reunite(c, g, &r, &tree);
    seen = ARRAY(c, g->n + 1, unsigned char);
    stack = ARRAY(c, g->n, size_t);
    CHECK(!lost_terminal(g, &r, 0, NONE, stack, seen));
    for (i = 1; i <= g->n; ++i) {
        size_t j;
        int lost = lost_terminal(g, &r, i, NONE, stack, seen);
        CHECK(lost == included(&r, &tree, i));
        if (lost) ++vertices;
        if (depth < tree.depth[i]) depth = tree.depth[i];
        for (j = g->off[i]; j < g->off[i + 1]; ++j) {
            lost = lost_terminal(g, &r, 0, j, stack, seen);
            CHECK(lost == (tree.parent[g->edges[j].to] == i));
            if (lost) ++edges;
        }
    }
    CHECK(vertices == 30 && edges == 29 && depth == 5);
    printf("PASS deletion tests: vertices=%zu/%zu edges=%zu/%zu depth=%zu\n",
           vertices, g->n, edges, g->m, depth);
}

static void all_deletions(Context *c)
{
    if (setjmp(c->handler) != 0) exit(EXIT_FAILURE);
    deletion_walk(c);
}

static void secondary_checks(void)
{
    size_t i, n, omitted = 0, residue = 0;
    char *text, *current;
    RUN(0, "VERIFIED", "verify", INPUT, GOAL, "--witness", "data/paths.tsv",
        "--omissions", WITNESS_FILE);
    text = data_file(WITNESS_FILE, &n);
    CHECK(n > 0 && strstr(text, "omitted-v1\t" PIN_RH "\t374\n") == text);
    current = strchr(text, '\n') + 1;
    while (*current) {
        char *end = strchr(current, '\n');
        CHECK(end && !strncmp(current, "e\t", 2));
        if (!strncmp(current, "e\t25\t", 5)) ++residue;
        ++omitted;
        current = end + 1;
    }
    free(text);
    {
        Context c = {0};
        c.errors = stderr;
        all_deletions(&c);
        release(&c);
    }
    CHECK(omitted == 374 && residue == 23 && remove(WITNESS_FILE) == 0);
    RUN(0, "local_depth", "rank", "--manifest", OWNERS, "--scope", "statement",
        "--roots", "tests/roots.tsv", "--membership", WITNESS_FILE);
    identical("tests/membership.tsv", WITNESS_FILE);
    CHECK(remove(WITNESS_FILE) == 0);
    {
        FILE *roots = fopen(SCRATCH, "wb");
        CHECK(roots);
        for (i = 31; i < 96; ++i) fprintf(roots, "Other.%zu\n", i);
        CHECK(fclose(roots) == 0);
    }
    RUN(2, "at most 64", "rank", INPUT, "--scope", "value", "--roots", SCRATCH,
        "--membership", WITNESS_FILE);
    rewrite(SCRATCH, "Other.95\n", "");
    RUN(0, "reached", "rank", INPUT, "--scope", "value", "--roots", SCRATCH,
        "--membership", WITNESS_FILE);
    text = data_file(WITNESS_FILE, NULL);
    current = strstr(text, "Other.94\t");
    CHECK(current && strchr("89abcdef", current[9]) != NULL);
    free(text);
    CHECK(remove(WITNESS_FILE) == 0);
}

static void signature_tests(void)
{
    char *text, *match;
    RUN(0, "records=2 parameters=2", "signatures", "--table", "tests/signatures.tsv",
        "--records", "2", "--pin", PIN_SIG);
    RUN(0, "subset=1 parent=2", "signatures", "--table", "tests/subset.tsv",
        "--records", "1", "--pin", PIN_SUB, "--parent", "tests/signatures.tsv",
        "--parent-pin", PIN_SIG);
    RUN(2, "too many signature", "signatures", "--table", "tests/signatures.tsv",
        "--records", "1", "--pin", PIN_SIG);
    RUN(2, "signature row count", "signatures", "--table", "tests/signatures.tsv",
        "--records", "3", "--pin", PIN_SIG);
    RUN(2, "pin mismatch", "signatures", "--table", "tests/subset.tsv",
        "--records", "1", "--pin", PIN_SIG);
    RUN(2, "parent signature mismatch", "signatures", "--table", "tests/signatures.tsv",
        "--records", "2", "--pin", PIN_SIG, "--parent", "tests/subset.tsv",
        "--parent-pin", PIN_SUB);
    rewrite("tests/signatures.tsv", "4294967312\t12\t93", "4294967312\t12\t91");
    RUN(2, "nonunique", "signatures", "--table", SCRATCH, "--records", "2",
        "--pin", PIN_SIG);
    rewrite("tests/signatures.tsv", "4294967312\t12\t93", "15\t12\t93");
    RUN(2, "nonmonotone", "signatures", "--table", SCRATCH, "--records", "2",
        "--pin", PIN_SIG);
    rewrite("tests/signatures.tsv", "\t101\t12\t", "\t100\t12\t");
    RUN(2, "pin mismatch", "signatures", "--table", SCRATCH, "--records", "2",
        "--pin", PIN_SIG);
    text = data_file("tests/signatures.tsv", NULL);
    match = strstr(text, "\t101\t12\t");
    CHECK(match != NULL);
    match[8] = match[8] == '0' ? '1' : '0';
    write_text(text);
    RUN(2, "signature differs", "signatures", "--table", SCRATCH,
        "--records", "2", "--pin", PIN_SIG);
    match[8] = 'z';
    match[73] = 'z';
    write_text(text);
    RUN(2, "bad hex", "signatures", "--table", SCRATCH, "--records", "2",
        "--pin", PIN_SIG);
    free(text);
}

#define QUESTIONS(f) "questions", "--units", UNIT_FILE, "--fixed-after", "1", "--table", f
#define QTABLE "tests/answers.tsv"
#define FLAG_HASH "9901b823c596ffdcc196a87549791ac34d8c908fe5f10ecddbfd78353c5331c9"
#define ROLE_HASH "d2c922440c50964a90a109d60ab7634b1e34e35e5e1297e1e8c8e14b15381c81"
#define MEMBER_HASH "135a129e5730495deb8543e8b0326e2c84b71fb981e3d821e0f8b2302d28fc04"
#define VECTORS "--flags", PACKED, "--flags-pin", FLAG_HASH, \
                "--roles", WITNESS_FILE, "--roles-pin", ROLE_HASH
#define MEMBERS(f) "--members", f, "--members-pin", MEMBER_HASH

static void store_vector(const char *path, const void *p, size_t n)
{
    FILE *f = fopen(path, "wb");
    CHECK(f && fwrite(p, 1, n, f) == n && fclose(f) == 0);
}

static void question_tests(void)
{
    const unsigned char flags[] = {0, 0, 6, 14, 8, 0, 7, 0, 56};
    const char roles[] = "DIDDTOT";
    EXACT("tests/questions.txt", "questions", UNIT_ARGS, "--table", "data/answers.tsv",
          "--pin", "439cd86c9b4571a85941fcfc5d17897b850f28c9a9722bb9b30c777e70f3d129");
    RUN(0, "providers=2 mask_cells=5 question_cells=7", QUESTIONS(QTABLE));
    RUN(2, "table pin", QUESTIONS(QTABLE), "--pin", PIN_RH);
    RUN(2, "incomplete index", QUESTIONS(QTABLE), "--flags", PACKED);
    RUN(2, "incomplete index", QUESTIONS(QTABLE), "--catalog", "tests/catalog.tsv");
    rewrite(QTABLE, "2\t56\t", "2\t7\t");
    RUN(2, "late boundary", QUESTIONS(SCRATCH));
    rewrite(QTABLE, "1\t7\t", "1\t6\t");
    RUN(2, "unordered", QUESTIONS(SCRATCH));
    rewrite(QTABLE, "1\t7\t1\t0", "1\t7\t0\t1");
    RUN(2, "answer role", QUESTIONS(SCRATCH));
    rewrite(QTABLE, "1\t7\t1\t0", "1\t7\t7\t0");
    RUN(2, "available groups", QUESTIONS(SCRATCH));
    store_vector(PACKED, flags, sizeof flags);
    store_vector(WITNESS_FILE, roles, sizeof roles - 1);
    RUN(0, "flags=9 roles=7", QUESTIONS(QTABLE), VECTORS);
    RUN(0, "members=9 outside_29=0 catalog_origins=2", QUESTIONS(QTABLE), VECTORS,
        MEMBERS("tests/members.tsv"), "--catalog", "tests/catalog.tsv");
    rewrite(QTABLE, "1\t8\t0\t1\t0", "1\t8\t0\t0\t1");
    RUN(2, "class or role", QUESTIONS(SCRATCH), VECTORS);
    rewrite("tests/members.tsv", "104\tinductive", "104\tthm");
    RUN(2, "member role", QUESTIONS(QTABLE), VECTORS, MEMBERS(SCRATCH));
    rewrite("tests/members.tsv", "0b00000001", "0b00000002");
    RUN(2, "membership lanes", QUESTIONS(QTABLE), VECTORS, MEMBERS(SCRATCH));
    rewrite("tests/members.tsv", "107\tthm\t0000000b", "107\tthm\t00000009");
    RUN(2, "member boundary", QUESTIONS(QTABLE), VECTORS, MEMBERS(SCRATCH));
    rewrite("tests/members.tsv", "107\tthm", "108\tthm");
    RUN(2, "member pin", QUESTIONS(QTABLE), VECTORS, MEMBERS(SCRATCH));
    rewrite("tests/catalog.tsv", "7\t12\t7", "7\t12\t0");
    RUN(2, "catalog does not match", QUESTIONS(QTABLE), VECTORS,
        MEMBERS("tests/members.tsv"), "--catalog", SCRATCH);
    store_vector(WITNESS_FILE, "DIDDTOI", sizeof roles - 1);
    RUN(2, "vector pin", QUESTIONS(QTABLE), VECTORS);
    store_vector(PACKED, flags, sizeof flags - 1);
    RUN(2, "truncated membership", QUESTIONS(QTABLE), VECTORS);
    CHECK(remove(PACKED) == 0 && remove(WITNESS_FILE) == 0);
}

/* Classify unordered sets of at most eight masks without using the
 * seven-query lower bound. Rank ten is represented by rank nine.
 * A new bit must leave at most 2^remaining ranks in every bucket.
 * This holds for every possible ordering of a successful set. */
typedef struct {
    uint32_t all[COLUMNS], target[2][QUERIES], chosen[QUERIES];
    unsigned found;
} QuerySearch;

static int fits_codes(const unsigned *code, uint32_t m, unsigned remaining)
{
    unsigned totals[1u << QUERIES] = {0}, i;
    for (i = 0; i < RANKS; ++i) {
        unsigned next = 2 * code[i] + ((m >> i) & 1u);
        if (i != 9 && ++totals[next] > (1u << remaining)) return 0;
    }
    return 1;
}

static unsigned rare_pair(const QuerySearch *q, const unsigned *code,
                          const unsigned char *live, unsigned *a, unsigned *b)
{
    unsigned i, j, k, least = COLUMNS + 1;
    for (i = 0; i < RANKS; ++i) {
        for (j = i + 1; j < RANKS; ++j) {
            unsigned count = 0;
            if (i == 9 || j == 9 || code[i] != code[j]) continue;
            for (k = 0; k < COLUMNS; ++k)
                if (live[k] && separates(q->all[k], i + 1, j + 1)) ++count;
            if (count < least) {
                *a = i + 1;
                *b = j + 1;
                least = count;
            }
        }
    }
    return least;
}

static int contains_query(const uint32_t *set, uint32_t m)
{
    unsigned i;
    for (i = 0; i < QUERIES; ++i) if (set[i] == m) return 1;
    return 0;
}

/* Targets are consulted only at leaves. Every solution must separate
 * the chosen tied pair. Partition completions by their first available
 * separator, excluding earlier ones from later siblings. Depth <= 8. */
static void extend_codes(QuerySearch *q, unsigned depth, const unsigned *code,
                         const unsigned char *available)
{
    unsigned char live[COLUMNS];
    unsigned i, k, a = 0, b = 0, count;
    for (k = 0; k < COLUMNS; ++k)
        live[k] = (unsigned char)(available[k] && depth < QUERIES &&
                  fits_codes(code, q->all[k], QUERIES - depth - 1));
    count = rare_pair(q, code, live, &a, &b);
    if (count == 0) return;
    if (count > COLUMNS) {
        unsigned match = 0;
        CHECK(depth == QUERIES);
        for (i = 0; i < 2; ++i) {
            for (k = 0; k < QUERIES && contains_query(q->target[i], q->chosen[k]); ++k) { }
            if (k == QUERIES) match |= 1u << i;
        }
        CHECK((match == 1 || match == 2) && !(q->found & match));
        q->found |= match;
        return;
    }
    CHECK(depth < QUERIES);
    for (k = 0; k < COLUMNS; ++k) {
        unsigned next[RANKS];
        uint32_t m = q->all[k];
        if (!live[k] || !separates(m, a, b)) continue;
        live[k] = 0;
        q->chosen[depth] = m;
        for (i = 0; i < RANKS; ++i) next[i] = 2 * code[i] + ((m >> i) & 1u);
        extend_codes(q, depth + 1, next, live);
    }
}

/* Equal column masks may come from different named declarations.
 * Check each locator and count choices of one name per selected mask. */
static void query_names(Context *c, const QuerySearch *q)
{
    const Units *units = load_units(c, "data/units.tsv");
    uint64_t groups[14], lines[14], totals[2] = {1, 1};
    unsigned multiplicity[2][QUERIES] = {{0}};
    const char *names[14];
    size_t i, j, k;
    open_input(c, "data/query-names.tsv");
    for (i = 0; i < 14; ++i) {
        size_t unit;
        int matched = 0;
        CHECK(row(c, 5));
        unit = index_of(c, c->col[1], units->n);
        groups[i] = number(c, c->col[2], UINT64_MAX);
        lines[i] = number(c, c->col[3], UINT64_MAX);
        names[i] = copy_text(c, c->col[4]);
        check_home(c, units, unit, groups[i], lines[i]);
        for (j = 0; j < i; ++j) {
            CHECK(!same(names[i], names[j]) && lines[i] != lines[j] && groups[i] != groups[j]);
            CHECK((groups[i] < groups[j]) == (lines[i] < lines[j]));
        }
        for (j = 0; j < 2; ++j) {
            for (k = 0; k < QUERIES; ++k) {
                char mask[9];
                CHECK(snprintf(mask, sizeof mask, "%08" PRIx32, q->target[j][k]) == 8);
                if (same(mask, c->col[0])) {
                    ++multiplicity[j][k];
                    matched = 1;
                }
            }
        }
        CHECK(matched);
    }
    end_input(c);
    for (j = 0; j < 2; ++j)
        for (k = 0; k < QUERIES; ++k)
            totals[j] *= multiplicity[j][k];
    CHECK(totals[0] == 18 && totals[1] == 6);
    puts("PASS named choices=24 sets=18+6 distinct_names=14");
}

static void query_sets(void)
{
    Context c = {0};
    QuerySearch q = {0};
    unsigned char available[COLUMNS];
    unsigned code[RANKS] = {0}, counts[4] = {0}, i;
    c.errors = stderr;
    if (setjmp(c.handler) != 0) exit(EXIT_FAILURE);
    load_masks(&c, "data/columns.tsv", q.all, COLUMNS);
    load_masks(&c, "data/queries.tsv", q.target[0], QUERIES);
    load_masks(&c, "tests/queries-alt.tsv", q.target[1], QUERIES);
    query_names(&c, &q);
    release(&c);
    memset(available, 1, sizeof available);
    extend_codes(&q, 0, code, available);
    CHECK(q.found == 3);
    for (i = 0; i < COLUMNS; ++i) {
        unsigned expected = 0;
        if (!contains_query(q.target[0], q.all[i])) expected |= 1;
        if (!contains_query(q.target[1], q.all[i])) expected |= 2;
        available[i] = 0;
        q.found = 0;
        extend_codes(&q, 0, code, available);
        CHECK(q.found == expected);
        ++counts[q.found];
        available[i] = 1;
    }
    CHECK(counts[0] == 7 && counts[1] == 1 && counts[2] == 1 && counts[3] == 145);
    puts("PASS optimal mask sets=2 common=7 deletions: none=7 one=2 both=145");
}

int main(void)
{
    unsigned dag, cyclic, plans;
    digest_test();
    real_spine();
    witnesses();
    provider_tests();
    port_mutations();
    binary_inputs();
    malformed_inputs();
    table_tests();
    query_sets();
    secondary_checks();
    signature_tests();
    question_tests();
    CHECK(remove(SCRATCH) == 0);
    puts("PASS graph, CSR, provenance, ports, witness, capacity, profiles, six questions and 58 plans");
    dag = exhaustive_graphs(5, 0);
    cyclic = exhaustive_graphs(4, 1);
    plans = exhaustive_plans();
    CHECK(dag == 63488 && cyclic == 122880 && plans == 121360);
    printf("PASS subset oracles: dag=%u mutual=%u partition=%u\n", dag, cyclic, plans);
    return 0;
}
