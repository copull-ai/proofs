/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Natsuki Yamaguchi | Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 *
 * Finite checks for the rectangular diagonal cover. A site has two
 * opposite-slope edges, with Pauli Y selecting both at unit cost.
 * The check rows are derived by visiting the even vertices. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { LIMIT = 40, COUNT = 2*LIMIT*(LIMIT+1), SMALL = 24 };
typedef struct { int u, v, cut; } Edge;
typedef struct {
    int a, b, n, parent[COUNT], row[COUNT][4], visited[COUNT];
    Edge edge[COUNT][2];
} Cover;

typedef struct {
    int n, cut[SMALL][4];
    long count;
    uint32_t syndrome[SMALL][4];
} Tiny;

static void require(int predicate, const char *description)
{
    if (!predicate) {
        fprintf(stderr, "Rejected %s\n", description);
        exit(EXIT_FAILURE);
    }
}

/* Coordinates here are nonnegative. Subtracting (a,b) or (a,-b)
 * gives the same y representative modulo 2b. */
static int cell(const Cover *g, int x, int y)
{
    return 2*g->b*(x%g->a) + (y+(x/g->a)*g->b)%(2*g->b);
}

static int root(Cover *g, int u)
{
    while (g->parent[u] != u) {
        g->parent[u] = g->parent[g->parent[u]];
        u = g->parent[u];
    }
    return u;
}

static int join(Cover *g, int u, int v)
{
    int i = root(g, u), j = root(g, v);
    if (i == j) return 0;
    g->parent[j] = i;
    return 1;
}

/* Index 0 is an X error, 1 is Z. A positive x step visits
 * each undirected edge once. The check label is the other letter. */
static int insert(Cover *g, int x, int y, int z)
{
    int a = 2*g->a, b = 2*g->b;
    int u = cell(g, x, y), v = cell(g, x+1, y+2*z+b-1);
    int h = cell(g, x+1, y+z);
    Edge *e = &g->edge[h][z];
    require(!e->cut && e->u == e->v && u != v, "edge repetition");
    e->u = u;
    e->v = v;
    e->cut = (x+1 == a) + 2*((y+z)%b == 0);
    return join(g, u, v);
}

static int incidences(Cover *g, int x, int y)
{
    int v = cell(g, x, y), r, i, j;
    int *t = g->row[v];
    require(!g->visited[v], "vertex identification");
    g->visited[v] = 1;
    for (r = 0; r < 4; ++r) {
        int dx = r/2, dy = r%2, h = cell(g, x+dx, y+dy);
        t[r] = 3*h + (dx != dy);
    }
    for (i = 0; i < 4; ++i) {
        for (j = 0; j < i; ++j) {
            int dx = i/2-j/2, dy = i%2-j%2;
            require(t[i]/3 != t[j]/3, "repeated site in row");
            require(abs(dx+dy)+abs(dx-dy) == 2, "diagonal step cost");
        }
    }
    r = insert(g, x, y, 0);
    r += insert(g, x, y, 1);
    return r;
}

static void sort_row(int *t)
{
    int i, j;
    for (i = 1; i < 4; ++i) {
        int v = t[i];
        for (j = i; j > 0 && t[j-1] > v; --j) t[j] = t[j-1];
        t[j] = v;
    }
}

static int closed(const Cover *g, const int *t, int w)
{
    int i, total = 0, cut = 0, state[COUNT] = {0};
    for (i = 0; i < w; ++i) {
        Edge e = g->edge[t[i]/3][t[i]%3];
        total += 1-2*state[e.u];
        state[e.u] ^= 1;
        total += 1-2*state[e.v];
        state[e.v] ^= 1;
        cut ^= e.cut;
    }
    require(!total, "open edge set");
    return cut;
}

static void verify_rows(Cover *g)
{
    int v, r;
    for (v = 0; v < g->n; ++v) {
        int *t = g->row[v];
        require(g->visited[v], "missing vertex");
        sort_row(t);
        for (r = 0; r < 4; ++r) {
            int q = t[r]/3;
            Edge e = g->edge[q][1-t[r]%3];
            require(e.u != e.v && (e.u == v || e.v == v), "syndrome incidence");
        }
        require(closed(g, t, 4) == 0, "stabilizer winding");
    }
}

/* Two zigzags wind about the axes. Their cut parities span the
 * two-dimensional quotient of the kernel by the stabilizer. */
static void zigzags(const Cover *g)
{
    int i, j, overlap = 0, h[2*LIMIT], v[2*LIMIT+2], hit[COUNT] = {0};
    for (i = 0; i < 2*g->a; ++i) {
        int q = cell(g, i+1, 1);
        require(!hit[q], "repeated horizontal site");
        h[i] = 3*q + 1-i%2;
        hit[q] = 1;
    }
    for (j = 0; j < 2*g->b; ++j) {
        int q = cell(g, 1, j+1);
        require(hit[q] < 2, "repeated vertical site");
        hit[q] += 2;
        v[j] = 3*q + 1-j%2;
        for (i = 0; i < 2*g->a; ++i)
            overlap ^= (h[i]/3 == q && h[i]%3 != v[j]%3);
    }
    require(overlap, "commuting pair");
    require(closed(g, h, 2*g->a) == 1, "horizontal charge");
    require(closed(g, v, 2*g->b) == 2, "vertical charge");
}

/* Project a walk to its distinct edge midpoints on the quotient.
 * A tree of v-1 unit steps has diagonal costs s and 2(v-1)-s.
 * A chord closure has at most v steps and costs at most two more
 * in either direction. A single linear relation must hold for all
 * its windings, so it also holds for their sum. */
static void projection(int a, int b)
{
    int v, s, i, j;
    require(2*a+2*b > 2*(2*a-1), "two nonzero periods");
    for (v = 1; v < 2*a; ++v) {
        int budget = 2*(v-1);
        for (s = 0; s <= budget; ++s) {
            for (i = -v/a; i <= v/a; ++i) {
                for (j = -v/b; j <= v/b; ++j) {
                    if ((i-j)%2 != 0) continue;
                    if (abs(a*i+b*j) > s+2) continue;
                    if (abs(a*i-b*j) > budget-s+2) continue;
                    require(s <= budget-s ? i == -j : i == j, "mixed chord slopes");
                }
            }
        }
    }
}

static void enumerate(Tiny *t, int start, int left, uint32_t syndrome, int cut)
{
    int i, j;
    require(syndrome || cut == 0, "short charged cycle");
    ++t->count;
    if (!left) return;
    for (i = start; i < t->n; ++i)
        for (j = 1; j <= 3; ++j)
            enumerate(t, i+1, left-1, syndrome^t->syndrome[i][j], cut^t->cut[i][j]);
}

static long small_control(const Cover *g)
{
    Tiny t = {0};
    int q, i;
    long expected = 1, term = 1;
    if (g->n > SMALL) return 0;
    t.n = g->n;
    for (q = 0; q < g->n; ++q) {
        for (i = 0; i < 2; ++i) {
            Edge e = g->edge[q][i];
            uint32_t word = (UINT32_C(1)<<e.u) ^ (UINT32_C(1)<<e.v);
            t.syndrome[q][i+1] = word;
            t.syndrome[q][3] ^= word;
            t.cut[q][i+1] = e.cut;
            t.cut[q][3] ^= e.cut;
        }
    }
    for (i = 1; i < 2*g->a; ++i) {
        term = term*(g->n+1-i)*3/i;
        expected += term;
    }
    require(expected < LONG_MAX, "sample counter limit");
    enumerate(&t, 0, 2*g->a-1, 0, 0);
    require(expected == t.count, "number of short errors");
    return t.count;
}

static void check(int a, int print)
{
    static Cover g;
    int i, x, y, rank = 0;
    long tested;
    memset(&g, 0, sizeof(g));
    g.a = a;
    g.b = a+1;
    g.n = 2*a*g.b;
    for (i = 0; i < g.n; ++i) g.parent[i] = i;
    for (x = 0; x < 2*a; ++x)
        for (y = x%2; y < 2*g.b; y += 2)
            rank += incidences(&g, x, y);
    require(rank == g.n-1, "disconnected graph");
    verify_rows(&g);
    zigzags(&g);
    projection(a, g.b);
    tested = small_control(&g);
    if (print) {
        for (i = 0; i < g.n; ++i) {
            int *r = g.row[i];
            printf("4 %d %d %d %d\n", r[0], r[1], r[2], r[3]);
        }
    } else {
        printf("OK a=%d n=%d rank=%d distance=%d short_samples=%ld\n",
               a, g.n, rank, 2*a, tested);
    }
}

int main(int argc, char **argv)
{
    int a;
    if (argc == 1) {
        for (a = 2; a <= LIMIT; ++a) check(a, 0);
        return EXIT_SUCCESS;
    }
    require(argc == 3 && !strcmp(argv[1], "--rows"), "usage --rows a");
    for (a = 2; a <= LIMIT; ++a) {
        char label[16];
        (void)snprintf(label, sizeof(label), "%d", a);
        if (!strcmp(label, argv[2])) {
            check(a, 1);
            return EXIT_SUCCESS;
        }
    }
    require(0, "side outside 2 through 40");
    return EXIT_FAILURE;
}
