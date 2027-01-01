/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Counts all distinct fault sets of sizes one through four, including
 * repeated detector columns. Input is a flattened detector error model.
 * The signature only indexes candidates. Every equality is checked on
 * all detector bits. No random or numerical tests decide membership.
 */
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>

enum { WORDS = 40, MAXCOL = 65535, LIMIT = 16384, PARTS = 2048 };
typedef struct {
    uint64_t bits[WORDS];
    uint64_t label, key;
} Column;
typedef struct {
    Column *col;
    unsigned n, words;
    uint64_t count[5][2], examined, pairs;
    unsigned *heads, *next;
    FILE *triples;
} Model;

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "Input or arithmetic error: %s\n", why);
        exit(EXIT_FAILURE);
    }
}
static void *space(size_t n, size_t width) {
    void *p;
    require(n && width && n <= SIZE_MAX / width, "size");
    p = calloc(n, width);
    if (!p) require(0, "storage");
    return p;
}
static uint64_t tag(unsigned bit) {
    uint64_t x = (uint64_t)bit + UINT64_C(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30u)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27u)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31u);
}
static unsigned target(const char *s, unsigned limit) {
    char *end;
    unsigned long k;
    errno = 0;
    require(*s >= '0' && *s <= '9', "target number");
    k = strtoul(s, &end, 10);
    require(!errno && end != s && *end == 0 && k < limit, "target range");
    return (unsigned)k;
}
static void load_model(Model *m, FILE *in) {
    char line[LIMIT];
    while (fgets(line, sizeof line, in)) {
        char *s;
        Column *c;
        unsigned word;
        require(strchr(line, '\n') != NULL || feof(in), "long line");
        s = strtok(line, " \t\r\n");
        if (!s || *s == '#' || !strncmp(s, "detector(", 9) ||
            !strcmp(s, "detector") || !strcmp(s, "logical_observable")) continue;
        require(!strncmp(s, "error(", 6) && s[strlen(s)-1u] == ')', "expected flat error");
        require(m->n + 1u < MAXCOL, "column limit");
        c = &m->col[++m->n]; /* Column zero is the empty set. */
        while ((s = strtok(NULL, " \t\r\n")) != NULL) {
            unsigned k;
            if (*s == '#') break;
            if (!strcmp(s, "^")) continue;
            require(*s == 'D' || *s == 'L', "unknown target");
            k = target(s + 1, *s == 'D' ? 64u * WORDS : 64u);
            if (*s == 'L') {
                c->label ^= UINT64_C(1) << k;
            } else {
                word = k / 64u;
                c->bits[word] ^= UINT64_C(1) << (k & 63u);
                c->key ^= tag(k);
                if (m->words <= word) m->words = word + 1u;
            }
        }
        for (word = 0; word < m->words && !c->bits[word]; ++word) {}
        if (word == m->words) ++m->count[1][c->label != 0u];
    }
    require(!ferror(in) && m->n != 0u, "empty or unreadable input");
}
static unsigned part(uint64_t key) {
    return (unsigned)(key >> 32u) & (PARTS - 1u);
}
static void partition(Model *m) {
    unsigned i;
    m->heads = space(PARTS, sizeof *m->heads);
    m->next = space((size_t)m->n + 1u, sizeof *m->next);
    for (i = 1u; i <= m->n; ++i) {
        unsigned b = part(m->col[i].key);
        unsigned j;
        for (j = m->heads[b]; j; j = m->next[j]) {
            if (m->col[i].key == m->col[j].key &&
                !memcmp(m->col[i].bits, m->col[j].bits, m->words * sizeof(uint64_t))) {
                ++m->count[2][m->col[i].label != m->col[j].label];
            }
        }
        m->next[i] = m->heads[b];
        m->heads[b] = i;
    }
}
typedef struct { uint32_t key, pair, next; } Entry;
typedef struct {
    Entry *entries;
    uint32_t *head, used, capacity, mask;
} Table;
static void check_equal(Model *m, unsigned a, unsigned b, unsigned c, unsigned d) {
    const Column *h = m->col;
    unsigned i, flip;
    if (a == c || a == d || b == c || b == d) return;
    ++m->examined;
    for (i = 0; i < m->words; ++i) {
        if ((h[a].bits[i] ^ h[b].bits[i] ^ h[c].bits[i] ^ h[d].bits[i]) != 0u) return;
    }
    flip = (h[a].label ^ h[b].label ^ h[c].label ^ h[d].label) != 0u ? 1u : 0u;
    if (a && c) {
        ++m->count[4][flip];
    } else {
        unsigned first = a ? d : b;
        unsigned second = a ? a : c;
        unsigned third = a ? b : d;
        ++m->count[3][flip];
        if (m->triples && first < second) {
            require(fprintf(m->triples, "%u %u %u %u\n", first - 1u,
                            second - 1u, third - 1u, flip) > 0, "write triples");
        }
    }
}
static void insert_pair(Model *m, Table *t, unsigned a, unsigned b) {
    uint32_t key = (uint32_t)(m->col[a].key ^ m->col[b].key);
    uint32_t address = key & t->mask;
    uint32_t i = t->head[address];
    Entry *v = t->entries;
    for (; i; i = v[i].next) {
        if (v[i].key == key) {
            uint32_t p = v[i].pair;
            check_equal(m, a, b, p >> 16u, p & 65535u);
        }
    }
    if (t->used == t->capacity) {
        uint32_t cap = t->capacity * 2u;
        Entry *tmp;
        require(cap > t->capacity && cap <= (UINT32_C(1) << 26u), "pair table");
        tmp = realloc(t->entries, ((size_t)cap + 1u) * sizeof *tmp);
        if (!tmp) require(0, "pair storage");
        t->entries = v = tmp;
        t->capacity = cap;
    }
    ++t->used;
    v[t->used].key = key;
    v[t->used].pair = ((uint32_t)a << 16u) | (uint32_t)b;
    v[t->used].next = t->head[address];
    t->head[address] = t->used;
}
static void census(Model *m) {
    Table t;
    unsigned h, i, j;
    uint64_t total = (uint64_t)m->n * (m->n + 1u) / 2u;
    t.capacity = 1024u;
    while ((uint64_t)t.capacity * PARTS < total) t.capacity *= 2u;
    t.mask = t.capacity - 1u;
    t.entries = space((size_t)t.capacity + 1u, sizeof *t.entries);
    t.head = space(t.capacity, sizeof *t.head);
    for (h = 0; h < PARTS; ++h) {
        t.used = 0;
        memset(t.head, 0, ((size_t)t.mask + 1u) * sizeof *t.head);
        for (j = m->heads[h]; j; j = m->next[j]) insert_pair(m, &t, 0, j);
        for (i = 1u; i <= m->n; ++i) {
            unsigned b = part(m->col[i].key) ^ h;
            for (j = m->heads[b]; j > i; j = m->next[j]) insert_pair(m, &t, i, j);
        }
        m->pairs += t.used;
    }
    require(m->pairs == total, "incomplete pair partition");
    for (i = 3; i <= 4; ++i) {
        for (j = 0; j < 2; ++j) {
            require(m->count[i][j] % 3u == 0u, "three pairings per set");
            m->count[i][j] /= 3u;
        }
    }
    free(t.entries);
    free(t.head);
}
int main(int argc, char **argv) {
    Model m = {0};
    unsigned k;
    FILE *in;
    require(argc == 2 || argc == 3, "use model.dem [triples.txt]");
    in = fopen(argv[1], "r");
    require(in != NULL, "open input");
    m.col = space(MAXCOL, sizeof *m.col);
    load_model(&m, in);
    require(fclose(in) == 0, "close input");
    if (argc == 3) {
        m.triples = fopen(argv[2], "w");
        require(m.triples != NULL, "open triples");
    }
    partition(&m);
    census(&m);
    if (m.triples) require(fclose(m.triples) == 0, "close triples");
    printf("{\"columns\":%u,\"pairs\":%" PRIu64 ",\"verified_candidates\":%" PRIu64
           ",\"neutral_and_logical\":[", m.n, m.pairs, m.examined);
    for (k = 1; k <= 4; ++k)
        printf("%s[%" PRIu64 ",%" PRIu64 "]", k == 1 ? "" : ",", m.count[k][0], m.count[k][1]);
    puts("]}");
    free(m.next);
    free(m.heads);
    free(m.col);
    return ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
