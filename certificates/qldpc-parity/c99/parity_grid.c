/* SPDX-License-Identifier: MIT
 * Copyright (c) 2027 Natsuki Yamaguchi, "Copull"
 * https://copull.ai  https://github.com/copull-ai/proofs
 * Local inequalities and two independent graphic distance controls.
 */
#include <stdio.h>
#include <stdlib.h>

enum { Side = 6, Vertices = 36, Sites = 72, Degree = 5, Limit = 6 };
typedef struct {
    int a, b;
} Edge;
typedef struct {
    Edge e[Sites];
    int cnt[Vertices];
    int link[Vertices][Degree];
    int mark;
} Graph;
typedef struct {
    const Graph *g, *other;
    int seen[Vertices], used[Sites], count[Limit + 1], distance, bad;
} Test;

static void require(int ok)
{
    if (!ok) {
        fputs("failed\n", stderr);
        exit(1);
    }
}

static int groups(void)
{
    int m, h, f, gaps = 0, count = 0;
    for (m = 3; m <= 4; ++m)
        for (h = 1; h < m; ++h)
            for (f = 0; f <= h; ++f) {
                int k = 3 * (m - 1 - h) + h - f;
                int debit = h + f + 4 * (f == 0) + 2 * (h - f + (h == 1));
                int excess = k - debit;
                ++count;
                require(excess <= 2);
                if (excess > 0) {
                    require(m == 4 && h == 1 && f == 1 && excess == 2);
                    ++gaps;
                }
            }
    require(gaps == 1);
    return count;
}

/* Test twice each unit vector, including a separate deficit on the final group. */
static int ledger(void)
{
    int i, a[16] = {0};
    for (i = 0; i < 16; ++i) {
        int n, r, l, u, v, t, c, e, x, hm, hu, nh, lp, tp, lost;
        int s, marked, f, near, far, hv, twice, extra, j, cap, rhs, slack;
        int z, out, charge, expected;
        a[i] = 2;
        n = a[0]; r = a[1]; l = a[2]; u = a[3]; v = a[4];
        t = a[5]; c = a[6]; e = a[7]; x = a[8]; hm = a[9];
        hu = a[10]; nh = a[11]; lp = a[12]; tp = a[13]; lost = a[14];
        s = 2 * n - 4 * r + l + t;
        marked = l - u - a[15];
        f = 3 * s - marked - 2 * e - hm;
        near = r - s - v;
        far = 4 * near - u - f - hu - 2 * x;
        hv = t + 2 * nh - hm - hu;
        twice = 4 * v - far - hv - a[15];
        extra = 2 * t - hm + c;
        j = 2 * v + t + 2 * extra;
        require(twice == 2 * (2 * j - 4 * extra + 7 * n - 16 * r +
                      3 * l + u + t - nh + hu - e + x));
        cap = 2 * s + tp;
        rhs = 2 * e + 2 * (f - near + c - lost);
        slack = 2 * lp + tp - (12 * n - 26 * r + 4 * l + t + j);
        z = cap - rhs;
        require(slack == 2 * (l - marked) + 2 * (lp - e - lost) + z);
        out = x + t - nh + hu - 4 * extra - twice / 2 - e - lp + u;
        charge = out - 2 * slack;
        expected = 17 * n - 36 * r + 5 * l + 2 * t - 5 * lp - 2 * tp;
        require(charge == expected);
        a[i] = 0;
    }
    return i;
}

static int point(int x, int y)
{
    return (x + Side) % Side + Side * ((y + Side) % Side);
}

static void index_edges(Graph *g)
{
    int i;
    for (i = 0; i < Sites; ++i) {
        int a = g->e[i].a, b = g->e[i].b, j;
        require(a != b && a >= 0 && b >= 0 && a < Vertices && b < Vertices);
        for (j = 0; j < i; ++j) {
            Edge e = g->e[j];
            require((e.a != a || e.b != b) && (e.a != b || e.b != a));
        }
        require(g->cnt[a] < Degree && g->cnt[b] < Degree);
        g->link[a][g->cnt[a]++] = i;
        g->link[b][g->cnt[b]++] = i;
    }
}

static void make_pair(Graph *a, Graph *b)
{
    int x, y;
    for (y = 0; y < Side; ++y)
        for (x = 0; x < Side; ++x) {
            int v = point(x, y), i = 2 * v;
            a->e[i] = (Edge){v, point(x + 1, y)};
            a->e[i+1] = (Edge){v, point(x, y + 1)};
            b->e[i] = (Edge){v, point(x, y - 1)};
            b->e[i+1] = (Edge){v, point(x - 1, y)};
        }
    a->mark = 2 * point(1, 1);
    b->mark = 2 * point(2, 0) + 1;
    a->e[b->mark].b = point(1, 1);
    b->e[a->mark].b = point(2, 0);
    index_edges(a);
    index_edges(b);
}

static int mate(Edge e, int v)
{
    return e.a + e.b - v;
}

static void inspect(const Graph *g, const Graph *other)
{
    int u, one = 0, three = 0;
    for (u = 0; u < Vertices; ++u) {
        int p[Vertices] = {0}, i;
        require(g->cnt[u] >= 3);
        if (g->cnt[u] == 5) ++one;
        if (g->cnt[u] == 3) ++three;
        for (i = 0; i < g->cnt[u]; ++i) {
            Edge e = other->e[g->link[u][i]];
            p[e.a] ^= 1;
            p[e.b] ^= 1;
        }
        for (i = 0; i < Vertices; ++i) require(p[i] == 0);
    }
    require(one == 1 && three == 1);
    require(g->cnt[g->e[g->mark].a] + g->cnt[g->e[g->mark].b] == 8);
    require(g->cnt[g->e[g->mark].a] != 4);
}

static int cut(const Graph *g, const int *word)
{
    int color[Vertices] = {0}, queue[Vertices] = {0}, head = 0, tail = 1;
    color[0] = 1;
    while (head < tail) {
        int u = queue[head++], j;
        for (j = 0; j < g->cnt[u]; ++j) {
            int i = g->link[u][j], v = mate(g->e[i], u);
            int next = (color[u] - 1) ^ word[i];
            if (color[v] == 0) {
                color[v] = 1 + next;
                require(tail < Vertices);
                queue[tail++] = v;
            } else if (color[v] != 1 + next) return 0;
        }
    }
    require(tail == Vertices);
    return 1;
}

static void cycles(Test *s, int start, int u, int depth)
{
    int j;
    const Graph *g = s->g;
    for (j = 0; j < g->cnt[u]; ++j) {
        int i = g->link[u][j], v = mate(g->e[i], u), w = depth + 1;
        if (s->used[i] || v < start) continue;
        s->used[i] = 1;
        if (v == start) {
            ++s->count[w];
            if (!cut(s->other, s->used) && w < s->distance) s->distance = w;
            if (w <= 4 && s->used[s->other->mark] != 4 - w) ++s->bad;
        } else if (w < Limit && !s->seen[v]) {
            s->seen[v] = 1;
            cycles(s, start, v, w);
            s->seen[v] = 0;
        }
        s->used[i] = 0;
    }
}

static void check(const Graph *g, const Graph *other, int control)
{
    Test s = {0};
    int u;
    s.g = g;
    s.other = other;
    s.distance = Limit + 1;
    require(cut(g, s.used));
    for (u = 0; u < Vertices; ++u) cycles(&s, u, u, 0);
    require(s.distance == 6 && s.count[3] == 2 && s.count[4] == 68);
    require((s.bad != 0) == control);
    printf("lengths 3..6: %d %d %d %d distance %d rejected %d\n",
           s.count[3]/2, s.count[4]/2, s.count[5]/2, s.count[6]/2, s.distance, s.bad);
}

/* The single group in each direction is fed to the compiled word program. */
#include <stdint.h>
#include <stdint.h>
extern uint8_t l_QldpcCongruentProof_flag(uint64_t);
extern uint64_t l_QldpcCongruentProof_bit(uint8_t);
extern uint64_t l_CopullParity_rareSite(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_countStep(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint8_t l_QldpcCongruentProof_toggle(uint8_t, uint8_t);
extern uint8_t l_CopullParity_one(uint64_t);
extern uint8_t l_CopullParity_two(uint64_t);
extern uint64_t l_CopullParity_readEvent(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_rawStep(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_mark(uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_fitsWord(uint64_t, uint64_t);
extern uint8_t l_CopullParity_outsideWord(uint64_t, uint64_t);
extern uint8_t l_CopullParity_shapeWord(uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_capacityWord(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_insideWord(uint64_t, uint64_t, uint64_t, uint64_t);
extern uint8_t l_CopullParity_groupWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_rejectWord(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t l_CopullParity_nextFailure(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct {
    int root, single[Vertices], chosen[Vertices], used[Sites], marked, near, far;
    int hits, common, links, direct, internal;
} Counts;

typedef struct {
    uint64_t p, h, f, r, v, pool;
} GroupInput;

static int dropped(const Graph *g)
{
    for (int i=0;i<Vertices;++i) if (g->cnt[i]==5) return i;
    require(0);
    return -1;
}

static int incident(Edge e,int v)
{
    return e.a==v || e.b==v;
}

static void split_rows(const Graph *a,Counts *c)
{
    c->root=dropped(a);
    for (int u=0;u<Vertices;++u) c->chosen[u]=c->single[u]=-1;
    for (int i=0;i<Sites;++i) if (incident(a->e[i],c->root)) {
        int u=mate(a->e[i],c->root);
        require(c->single[u]<0);
        c->single[u]=i;
        ++c->marked;
    }
    for (int u=0;u<Vertices;++u) if (u!=c->root && c->single[u]<0) {
        for (int j=0;j<a->cnt[u];++j) {
            int i=a->link[u][j],x=mate(a->e[i],u);
            if (c->single[x]>=0) c->chosen[u]=i;
        }
        if (c->chosen[u]<0) ++c->far;
        else ++c->near;
        require(a->cnt[u]==4);
    }
    require(c->marked==5 && c->near==9 && c->far==21);
}

static void list_row(const Graph *b,Counts *c,int i,int j,int k,int l)
{
    int len=l<0?3:4;
    for (int u=0;u<Vertices;++u) if (b->cnt[u]==len && incident(b->e[i],u)
        && incident(b->e[j],u) && incident(b->e[k],u) && (l<0 || incident(b->e[l],u))) {
        require(i!=j && i!=k && j!=k && l!=i && l!=j && l!=k);
        ++c->used[i];
        ++c->used[j];
        ++c->used[k];
        if (l>=0) ++c->used[l];
        return;
    }
    require(0);
}

static void check_links(const Graph *a,const Graph *b,Counts *c)
{
    for (int u=0;u<Vertices;++u) if (c->chosen[u]>=0) {
        int p=c->chosen[u],x=mate(a->e[p],u);
        for (int j=0;j<a->cnt[u];++j) {
            int q=a->link[u][j],y=mate(a->e[q],u);
            if (p==q || c->single[y]<0) continue;
            list_row(b,c,p,q,c->single[x],c->single[y]);
            ++c->links;
        }
    }
    require(c->links==3);
}

static void check_edges(const Graph *a,const Graph *b,Counts *c)
{
    for (int i=0;i<Sites;++i) {
        int x=a->e[i].a,y=a->e[i].b;
        int u=c->single[x],v=c->single[y],p=c->chosen[x],q=c->chosen[y];
        if (incident(a->e[i],c->root)) continue;
        if (u>=0 && v>=0) {
            list_row(b,c,i,u,v,-1);
            ++c->direct;
        } else if (p>=0 && q>=0) {
            int j=c->single[mate(a->e[p],x)],k=c->single[mate(a->e[q],y)];
            require((i==b->mark)^(p==b->mark)^(q==b->mark)^(j==b->mark)^(k==b->mark));
            ++c->hits;
        } else if (u<0 && v<0 && p<0 && q<0) ++c->internal;
    }
    require(c->direct==1 && c->hits==2 && c->internal==32);
}

static GroupInput read_change(const Graph *a,const Graph *b)
{
    Counts c={0};
    int out=dropped(b);
    split_rows(a,&c);
    check_links(a,b,&c);
    check_edges(a,b,&c);
    for (int i=0;i<Sites;++i) if (incident(a->e[i],c.root)) {
        int simple=incident(b->e[i],out);
        require(c.used[i]==2-simple);
        if (simple) {
            require(i==a->mark || i==b->mark);
            ++c.common;
        }
    }
    require(c.common==2 && a->mark!=b->mark);
    require(incident(a->e[b->mark],c.root));
    require(a->cnt[mate(a->e[b->mark],c.root)]==4);
    require(b->cnt[mate(b->e[b->mark],out)]==3);
    return (GroupInput){1,1,1,2,(uint64_t)c.hits,(uint64_t)(c.common-1)};
}

static void alternate(const Graph *a,const Graph *b)
{
    GroupInput row[2]={read_change(a,b),read_change(b,a)};
    unsigned limit=30*Sites+2;
    uint64_t old=0;
    for (unsigned i=0;i<limit;++i) {
        GroupInput g=row[i%2];
        uint64_t cost=l_CopullParity_rawStep(0,g.p,g.h,g.f,g.r);
        old=l_CopullParity_nextFailure(old,g.p,g.h,g.f,g.r,g.v);
        old=l_CopullParity_mark(old,cost,g.pool);
        require(cost==1 && old==0);
    }
    require(l_CopullParity_mark(old,1,0)==1);
    require(l_CopullParity_nextFailure(old,1,1,1,2,7)==1);
    printf("changes %u, two adverse cases rejected\n",limit);
}

int main(void)
{
    Graph a = {0}, b = {0};
    printf("local cases %d basis directions %d\n", groups(), ledger());
    make_pair(&a, &b);
    inspect(&a, &b);
    inspect(&b, &a);
    check(&a, &b, 0);
    check(&b, &a, 0);
    alternate(&a,&b);
    a.mark = 0;
    check(&b, &a, 1);
    return 0;
}
