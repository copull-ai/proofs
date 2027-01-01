/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * SPDX-FileCopyrightText: 2027 Natsuki Yamaguchi
 * Copull   https://copull.ai   https://github.com/copull-ai/proofs
 *
 * Finite checks for the inverse operator bound. All linear algebra in
 * the first test is binary. Circuit matrices use Gaussian integers
 * up to a common nonzero scalar. The cost test uses directed bounds.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { max_dim = 8, max_free = 16, cap = 2321, start = 945 };
typedef struct {
    uint32_t spaces, nonsingular, largest, samples;
    uint32_t group[2], block[3], margin, multiplications;
    uint64_t scalar_checks;
} Counts;

typedef struct {
    uint32_t base[max_dim], row[max_free], mask[max_free];
    uint32_t count;
} Pattern;

static uint32_t weight(uint32_t x)
{
    uint32_t w = 0;
    while (x != 0u) {
        x &= x-1u;
        ++w;
    }
    return w;
}

/* Rank by insertion, retaining one vector per leading position. */
static int full(const uint32_t *a, uint32_t dim, uint32_t mask)
{
    uint32_t i, span[2*max_dim] = {0};
    for (i = 0; i < dim; ++i) {
        uint32_t v = a[i] & mask, j = 0;
        while (v != 0u) {
            if ((v & 1u) != 0u) {
                if (span[j] == 0u) {
                    span[j] = v;
                    break;
                }
                v ^= span[j];
            }
            v >>= 1;
            ++j;
        }
        if (v == 0u) return 0;
    }
    return 1;
}

static int nondegenerate(const uint32_t *a, uint32_t dim)
{
    uint32_t i, j, gram[max_dim] = {0};
    for (i = 0; i < dim; ++i) {
        uint32_t dual = ((a[i] & 0x5555u) << 1) | ((a[i] & 0xaaaau) >> 1);
        for (j = 0; j < dim; ++j)
            gram[i] |= (weight(dual & a[j]) & 1u) << j;
    }
    return full(gram,dim,UINT32_MAX);
}

/* Compare the symplectic determinant with the parity of all invertible
 * projections retaining both columns of each selected qubit.
 */
static int pivot_test(const uint32_t *a, uint32_t dim, Counts *n)
{
    int good = nondegenerate(a,dim);
    uint32_t s, odd = 0;
    for (s = 0; s < (1u << dim); ++s) {
        uint32_t j, mask = 0;
        if (weight(s) != dim/2u) continue;
        for (j = 0; j < dim; ++j)
            if ((s & (1u << j)) != 0u) mask |= 3u << (2u*j);
        if (full(a,dim,mask)) ++odd;
    }
    if (good != (int)(odd & 1u)) return 0;
    if (dim > 4u) {
        ++n->samples;
        return 1;
    }
    ++n->spaces;
    if (good) ++n->nonsingular;
    if (odd > n->largest) n->largest = odd;
    return 1;
}

/* Each choice of pivot columns and free bits gives one reduced basis. */
static int pattern(Pattern *f, uint32_t m, uint32_t dim)
{
    uint32_t j, pivots = 0;
    for (j = 0; j < 2u*dim; ++j) {
        uint32_t i;
        if ((m & (1u << j)) != 0u) {
            f->base[pivots++] = 1u << j;
            continue;
        }
        for (i = 0; i < pivots; ++i) {
            if (f->count >= max_free) return 0;
            f->row[f->count] = i;
            f->mask[f->count] = 1u << j;
            ++f->count;
        }
    }
    return pivots == dim;
}

static int bases(uint32_t dim, Counts *n)
{
    uint32_t m;
    for (m = 0; m < (1u << (2u*dim)); ++m) {
        Pattern f = {{0},{0},{0},0};
        uint32_t v;
        if (weight(m) != dim) continue;
        if (!pattern(&f,m,dim)) return 0;
        for (v = 0; v < (1u << f.count); ++v) {
            uint32_t j, a[max_dim];
            for (j = 0; j < max_dim; ++j) a[j] = f.base[j];
            for (j = 0; j < f.count; ++j)
                if ((v & (1u << j)) != 0u) a[f.row[j]] |= f.mask[j];
            if (!pivot_test(a,dim,n)) return 0;
        }
    }
    return 1;
}

/* Systematic examples with 6 or 8 rows. The recurrence stays below
 * 2^25 and generates the right half of each sample matrix.
 */
static int larger(Counts *n)
{
    uint32_t j, dim, u = 17;
    for (dim = 6; dim <= 8u; dim += 2u) {
        for (j = 0; j < 4096u; ++j) {
            uint32_t i, a[max_dim] = {0};
            for (i = 0; i < dim; ++i) {
                u = (251u*u + 19u) % 65521u;
                a[i] = (1u << i) | ((u % (1u << dim)) << dim);
            }
            if (!pivot_test(a,dim,n)) return 0;
        }
    }
    return n->samples == 8192u;
}

static int spaces(Counts *n)
{
    if (!bases(2u,n) || n->spaces != 35u || n->nonsingular != 20u)
        return 0;
    if (!bases(4u,n) || n->spaces != 200822u || n->nonsingular != 91412u)
        return 0;
    return larger(n);
}

/* Encode a nonzero matrix by its projective ratios to the first
 * nonzero entry. At most 16 digits in base five fit in 38 bits.
 * Code 0 is the zero matrix. The other digits are 1, i, -1, -i.
 */
typedef struct { int a, b; } Gaussian;
static const Gaussian phase[] = {{0,0},{1,0},{0,1},{-1,0},{0,-1}};
typedef struct { Gaussian x[16]; } Matrix;
enum { group_size = 11520, slots = 32768, variants = 168 };
typedef struct {
    uint64_t code[group_size];
    uint32_t index[slots], total;
} Group;

static Gaussian add(Gaussian x, Gaussian y)
{
    Gaussian z = {x.a+y.a,x.b+y.b};
    return z;
}

static Gaussian negate(Gaussian x)
{
    Gaussian z = {-x.a,-x.b};
    return z;
}

static Gaussian rotate(Gaussian x)
{
    Gaussian z = {-x.b,x.a};
    return z;
}

static uint64_t encode(const Matrix *m, uint32_t len)
{
    Gaussian f = {0,0};
    uint32_t i;
    uint64_t key = 0;
    for (i = 0; i < len; ++i) {
        Gaussian v = m->x[i];
        uint32_t d;
        if (f.a == 0 && f.b == 0) f = v;
        if (v.a == 0 && v.b == 0) d = 0;
        else {
            Gaussian u = f;
            for (d = 1; d <= 4u; ++d) {
                if (u.a == v.a && u.b == v.b) break;
                u = rotate(u);
            }
            if (d == 5u) return UINT64_MAX;
        }
        key = key*5u + d;
    }
    return key;
}

static Matrix decode(uint64_t code, uint32_t len)
{
    Matrix m = {{{0,0}}};
    while (len != 0u) {
        --len;
        m.x[len] = phase[code % 5u];
        code /= 5u;
    }
    return m;
}

static int record(Group *g, uint64_t key)
{
    uint32_t hash, i;
    if (key == 0u || key == UINT64_MAX) return 0;
    hash = (uint32_t)(((key*65521u) ^ (key >> 13)) % slots);
    for (i = 0; i < slots; ++i) {
        uint32_t dst = (hash+i) % slots;
        uint32_t j = g->index[dst];
        if (j == 0u) {
            if (g->total >= group_size) return 0;
            g->code[g->total++] = key;
            g->index[dst] = g->total;
            return 1;
        }
        if (g->code[j-1u] == key) return 1;
    }
    return 0;
}

/* Left multiplication by H and S on either site, or a controlled
 * addition. Global factors are removed only after the full operation.
 */
static uint64_t action(const Matrix *m, uint32_t n, uint32_t op)
{
    Matrix a = {{{0,0}}};
    uint32_t i, j, bit = 1u << (op/2u);
    for (i = 0; i < n; ++i) {
        for (j = 0; j < n; ++j) {
            Gaussian v = m->x[i*n+j];
            if (op == 4u) {
                if ((i & 1u) != 0u) v = m->x[(i^2u)*n+j];
            } else if ((op & 1u) != 0u) {
                if ((i & bit) != 0u) v = rotate(v);
            } else {
                Gaussian other = m->x[(i^bit)*n+j];
                v = add(other, (i & bit) != 0u ? negate(v) : v);
            }
            a.x[i*n+j] = v;
        }
    }
    return encode(&a,n*n);
}

static int generate(Group *g, uint32_t n)
{
    Matrix a = {{{0,0}}};
    uint32_t i, j, ops = n == 2u ? 2u : 5u;
    for (i = 0; i < n; ++i) a.x[i*n+i] = phase[1];
    if (!record(g,encode(&a,n*n))) return 0;
    for (i = 0; i < g->total; ++i) {
        Matrix m = decode(g->code[i],n*n);
        for (j = 0; j < ops; ++j)
            if (!record(g,action(&m,n,j))) return 0;
    }
    return g->total == (n == 2u ? 24u : group_size);
}

static uint64_t project(const Matrix *m, uint32_t op)
{
    Matrix a = {{{0,0}}};
    uint32_t i, j;
    for (i = 0; i < 2u; ++i) {
        for (j = 0; j < 2u; ++j) {
            Gaussian v = m->x[2u*i+j];
            Gaussian u = op < 2u ? v : m->x[2u*i+1u-j];
            if (op >= 4u) u = rotate(u);
            if ((op < 2u || op >= 4u) && j == 1u) u = negate(u);
            if ((op & 1u) != 0u) u = negate(u);
            a.x[2u*i+j] = add(v,u);
        }
    }
    return encode(&a,4u);
}

static uint32_t nonzero(Gaussian v)
{
    return v.a != 0 || v.b != 0 ? 1u : 0u;
}

/* The projective matrix of a Clifford is a pointwise phase matrix
 * divided by the square root of the number w of entries in one row.
 * A one-site block is zero, a scalar Clifford, or a scalar multiple
 * of U(I+R)/2. Test the actual scale using squared Frobenius norms.
 */
static int classify(uint64_t code, const uint64_t *model, Counts *n)
{
    Matrix m = decode(code,16u), a = {{{0,0}}};
    uint32_t i, j, w = 0, f = 0;
    uint64_t key;
    for (i = 0; i < 4u; ++i) w += nonzero(m.x[i]);
    if (w != 1u && w != 2u && w != 4u) return 0;
    for (i = 0; i < 2u; ++i)
        for (j = 0; j < 2u; ++j) {
            Gaussian v = m.x[4u*i+j];
            a.x[2u*i+j] = v;
            f += nonzero(v);
        }
    key = encode(&a,4u);
    if (key == 0u) {
        ++n->block[0];
        return f == 0u;
    }
    for (i = 0; i < variants; ++i) {
        uint32_t rank = i < 24u ? 2u : 1u;
        if (model[i] == key) {
            ++n->block[rank];
            return f <= w*rank;
        }
    }
    return 0;
}

static int circuits(Counts *n)
{
    Group g = {{0},{0},0};
    uint64_t model[variants];
    uint32_t i, j;
    if (!generate(&g,2u)) return 0;
    n->group[0] = g.total;
    for (i = 0; i < g.total; ++i) {
        Matrix m = decode(g.code[i],4u);
        model[i] = g.code[i];
        for (j = 0; j < 6u; ++j) {
            uint64_t code = project(&m,j);
            if (code == UINT64_MAX || code == 0u) return 0;
            model[24u+6u*i+j] = code;
        }
    }
    memset(&g,0,sizeof g);
    if (!generate(&g,4u)) return 0;
    n->group[1] = g.total;
    for (i = 0; i < g.total; ++i)
        if (!classify(g.code[i],model,n)) return 0;
    return n->block[0] != 0u && n->block[1] != 0u && n->block[2] != 0u;
}

/* With z = exp(i pi/4), z^2 = i gives z(1+z) = z+i.
 * For the coefficient cost, (4-2 sqrt(2)) (2+sqrt(2)) = 4.
 */
static int expansion(void)
{
    Gaussian h = {1,1};
    int a = h.a*h.a - h.b*h.b, b = 2*h.a*h.b;
    int x = 4, y = -2, u = 2, v = 1;
    return a == 0 && b == 2 && x*u + 2*y*v == 4 && x*v + y*u == 0;
}

/* The price ladder is rounded outwards at every multiplication.
 * All products are below 2^43, including the control comparisons.
 */
static int bounds(Counts *n)
{
    const uint32_t expn[8] = {1,2,4,8,16,32,34,35};
    const uint32_t upper[8] = {11716,13727,18844,35510,126097,1590046,2182657,2557201};
    uint32_t i;
    if (7071u*7071u >= 2u*5000u*5000u || 7072u*7072u <= 2u*5000u*5000u)
        return 0;
    if (4u*10000u-4u*7071u != upper[0]) return 0;
    n->margin = 10000u;
    for (i = 1; i < 8u; ++i) {
        uint32_t j = i < 6u ? i-1u : 7u-i;
        uint64_t raw = (uint64_t)upper[i-1u]*upper[j];
        uint64_t ceiling = 10000u*(uint64_t)upper[i];
        if (expn[i] != expn[i-1u]+expn[j] || raw >= ceiling)
            return 0;
        if (ceiling-raw >= 10000u) return 0;
        if (ceiling-raw < n->margin) n->margin = (uint32_t)(ceiling-raw);
        ++n->multiplications;
    }
    return upper[7] < 256u*10000u && 27u*35u == start
        && 32u*35u == 1120u && 32u*8u == 256u && start+1120u+256u == cap;
}

#ifdef CHECK_SCALAR
extern uint64_t l_Budget_step(uint64_t z, uint64_t p, uint64_t s, uint64_t t);

/* A signed reference calculation independent of unsigned subtraction. */
static uint64_t reference(uint64_t z, uint64_t p, uint64_t s, uint64_t t)
{
    int x = z > cap ? cap : (int)z;
    int d = 2*(x-start) + (p != 0u ? 945 : 0)
          - (s != 0u ? 1120 : 0) - (t != 0u ? 256 : 0);
    if (d < -start) return 0;
    if (d >= cap-start) return cap;
    return (uint64_t)(start+d);
}

static int row(uint64_t z, Counts *n)
{
    const uint64_t choices[4] = {0,1,2,UINT64_MAX};
    uint32_t i, j, k;
    for (i = 0; i < 4u; ++i)
        for (j = 0; j < 4u; ++j)
            for (k = 0; k < 4u; ++k) {
                uint64_t p = choices[i], s = choices[j], t = choices[k];
                if (l_Budget_step(z,p,s,t) != reference(z,p,s,t)) return 0;
                ++n->scalar_checks;
            }
    return 1;
}

/* Compare full-width products by splitting each input into two
 * 32-bit parts. Both accumulated coefficients stay below 2^43.
 */
static int compare(uint64_t p, uint64_t s, uint64_t t)
{
    uint64_t a = 945u*(p & UINT32_MAX);
    uint64_t b = 1120u*(s & UINT32_MAX) + 256u*(t & UINT32_MAX);
    uint64_t u = 945u*(p >> 32) + (a >> 32);
    uint64_t v = 1120u*(s >> 32) + 256u*(t >> 32) + (b >> 32);
    return u < v || (u == v && (a & UINT32_MAX) < (b & UINT32_MAX));
}

static int digits(uint64_t p, uint64_t s, uint64_t t, uint32_t len, Counts *n)
{
    uint64_t z = start;
    while (len != 0u) {
        --len;
        z = l_Budget_step(z,(p >> len)&1u,(s >> len)&1u,(t >> len)&1u);
        if (z > cap) return 0;
        ++n->scalar_checks;
    }
    return (z < start) == compare(p,s,t);
}

static uint64_t sample(uint32_t *u)
{
    uint32_t i;
    uint64_t v = 0;
    for (i = 0; i < 4u; ++i) {
        *u = (251u * *u + 113u) % 65521u;
        v = (v << 16) | *u;
    }
    return v;
}

static int check_scalar(Counts *n)
{
    uint32_t j, seed = 41;
    const uint64_t extra[] = {UINT32_MAX,UINT64_MAX/2u,UINT64_MAX-1u,UINT64_MAX};
    for (j = 0; j <= cap+1u; ++j)
        if (!row(j,n)) return 0;
    for (j = 0; j < 4u; ++j)
        if (!row(extra[j],n)) return 0;
    for (j = 1; j <= 65536u; ++j) {
        uint32_t s = j % 23u;
        uint32_t t = 945u*j < 1120u*s ? 0u : (945u*j-1120u*s)/256u;
        if (!digits(j,s,t,32u,n) || !digits(j,s,t+1u,32u,n)) return 0;
    }
    for (j = 0; j < 8192u; ++j) {
        uint64_t p = sample(&seed);
        uint64_t s = sample(&seed);
        uint64_t t = sample(&seed);
        if (!digits(p,s,t,64u,n) || !digits(p,0u,t,64u,n)) return 0;
    }
    return digits(UINT64_MAX,0u,UINT64_MAX,64u,n)
        && digits(UINT64_MAX,UINT64_MAX,0u,64u,n)
        && digits(256u,0u,945u,64u,n);
}
#endif

int main(int argc, char **argv)
{
    Counts n = {0};
    if (argc > 2 || (argc == 2 && strcmp(argv[1],"--report") != 0)) return 2;
    if (!spaces(&n) || !circuits(&n) || !expansion() || !bounds(&n)) return 1;
    if (n.block[0] != 384u || n.block[1] != 4608u || n.block[2] != 6528u) return 1;
#ifdef CHECK_SCALAR
    if (!check_scalar(&n)) return 1;
#endif
    if (argc == 2) {
        printf("binary subspaces %" PRIu32 ", nondegenerate %" PRIu32 "\n",n.spaces,n.nonsingular);
        printf("larger matrices %" PRIu32 ", maximum pivots in small cases %" PRIu32 "\n",n.samples,n.largest);
        printf("projective Clifford counts %" PRIu32 " and %" PRIu32 "\n",n.group[0],n.group[1]);
        printf("block ranks 0, 1, 2 with counts %" PRIu32 ", %" PRIu32 ", %" PRIu32 "\n",
               n.block[0],n.block[1],n.block[2]);
        printf("PASS directed products %" PRIu32 ", minimum slack %" PRIu32 "\n",
               n.multiplications,n.margin);
#ifdef CHECK_SCALAR
        printf("PASS scalar steps %" PRIu64 "\n",n.scalar_checks);
#endif
    }
    return 0;
}
