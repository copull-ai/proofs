/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Finite independent controls. All loops below have explicit limits.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t U;
#define B UINT64_C(65536)
#define FAMILIES UINT32_C(32768)
#define LAST_PERIOD 1682u

static void verify(int ok, const char *why) {
    if (!ok) {
        (void)fprintf(stderr, "failed %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static U sq(U x) { return x * x; }
static U cost(U n) { return n == 0 ? 1u : n; }
static U w(U n) { return sq(2u * n + 1u); }

static U sub(U a, U b, U m) {
    return (a % m + m - b % m) % m;
}

/* Compare complex multiplication and the independent Chebyshev recurrence.
 * Differential of (x,y) is (-y,x). Test even, odd and composite moduli. */
static U circle(U x, U y, U m) {
    U k, probes = 0;
    U c = 1u % m, s = 0, u = 0, v = 0;
    U before = c, current = x;
    for (k = 1; k <= 2001; ++k) {
        U a = sub(x*c, y*s, m);
        U b = (y*c + x*s) % m;
        U du = sub(x*u, y*v + y*c + x*s, m);
        U dv = sub(y*u + x*v + x*c, y*s, m);
        U next = sub(2u * x * current, before, m);
        verify(a == current && (a*a + b*b) % m == 1u % m, "rotation");
        verify(du == sub(0, k*b, m) && dv == k*a % m, "tangent");
        if ((k & 1u) != 0) {
            U p = a*a % m;
            U slope = 2u*a*du % m;
            verify(sq(slope) % m == 4u*sq(k)*p*sub(1, p, m) % m, "cleared Fisher");
            ++probes;
        }
        before = current;
        current = next;
        c = a;
        s = b;
        u = du;
        v = dv;
    }
    return probes;
}

static void rotations(void) {
    U m, x, y, count = 0;
    for (m = 1; m <= 32; ++m)
        for (x = 0; x < m; ++x)
            for (y = 0; y < m; ++y)
                if ((x*x + y*y) % m == 1u % m) count += circle(x, y, m);
    (void)printf("PASS %" PRIu64 " odd rotations in residue rings of orders 1 through 32\n",
                 count);
}

static U exchanges(U m) {
    U a, b, pairs = 0;
    for (a = 0; a <= m + 1u; ++a) {
        U lhs = m*w(a), rhs = w(m)*cost(a);
        verify((lhs <= rhs) == (a <= m), "depth boundary");
        verify((lhs == rhs) == (a == m), "equality boundary");
    }
    for (a = 1; a <= m; ++a) {
        for (b = 1; b <= m; ++b) {
            U u = a + b > m ? m : a + b;
            U v = a + b - u;
            U z = v == 0 ? 0 : w(v);
            verify(w(u) + z >= w(a) + w(b), "sum under transfer");
            verify(w(u)*z <= w(a)*w(b), "product under transfer");
            ++pairs;
        }
    }
    return pairs;
}

/* Every set is encoded by a mask on 1,3,...,29. Membership in a class
 * is checked by exact modular return, independently of the cover test. */
static uint32_t returns(U z, U T) {
    unsigned i;
    uint32_t mask = 0;
    for (i = 0; i < 15u; ++i) {
        if (((2u * i + 1u) * z) % T == 0) mask |= UINT32_C(1) << i;
    }
    return mask;
}

static void subsets(uint8_t set[FAMILIES], uint32_t mask) {
    uint32_t i = mask;
    if (set[mask] != 0) return;
    do {
        set[i] = 1u;
        if (i == 0) break;
        i = (i - 1u) & mask;
    } while (i != mask);
}

static void folded(void) {
    uint8_t collision[FAMILIES] = {0}, covered[FAMILIES] = {0};
    uint8_t seen[LAST_PERIOD + 1u] = {0};
    uint32_t mask[LAST_PERIOD], i, T, g, s, p, q, grids = 0, count = 0;
    for (p = 2; p <= 29; ++p) {
        for (q = 2; q <= p; ++q) {
            subsets(covered, returns(1, p) | returns(1, q));
            T = 2u*p*q;
            if (seen[T]) continue;
            seen[T] = 1u;
            ++grids;
            for (g = 1; g < T; ++g) mask[g] = returns(g, T);
            for (g = 1; g <= T/2u; ++g) {
                for (s = g; s <= T - g; s += 2u) {
                    subsets(collision, mask[g] | mask[s]);
                }
            }
        }
    }
    for (i = 1; i < FAMILIES; ++i) {
        verify(collision[i] == covered[i], "fold classification");
        count += collision[i];
    }
    verify(count == 426u && grids == 285u, "finite covers");
    (void)printf("PASS 32767 nonempty supports on 285 grids, 426 ambiguous\n");
}

static U smaller(U x, U y) { return x < y ? x : y; }

static U floor_root(U z) {
    U k = 0;
    while (sq(k + 1u) <= z) ++k;
    return k;
}

static void one_test(U n, const U p[3], const U q[3]) {
    U minimum = n + 1u, affinity = 0, overlap = 0;
    unsigned dec, i;
    for (i = 0; i < 3; ++i) {
        overlap += smaller(p[i], q[i]);
        affinity += floor_root(p[i]*q[i]);
    }
    for (dec = 0; dec < 8u; ++dec) {
        U risk = 0;
        for (i = 0; i < 3; ++i) risk += ((dec >> i) & 1u) ? p[i] : q[i];
        minimum = smaller(minimum, risk);
    }
    verify(minimum == overlap && sq(affinity) + sq(n - overlap) <= sq(n), "test overlap");
}

static void testing(void) {
    U n, a, b, c, d, count = 0;
    for (n = 1; n <= 19; ++n)
        for (a = 0; a <= n; ++a)
            for (b = 0; b <= n-a; ++b)
                for (c = 0; c <= n; ++c)
                    for (d = 0; d <= n-c; ++d) {
                        U p[3] = {a, b, n-a-b};
                        U q[3] = {c, d, n-c-d};
                        one_test(n, p, q);
                        ++count;
                    }
    (void)printf("PASS %" PRIu64 " equal-mass pairs, all eight decision rules\n", count);
}

/* At angles k*pi/6 for k=0..3, degree 3 alternates success and failure.
 * The nearest-neighbor test sees no overlap, the second gap sees two. */
static void valley(void) {
    U g, i, e, f, r, running = 0, raw[4] = {0}, bound[4] = {0};
    for (g = 1; g < 4; ++g)
        for (i = 0; i + g < 4; ++i)
            if (i % 2u == (i+g) % 2u) ++raw[g];
    for (g = 3; g > 0; --g) {
        if (raw[g] > running) running = raw[g];
        bound[g] = running;
    }
    verify(raw[1] == 0 && raw[2] == 2 && bound[1] == 2, "filled valley");
    for (r = 1; r < 4; ++r) {
        U best = 4;
        for (e = 0; e <= 6; ++e) {
            for (f = 0; f <= 6; ++f) {
                U tail = 0;
                for (i = 0; i < 4; ++i) {
                    U twice = i % 2u == 0 ? e : f;
                    if (2u*i + r <= twice || twice + r <= 2u*i) ++tail;
                }
                best = smaller(best, tail);
            }
        }
        verify(best == bound[r], "sharp lattice tail");
    }
    (void)puts("PASS 49 two-outcome estimates, raw 0 2 0, envelope and minimum tail 2 2 0");
}

static unsigned bits(U maximum) {
    unsigned size = 0;
    while (maximum != 0) {
        ++size;
        maximum /= 2u;
    }
    return size;
}

static void states(U m, U j) {
    U u, q, k, pairs = 0, solutions = 0, physical = 0, count;
    U spare = B - 1u - m - j;
    U d = 2u*m+1u, e = 2u*j+1u;
    for (u = 1; u < B; ++u) {
        U y = u*d - 1u;
        if (y % e == 0 && y / e < B) ++solutions;
    }
    for (q = 0; q < B; ++q) pairs += w(m)*q/m + 1u;
    for (k = 0; k <= spare/m; ++k) physical += spare - k*m + 1u;
    verify(solutions > 0 && pairs <= UINT64_MAX / solutions, "state count range");
    count = pairs*solutions;
    (void)printf("M=%" PRIu64 " i=%" PRIu64 " j=%" PRIu64 " pairs=%" PRIu64
                 " witnesses=%" PRIu64 " valid=%" PRIu64 " bits=%u unused=%" PRIu64
                 " extensions=%" PRIu64 " extension_bits=%u\n",
                 m, m, j, pairs, solutions, count, bits(count), UINT64_MAX - count,
                 physical, bits(physical));
}

int main(void) {
    static const U m[] = {125, 260, 540, 1000};
    static const U j[] = {112, 226, 465, 639};
    U pairs = 0;
    size_t i;
    rotations();
    folded();
    testing();
    valley();
    for (i = 0; i < 4; ++i) {
        pairs += exchanges(m[i]);
        states(m[i], j[i]);
    }
    (void)printf("PASS %" PRIu64 " positive-depth redistributions\n", pairs);
    return EXIT_SUCCESS;
}
