/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Discrete powered-descent solver. The integer iteration proposes packets.
 * The independently compiled checker decides whether a packet can be used.
 */
#include "gfold_int_solver.h"

#if GFOLD_N != 32
#error This solver uses the moments for 32 intervals.
#endif

#define PRIMAL_LIMIT (INT64_C(100) * GFOLD_S)
#define DUAL_LIMIT (INT64_C(128) * GFOLD_S)
#define SLOPE_SCALE INT64_C(51200)
#define STEP_DIVISOR INT64_C(16)
#define MOMENT_SCALE INT64_C(10912)

typedef struct { uint64_t hi, lo; } Wide;
typedef struct { int64_t total[3], moment[3], direction[3]; } Endpoint;
typedef struct { int64_t u[GFOLD_N][3], s[GFOLD_N]; } Primal;
typedef struct {
    int64_t thrust[4], slope[3];
    int64_t lower, upper, tilt;
} Multipliers;
typedef struct { Multipliers step[GFOLD_N]; int64_t dry; } Dual;
typedef struct {
    Primal x, old;
    Dual y;
    Endpoint goal;
    int64_t best;
} Search;

static int within(int64_t x, int64_t limit)
{
    return -limit <= x && x <= limit;
}

/* Signed nearest division with halfway cases away from zero.
 * The denominator is positive and the arguments have magnitude below 2^60.
 */
static int64_t nearest(int64_t x, int64_t d)
{
    return (x + (x < 0 ? -(d / 2) : d / 2)) / d;
}

static int64_t maximum(int64_t x, int64_t y)
{
    return x > y ? x : y;
}

static uint64_t magnitude(int64_t v)
{
    return v < 0 ? (uint64_t)(-(v + 1)) + UINT64_C(1) : (uint64_t)v;
}

/* A limb square for every unsigned 64-bit input. The middle sum has
 * fewer than 34 bits. Its carry contributes to the upper word.
 */
static Wide square_u64(uint64_t x)
{
    const uint64_t mask = UINT64_C(4294967295);
    const uint64_t a = x >> 32;
    const uint64_t b = x & mask;
    const uint64_t p = a * b;
    const uint64_t q = b * b;
    const uint64_t m = (q >> 32) + 2 * (p & mask);
    Wide w;
    w.lo = ((m & mask) << 32) | (q & mask);
    w.hi = a * a + 2 * (p >> 32) + (m >> 32);
    return w;
}

static Wide add_wide(Wide a, Wide b)
{
    Wide c;
    c.lo = a.lo + b.lo;
    c.hi = a.hi + b.hi + (uint64_t)(c.lo < a.lo);
    return c;
}

static int less(Wide a, Wide b)
{
    return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo);
}

/* Set each candidate bit exactly when its square fits. */
static uint64_t isqrt_u128(Wide a)
{
    uint64_t root = 0;
    int i;
    if (a.hi == 0) {
        for (i = 31; i >= 0; --i) {
            const uint64_t trial = root | (UINT64_C(1) << i);
            if (trial * trial <= a.lo) {
                root = trial;
            }
        }
    } else {
        for (i = 63; i >= 0; --i) {
            const uint64_t trial = root | (UINT64_C(1) << i);
            if (!less(a, square_u64(trial))) {
                root = trial;
            }
        }
    }
    return root;
}

/* All inputs here have component magnitudes at most 10^16. */
static int64_t length(const int64_t *x, int dim, int upward)
{
    Wide norm = {0, 0};
    uint64_t r;
    int i;
    for (i = 0; i < dim; ++i) {
        norm = add_wide(norm, square_u64(magnitude(x[i])));
    }
    r = isqrt_u128(norm);
    if (upward && less(square_u64(r), norm)) {
        ++r;
    }
    return (int64_t)r;
}

/* Truncation toward zero following an outward length rounding keeps this
 * vector in the closed ball, including when the input is zero.
 */
static void unit_ball(const int64_t x[3], int64_t out[3])
{
    const int64_t n = maximum(1, length(x, 3, 1));
    int i;
    for (i = 0; i < 3; ++i) {
        out[i] = x[i] * GFOLD_S / n;
    }
}

static uint32_t validate(const GFoldProblem *p)
{
    int i;
    for (i = 0; i < 3; ++i) {
        if (!within(p->r0[i], GFOLD_MAX_POSITION) ||
            !within(p->v0[i], GFOLD_MAX_VELOCITY)) {
            return GFOLD_STATE_RANGE;
        }
    }
    if (!within(p->z0, GFOLD_MAX_LOG) || !within(p->z_dry, GFOLD_MAX_LOG) ||
        p->z_dry > p->z0 || p->z0 - p->z_dry > GFOLD_MAX_BURN) {
        return GFOLD_LOG_RANGE;
    }
    if (p->g0 <= 0 || p->g0 > GFOLD_MAX_GRAVITY ||
        p->amin <= 0 || p->amin > p->amax || p->amax > GFOLD_MAX_LIMIT) {
        return GFOLD_PARAMETER_RANGE;
    }
    if (p->p_gs <= 0 || p->p_gs > GFOLD_MAX_RATIO ||
        p->q_gs <= 0 || p->q_gs > GFOLD_MAX_RATIO ||
        p->p_tilt <= 0 || p->p_tilt >= p->q_tilt ||
        p->q_tilt > GFOLD_MAX_RATIO) {
        return GFOLD_RATIO_RANGE;
    }
    return GFOLD_OK;
}

static uint32_t infeasible(GFoldSolverReport *r, uint32_t reason,
                           int64_t lhs, int64_t rhs)
{
    r->reason = reason;
    r->witness = lhs;
    r->bound = rhs;
    return GFOLD_INFEASIBLE;
}

/* Every feasible trajectory has sum(sigma) <= budget. The integral upper
 * bound also holds for continuous slacks because the division rounds up.
 */
static int64_t fuel_cap(const GFoldProblem *p)
{
    const int64_t dry = p->z0 - p->z_dry;
    const int64_t top = GFOLD_N * p->amax * (GFOLD_Z + dry);
    const int64_t upper = (top + GFOLD_Z - 1) / GFOLD_Z;
    return dry < upper ? dry : upper;
}

/* Endpoint numerators before any grid division. The two norms express
 * necessary conditions from the constant and centred linear weights.
 */
static uint32_t separate(const GFoldProblem *p, const Endpoint *a,
                         GFoldSolverReport *r)
{
    const int64_t fuel = fuel_cap(p);
    const int64_t need = GFOLD_N * p->amin;
    int64_t h[2], x, y;
    h[0] = p->q_gs * p->r0[0];
    h[1] = p->q_gs * p->r0[1];
    x = length(h, 2, 1);
    y = p->p_gs * p->r0[2];
    if (x > y) {
        return infeasible(r, GFOLD_ABORT_INITIAL, x, y);
    }
    if (need > fuel) {
        return infeasible(r, GFOLD_ABORT_MIN_BURN, need, fuel);
    }
    x = length(a->total, 3, 1);
    if (x > 5 * fuel) {
        return infeasible(r, GFOLD_ABORT_IMPULSE, x, 5 * fuel);
    }
    x = length(a->moment, 3, 1);
    if (x > 25 * 31 * fuel) {
        return infeasible(r, GFOLD_ABORT_MOMENT, x, 25 * 31 * fuel);
    }
    x = p->p_tilt * maximum(length(a->total, 3, 0), 5 * need);
    y = p->q_tilt * a->total[2];
    if (x > y) {
        return infeasible(r, GFOLD_ABORT_TILT, x, y);
    }
    return GFOLD_SOLVED;
}

static uint32_t endpoints(const GFoldProblem *p, Endpoint *a, GFoldSolverReport *r)
{
    int i;
    uint32_t status;
    for (i = 0; i < 3; ++i) {
        a->total[i] = (i == 2 ? 5 * GFOLD_N * p->g0 : 0) - p->v0[i];
        a->moment[i] = p->r0[i] + 160 * p->v0[i];
    }
    status = separate(p, a, r);
    if (status != GFOLD_SOLVED) {
        return status;
    }
    for (i = 0; i < 3; ++i) {
        if (a->total[i] % 5) {
            r->reason = GFOLD_ABORT_V_GRID;
            return GFOLD_OFF_GRID;
        }
        if (a->moment[i] % 25) {
            r->reason = GFOLD_ABORT_R_GRID;
            return GFOLD_OFF_GRID;
        }
        a->total[i] /= 5;
        a->moment[i] /= 25;
        if ((a->total[i] + a->moment[i]) % 2) {
            r->reason = GFOLD_ABORT_PARITY;
            return GFOLD_OFF_GRID;
        }
    }
    unit_ball(a->total, a->direction);
    return GFOLD_SOLVED;
}

static int64_t weight(int k)
{
    return 2 * k - 31;
}

/* Repair the two small residuals left by nearest rounding. The first
 * residual is at most 16 and the centred residual is at most 256.
 */
static int repair(Primal *x, int i, int64_t sum, int64_t moment)
{
    const int64_t twice = moment + 31 * sum;
    int64_t j, q, rem;
    if (!within(sum, 16) || !within(moment, 256) || twice % 2) {
        return 0;
    }
    j = twice / 2;
    q = j / 31;
    rem = j % 31;
    x->u[31][i] += q;
    x->u[0][i] += sum - q;
    if (rem) {
        const int sign = rem < 0 ? -1 : 1;
        x->u[sign * rem][i] += sign;
        x->u[0][i] -= sign;
    }
    return 1;
}

/* The two rows 1 and (2k-31) are orthogonal with squared lengths 32 and
 * 10912. This is their affine projection followed by integer repair.
 */
static int project_axis(Primal *x, const Endpoint *goal, int i)
{
    int64_t a = goal->total[i], b = goal->moment[i];
    int64_t s, t;
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        a -= x->u[k][i];
        b -= weight(k) * x->u[k][i];
    }
    s = a;
    t = b;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t d = nearest(341 * a + weight(k) * b, MOMENT_SCALE);
        x->u[k][i] += d;
        s -= d;
        t -= weight(k) * d;
    }
    if (!repair(x, i, s, t)) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (!within(x->u[k][i], PRIMAL_LIMIT)) {
            return 0;
        }
    }
    return 1;
}

static int project(Primal *x, const Endpoint *a)
{
    return project_axis(x, a, 0) && project_axis(x, a, 1) && project_axis(x, a, 2);
}

static int seed(Search *b)
{
    int k, i;
    b->y.dry = 0;
    b->best = GFOLD_MAX_BURN + 1;
    for (k = 0; k < GFOLD_N; ++k) {
        for (i = 0; i < 3; ++i) {
            b->x.u[k][i] = 0;
        }
    }
    if (!project(&b->x, &b->goal)) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        Multipliers *m = &b->y.step[k];
        const int64_t v = length(b->x.u[k], 3, 1);
        if (v > PRIMAL_LIMIT) {
            return 0;
        }
        b->x.s[k] = b->old.s[k] = v;
        unit_ball(b->x.u[k], m->thrust);
        m->thrust[3] = -GFOLD_S;
        m->lower = m->upper = m->tilt = 0;
        for (i = 0; i < 3; ++i) {
            m->slope[i] = 0;
            b->old.u[k][i] = b->x.u[k][i];
        }
    }
    return 1;
}

/* Projection to the polar of the Lorentz cone. The middle case uses a
 * radius rounded down after replacing the length by its integer ceiling.
 * Truncating each scaled coordinate towards zero preserves containment.
 */
static int polar(int64_t *a, int dim)
{
    const int64_t r = length(a, dim, 1);
    const int64_t t = a[dim];
    int i;
    if (t >= r) {
        for (i = 0; i <= dim; ++i) {
            a[i] = 0;
        }
    } else if (t > -r) {
        const int64_t radius = (r - t) / 2;
        for (i = 0; i < dim; ++i) {
            a[i] = a[i] * radius / r;
        }
        a[dim] = -radius;
    }
    return within(a[dim], DUAL_LIMIT);
}

static int scalar_dual(int64_t *a, int64_t residual)
{
    *a = maximum(0, *a + nearest(residual, STEP_DIVISOR));
    return *a <= DUAL_LIMIT;
}

static int64_t ratio(int64_t x, int64_t p, int64_t q)
{
    return nearest(x * p, q);
}

static int64_t slope_scale(const GFoldProblem *p, int64_t x, int i)
{
    const int64_t w = i == 2 ? p->p_gs : p->q_gs;
    return ratio(x, w, SLOPE_SCALE * maximum(p->p_gs, p->q_gs));
}

typedef struct {
    int64_t r[3], v[3], burn;
} Path;

static int step_dual(const GFoldProblem *p, Search *b, Path *path, int k)
{
    Multipliers *m = &b->y.step[k];
    const int64_t s = 2 * b->x.s[k] - b->old.s[k];
    const int64_t f = path->burn;
    int64_t vertical = 0;
    int i;
    for (i = 0; i < 3; ++i) {
        const int64_t u = 2 * b->x.u[k][i] - b->old.u[k][i];
        const int64_t a = u - (i == 2 ? p->g0 : 0);
        const int64_t z = slope_scale(p, path->r[i], i);
        m->thrust[i] += nearest(u, STEP_DIVISOR);
        m->slope[i] += nearest(z, STEP_DIVISOR);
        path->r[i] += 10 * path->v[i] + 25 * a;
        path->v[i] += 5 * a;
        if (i == 2) {
            vertical = u;
        }
    }
    m->thrust[3] += nearest(s, STEP_DIVISOR);
    path->burn += s;
    return polar(m->thrust, 3) && polar(m->slope, 2)
        && scalar_dual(&m->lower, p->amin + ratio(f, p->amin, GFOLD_Z) - s)
        && scalar_dual(&m->upper, s - p->amax - ratio(f, p->amax, GFOLD_Z))
        && scalar_dual(&m->tilt, ratio(s, p->p_tilt, p->q_tilt) - vertical);
}

static int dual_update(const GFoldProblem *p, Search *b)
{
    Path path;
    int i, k;
    path.burn = 0;
    for (i = 0; i < 3; ++i) {
        path.r[i] = p->r0[i];
        path.v[i] = p->v0[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (!step_dual(p, b, &path, k)) {
            return 0;
        }
    }
    return scalar_dual(&b->y.dry, nearest(path.burn - (p->z0 - p->z_dry), GFOLD_N));
}

typedef struct {
    int64_t sum[3], weighted[3], lower, upper;
} Suffix;

static int64_t slack_gradient(const GFoldProblem *p, const Multipliers *m,
                              const Suffix *s, int64_t dry)
{
    const int64_t direct = GFOLD_S + m->thrust[3] - m->lower + m->upper;
    const int64_t future = s->lower * p->amin - s->upper * p->amax;
    return direct + ratio(m->tilt, p->p_tilt, p->q_tilt)
        + nearest(future, GFOLD_Z) + nearest(dry, GFOLD_N);
}

/* The derivative of r_k with respect to the j-th control for j < k is
 * 25 (2(k-j)-1) in these scales. Reverse accumulation gives the exact
 * integer transpose before its final normalization.
 */
static int primal_update(const GFoldProblem *p, Search *b)
{
    Suffix s;
    int i, k;
    s.lower = s.upper = 0;
    for (i = 0; i < 3; ++i) {
        s.sum[i] = s.weighted[i] = 0;
    }
    for (k = GFOLD_N - 1; k >= 0; --k) {
        const Multipliers *m = &b->y.step[k];
        b->old.s[k] = b->x.s[k];
        b->x.s[k] -= slack_gradient(p, m, &s, b->y.dry);
        if (!within(b->x.s[k], PRIMAL_LIMIT)) {
            return 0;
        }
        s.lower += m->lower;
        s.upper += m->upper;
        for (i = 0; i < 3; ++i) {
            const int64_t c = slope_scale(p, 25 * s.weighted[i], i);
            const int64_t t = i == 2 ? m->tilt : 0;
            b->old.u[k][i] = b->x.u[k][i];
            b->x.u[k][i] -= m->thrust[i] - t + c;
            s.weighted[i] += 2 * s.sum[i] + m->slope[i];
            s.sum[i] += m->slope[i];
        }
    }
    return project(&b->x, &b->goal);
}

static void clear_packet(GFoldCertificate *out)
{
    int i, k;
    for (i = 0; i < 3; ++i) {
        out->d[i] = 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        out->sigma[k] = 0;
        for (i = 0; i < 3; ++i) {
            out->u[k][i] = 0;
        }
    }
}

static void clear_report(GFoldSolverReport *r)
{
    r->iterations = 0;
    r->seed_gate = r->last_gate = r->selected = GFOLD_NOT_CHECKED;
    r->reason = GFOLD_NO_ABORT;
    r->witness = r->bound = 0;
}

static void copy_packet(GFoldCertificate *out, const GFoldCertificate *in)
{
    int i, k;
    for (i = 0; i < 3; ++i) {
        out->d[i] = in->d[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        out->sigma[k] = in->sigma[k];
        for (i = 0; i < 3; ++i) {
            out->u[k][i] = in->u[k][i];
        }
    }
}

/* Recover the least grid slack and use the endpoint-derived dual direction.
 * Only packets passing the complete gate can become incumbents.
 */
static void candidate(const GFoldProblem *p, Search *b, GFoldCertificate *out,
                      GFoldSolverReport *r)
{
    GFoldCertificate c;
    int64_t total = 0;
    int i, k;
    for (i = 0; i < 3; ++i) {
        c.d[i] = b->goal.direction[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        for (i = 0; i < 3; ++i) {
            c.u[k][i] = b->x.u[k][i];
        }
        c.sigma[k] = length(c.u[k], 3, 1);
        total += c.sigma[k];
    }
    r->last_gate = gfold_flight_gate(p, &c);
    if (r->iterations == 0) {
        r->seed_gate = r->last_gate;
    }
    if (r->last_gate == GFOLD_OK && total <= b->best) {
        copy_packet(out, &c);
        b->best = total;
        r->selected = r->iterations;
    }
}

static uint32_t solve_loop(const GFoldProblem *p, Search *b, GFoldCertificate *out,
                           GFoldSolverReport *r)
{
    uint32_t count;
    if (!seed(b)) {
        r->reason = GFOLD_ABORT_RANGE;
        return GFOLD_ITERATE_RANGE;
    }
    candidate(p, b, out, r);
    for (count = 1; count <= GFOLD_SOLVER_ITERATIONS; ++count) {
        if (!dual_update(p, b) || !primal_update(p, b)) {
            break;
        }
        r->iterations = count;
        candidate(p, b, out, r);
    }
    if (r->selected != GFOLD_NOT_CHECKED) {
        return GFOLD_SOLVED;
    }
    if (r->iterations < GFOLD_SOLVER_ITERATIONS) {
        r->reason = GFOLD_ABORT_RANGE;
        return GFOLD_ITERATE_RANGE;
    }
    r->reason = GFOLD_ABORT_BUDGET;
    return GFOLD_NO_CERTIFICATE;
}

/* Additional search along a fixed direction obtained from the endpoints.
 * Every integer vector on this ray is an integer multiple of a primitive
 * vector. Coefficient sums and first moments then determine both endpoints.
 */
typedef struct {
    int64_t axis[3], total, first, norm2;
    int integral_norm;
} Ray;

static int64_t common_divisor(int64_t a, int64_t b)
{
    int j;
    /* Nonnegative operands are at most 600 S. Every pair of Euclidean
     * steps at least halves the larger nonzero remainder.
     */
    for (j = 0; j < 64 && b; ++j) {
        const int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static int ray_direction(const Endpoint *e, Ray *r)
{
    int i, have = 0;
    int64_t moment = 0, q;
    r->total = 0;
    for (i = 0; i < 3; ++i) {
        r->total = common_divisor(r->total, (int64_t)magnitude(e->total[i]));
    }
    if (!r->total) {
        return 0;
    }
    r->norm2 = 0;
    for (i = 0; i < 3; ++i) {
        const int64_t a = e->total[i] / r->total;
        const int64_t b = e->moment[i];
        r->axis[i] = a;
        r->norm2 += a * a;
        if (!a) {
            if (b) {
                return 0;
            }
        } else {
            if (b % a || (have && b / a != moment)) {
                return 0;
            }
            moment = b / a;
            have = 1;
        }
    }
    if (!within(moment, 31 * r->total) || (moment + 31 * r->total) % 2) {
        return 0;
    }
    r->first = (moment + 31 * r->total) / 2;
    q = length(r->axis, 3, 1);
    r->integral_norm = q * q == r->norm2;
    return 1;
}

/* A uniform sufficient lower bound for all burn intervals. The glide
 * check is on net acceleration, a sufficient condition for every position
 * obtained by integrating backwards from rest at the origin.
 */
static int ray_shape_ok(const GFoldProblem *p, const Ray *r, int64_t c)
{
    const int64_t vertical = c * r->axis[2];
    const int64_t spare = r->integral_norm ? 0 : p->p_tilt;
    int64_t v[3];
    int i;
    for (i = 0; i < 3; ++i) {
        v[i] = p->p_tilt * (c * r->axis[i]);
    }
    if (p->q_tilt * vertical < length(v, 3, 1) + spare) {
        return 0;
    }
    v[0] = p->q_gs * (c * r->axis[0]);
    v[1] = p->q_gs * (c * r->axis[1]);
    return p->p_gs * (vertical - p->g0) >= length(v, 2, 1);
}

static int ray_lower_ok(const GFoldProblem *p, const Ray *r, int64_t c)
{
    return 77 * 77 * (r->norm2 * c * c) >= 10000 * p->amin * p->amin
        && ray_shape_ok(p, r, c);
}

static int64_t ray_lower(const GFoldProblem *p, const Ray *r, int64_t upper)
{
    int64_t low = 1;
    int j;
    for (j = 0; j < 26 && low < upper; ++j) {
        const int64_t mid = (low + upper) / 2;
        if (ray_lower_ok(p, r, mid)) {
            upper = mid;
        } else {
            low = mid + 1;
        }
    }
    return low;
}

/* Minimum index-weighted sum for total t in slots of capacity h. */
static int64_t packed_min(int64_t t, int64_t h)
{
    const int64_t q = t / h;
    return h * q * (q - 1) / 2 + q * (t % h);
}

/* Find the largest total that can remain in the suffix without the
 * minimum suffix moment exceeding m, using the current index as origin.
 */
static int64_t suffix_total(int64_t n, int64_t t, int64_t m, int64_t h)
{
    int64_t l = maximum(0, t - h);
    int64_t u = (n - 1) * h;
    int j;
    if (t < u) {
        u = t;
    }
    for (j = 0; j < 32 && l < u; ++j) {
        const int64_t mid = (l + u + 1) / 2;
        if (mid + packed_min(mid, h) <= m) {
            l = mid;
        } else {
            u = mid - 1;
        }
    }
    return l;
}

/* Exact recovery on the complete integer box [lo,hi]^32. */
static int bounded_moments(const Ray *r, int64_t lo, int64_t hi, int64_t c[GFOLD_N])
{
    const int64_t h = hi - lo;
    int64_t t = r->total - GFOLD_N * lo;
    int64_t m = r->first - 496 * lo;
    int k;
    if (h < 0 || t < 0 || t > GFOLD_N * h || m < 0 || m > 31 * t) {
        return 0;
    }
    if (h && (m < packed_min(t, h) || 31 * t - m < packed_min(t, h))) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t n = GFOLD_N - k;
        const int64_t s = h ? suffix_total(n, t, m, h) : 0;
        const int64_t least = h ? packed_min(s, h) : 0;
        if (s + least > m || m > (n - 1) * s - least || t - s < 0 || t - s > h) {
            return 0;
        }
        c[k] = lo + t - s;
        t = s;
        m -= s;
    }
    return !t && !m;
}

static int ray_trial(const GFoldProblem *p, const Endpoint *e, const Ray *r,
                     int64_t cap, GFoldCertificate *out)
{
    const Wide bound = {0, (uint64_t)(cap * cap / r->norm2)};
    const int64_t hi = (int64_t)isqrt_u128(bound);
    int64_t coeff[GFOLD_N];
    GFoldCertificate c;
    int i, k;
    if (!hi || !ray_lower_ok(p, r, hi) ||
        !bounded_moments(r, ray_lower(p, r, hi), hi, coeff)) {
        return 0;
    }
    for (i = 0; i < 3; ++i) {
        c.d[i] = e->direction[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        for (i = 0; i < 3; ++i) {
            c.u[k][i] = r->axis[i] * coeff[k];
        }
        c.sigma[k] = length(c.u[k], 3, 1);
    }
    if (gfold_flight_gate(p, &c) != GFOLD_OK) {
        return 0;
    }
    copy_packet(out, &c);
    return 1;
}

static int bounded_search(const GFoldProblem *p, const Endpoint *e, GFoldCertificate *out)
{
    const int64_t even = (p->z0 - p->z_dry) / GFOLD_N;
    Ray r;
    if (!ray_direction(e, &r)) {
        return 0;
    }
    if (even < p->amax && ray_trial(p, e, &r, even, out)) {
        return 1;
    }
    return ray_trial(p, e, &r, p->amax, out);
}

/* Time-dependent lower bounds. The index is the number of earlier
 * intervals, the argument t their total coefficient on the ray. */
typedef struct {
    int64_t lo[GFOLD_N + 1], hi[GFOLD_N + 1], cap[GFOLD_N];
} Prefix;

static int64_t least(int64_t x, int64_t y)
{
    return x < y ? x : y;
}

static int64_t scaled_length(const Ray *r, int64_t c)
{
    const int64_t x[3] = {r->axis[0] * c, r->axis[1] * c, r->axis[2] * c};
    return length(x, 3, 1);
}

static int64_t lower_factor(int64_t fuel)
{
    if (fuel <= 150 * GFOLD_S) {
        return 93;
    }
    if (fuel <= 300 * GFOLD_S) {
        return 88;
    }
    return fuel <= 450 * GFOLD_S ? 82 : 77;
}

static int64_t upper_factor(int64_t fuel)
{
    if (fuel <= 150 * GFOLD_S) {
        return 100;
    }
    if (fuel <= 300 * GFOLD_S) {
        return 94;
    }
    return fuel <= 450 * GFOLD_S ? 89 : 83;
}


/* Vertical control serves as the scalar parameter when endpoint moments
 * need not share one direction. Err bounds both horizontal corrections in
 * the one-norm, including the final integer endpoint repair. */
typedef struct {
    Ray ray;
    int64_t err, lower, upper, plane;
} Profile;

static int64_t ceil_ratio(int64_t x, int64_t d)
{
    return x / d + (x % d != 0);
}

/* Exact ceiling of w*v/d without forming the potentially large w*v. */
static int64_t scaled_ceil(int64_t w, int64_t v, int64_t d)
{
    return w * (v / d) + ceil_ratio(w * (v % d), d);
}

static int vertical_profile(const Endpoint *e, Profile *a)
{
    const int64_t c = e->total[2];
    const int64_t m = e->moment[2];
    int i;
    if (c <= 0 || !within(m, 31 * c) || (m + 31 * c) % 2) {
        return 0;
    }
    a->ray.total = c;
    a->ray.first = (m + 31 * c) / 2;
    a->lower = length(e->total, 3, 0);
    a->upper = length(e->total, 3, 1);
    a->plane = length(e->total, 2, 1);
    a->ray.norm2 = 0;
    for (i = 0; i < 3; ++i) {
        a->ray.axis[i] = e->total[i];
        a->ray.norm2 += e->total[i] * e->total[i];
    }
    a->ray.integral_norm = a->lower == a->upper;
    a->err = 0;
    for (i = 0; i < 2; ++i) {
        const int64_t v = e->total[i];
        const int64_t pred = v * (m / c) + v * (m % c) / c;
        const int64_t delta = (int64_t)magnitude(e->moment[i] - pred) + 1;
        a->err += 32 + ceil_ratio(31 * delta, MOMENT_SCALE);
    }
    return a->err < GFOLD_MAX_CONTROL;
}

static int64_t profile_cap(const Profile *a, int64_t cap)
{
    if (a->err) {
        if (cap <= a->err) {
            return 0;
        }
        return (cap - a->err) * a->ray.total / a->upper;
    } else {
        const Wide bound = {0, (uint64_t)(cap * cap / a->ray.norm2)};
        return (int64_t)isqrt_u128(bound);
    }
}

static int vertical_lower(const GFoldProblem *p, const Profile *a, int k,
                          int64_t t, int64_t x)
{
    const int64_t c = a->ray.total;
    const int64_t margin = a->err;
    const int64_t prior = ceil_ratio(t * a->upper, c) + k * (margin + 1);
    const int64_t end = least(p->z0 - p->z_dry, prior + GFOLD_MAX_CONTROL);
    const int64_t low = x * a->lower / c - margin;
    return lower_factor(end) * low >= 100 * p->amin
        && low * GFOLD_Z >= p->amin * (GFOLD_Z + prior)
        && p->q_tilt * x >= p->p_tilt * (margin + 1)
                           + scaled_ceil(p->p_tilt, x * a->upper, c)
        && p->p_gs * (x - p->g0) >= p->q_gs * margin
                           + scaled_ceil(p->q_gs, x * a->plane, c);
}

static int vertical_upper(const GFoldProblem *p, const Profile *a, int k,
                          int64_t t, int64_t x)
{
    const int64_t c = a->ray.total;
    const int64_t prior = maximum(0, t * a->lower / c - k * a->err);
    const int64_t high = ceil_ratio(x * a->upper, c) + a->err;
    return upper_factor(maximum(0, prior - k)) * high <= 100 * p->amax
        && high * GFOLD_Z <= p->amax * (GFOLD_Z + prior);
}

static int lower_step(const GFoldProblem *p, const Profile *a, int k, int64_t t, int64_t c)
{
    const Ray *r = &a->ray;
    if (a->err) {
        return vertical_lower(p, a, k, t, c);
    }
    const int64_t extra = r->integral_norm || !k ? 0 : k - 1;
    const int64_t prior = scaled_length(r, t) + extra;
    const int64_t end = least(p->z0 - p->z_dry, prior + GFOLD_MAX_CONTROL);
    const int64_t l = lower_factor(end);
    const int64_t energy = r->norm2 * c * c;
    const int64_t slack = scaled_length(r, c);
    return l * l * energy >= 10000 * p->amin * p->amin
        && slack * GFOLD_Z >= p->amin * (GFOLD_Z + prior)
        && ray_shape_ok(p, r, c);
}

static int upper_step(const GFoldProblem *p, const Profile *a, int k, int64_t t, int64_t c)
{
    const Ray *r = &a->ray;
    if (a->err) {
        return vertical_upper(p, a, k, t, c);
    }
    const int64_t prior = scaled_length(r, t);
    const int64_t h = upper_factor(maximum(0, prior - k));
    const int64_t energy = r->norm2 * c * c;
    const int64_t slack = scaled_length(r, c);
    return h * h * energy <= 10000 * p->amax * p->amax
        && slack * GFOLD_Z <= p->amax * (GFOLD_Z + prior);
}

static int64_t first_lower(const GFoldProblem *p, const Profile *r, int k,
                           int64_t t, int64_t hi)
{
    int64_t lo = 1;
    int j;
    for (j = 0; j < 26 && lo < hi; ++j) {
        const int64_t mid = (lo + hi) / 2;
        if (lower_step(p, r, k, t, mid)) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    return lo;
}

static int64_t last_upper(const GFoldProblem *p, const Profile *r, int k,
                          int64_t t, int64_t lo)
{
    int64_t hi = profile_cap(r, GFOLD_MAX_CONTROL);
    int j;
    for (j = 0; j < 26 && lo < hi; ++j) {
        const int64_t mid = (lo + hi + 1) / 2;
        if (upper_step(p, r, k, t, mid)) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    return lo;
}

/* Reachable prefix totals. A fixed per-interval upper increment computed
 * at the least prefix remains valid for all larger prefixes. The overlap
 * condition gives a common next total to adjacent current totals.
 */
static int prefix_bounds(const GFoldProblem *p, const Profile *a, Prefix *b)
{
    const int64_t common = profile_cap(a, p->amax);
    const Ray *r = &a->ray;
    const int64_t budget = p->z0 - p->z_dry;
    int k;
    if (common < 2) {
        return 0;
    }
    if (a->err) {
        if (a->upper + GFOLD_N * (a->err + 1) > budget ||
            !vertical_lower(p, a, 31, r->total, common - 1)) {
            return 0;
        }
    } else {
        const int64_t gap = r->integral_norm ? 0 : GFOLD_N - 1;
        if (scaled_length(r, r->total) + gap > budget ||
            !ray_lower_ok(p, r, common - 1)) {
            return 0;
        }
    }
    b->lo[0] = b->hi[0] = 0;
    for (k = 0; k < GFOLD_N; ++k) {
        const int64_t x = b->lo[k];
        b->cap[k] = last_upper(p, a, k, x, common);
        b->lo[k + 1] = x + first_lower(p, a, k, x, common - 1);
        b->hi[k + 1] = least(r->total, b->hi[k] + b->cap[k]);
        if (b->lo[k + 1] > b->hi[k + 1]) {
            return 0;
        }
    }
    return b->hi[GFOLD_N] == r->total;
}

/* Smallest sum of prefix totals for k intervals ending in t. */
static int64_t first_area(const Prefix *a, int k, int64_t t)
{
    int64_t v = t;
    int j;
    for (j = k - 1; j > 0; --j) {
        t = maximum(a->lo[j], t - a->cap[j]);
        v += t;
    }
    return v;
}

static int predecessor(const GFoldProblem *p, const Profile *r, const Prefix *a, int k,
                       int64_t *total, int64_t *area, int64_t *value)
{
    const int64_t s = *total;
    int64_t lo = maximum(a->lo[k], s - a->cap[k]);
    int64_t hi = least(a->hi[k], s - 1);
    int j;
    if (lo > hi) {
        return 0;
    }
    for (j = 0; j < 32 && lo < hi; ++j) {
        const int64_t mid = (lo + hi + 1) / 2;
        if (lower_step(p, r, k, mid, s - mid) && first_area(a, k, mid) <= *area) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    if (!lower_step(p, r, k, lo, s - lo) || first_area(a, k, lo) > *area) {
        return 0;
    }
    *value = s - lo;
    *area -= lo;
    *total = lo;
    return 1;
}

static int recover_controls(const GFoldProblem *p, const Endpoint *e,
                            const Profile *a, Primal *trial)
{
    Prefix b;
    int64_t total = a->ray.total;
    int64_t area = 31 * total - a->ray.first;
    int i, k;
    if (!prefix_bounds(p, a, &b)) {
        return 0;
    }
    for (k = GFOLD_N - 1; k >= 0; --k) {
        int64_t x;
        if (!predecessor(p, a, &b, k, &total, &area, &x)) {
            return 0;
        }
        if (a->err) {
            trial->u[k][2] = x;
            for (i = 0; i < 2; ++i) {
                trial->u[k][i] = nearest(e->total[i] * x, a->ray.total);
            }
        } else {
            for (i = 0; i < 3; ++i) {
                trial->u[k][i] = a->ray.axis[i] * x;
            }
        }
    }
    if (total || area) {
        return 0;
    }
    return !a->err || (project_axis(trial, e, 0) && project_axis(trial, e, 1));
}

static int varying_search(const GFoldProblem *p, const Endpoint *e,
                          GFoldCertificate *out, int vertical)
{
    Profile a;
    Primal trial;
    GFoldCertificate c;
    int i, k;
    a.err = 0;
    if (vertical ? !vertical_profile(e, &a) : !ray_direction(e, &a.ray)) {
        return 0;
    }
    if (!recover_controls(p, e, &a, &trial)) {
        return 0;
    }
    for (i = 0; i < 3; ++i) {
        c.d[i] = e->direction[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        for (i = 0; i < 3; ++i) {
            c.u[k][i] = trial.u[k][i];
        }
        c.sigma[k] = length(c.u[k], 3, 1);
    }
    if (gfold_flight_gate(p, &c) != GFOLD_OK) {
        return 0;
    }
    copy_packet(out, &c);
    return 1;
}
uint32_t gfold_int_solve(const GFoldProblem *problem, GFoldCertificate *cert,
                         GFoldSolverReport *report)
{
    Search b;
    uint32_t status;
    if (cert) {
        clear_packet(cert);
    }
    if (report) {
        clear_report(report);
    }
    if (!problem || !cert || !report) {
        return GFOLD_SOLVER_NULL;
    }
    status = validate(problem);
    if (status != GFOLD_OK) {
        report->last_gate = status;
        return GFOLD_INVALID_PROBLEM;
    }
    status = endpoints(problem, &b.goal, report);
    if (status != GFOLD_SOLVED) {
        return status;
    }
    status = solve_loop(problem, &b, cert, report);
    if (status != GFOLD_SOLVED) {
        if (bounded_search(problem, &b.goal, cert)) {
            report->selected = GFOLD_SELECTED_RAY;
        } else if (varying_search(problem, &b.goal, cert, 0)) {
            report->selected = GFOLD_SELECTED_VARYING;
        } else if (varying_search(problem, &b.goal, cert, 1)) {
            report->selected = GFOLD_SELECTED_DIVERT;
        } else {
            return status;
        }
        report->reason = GFOLD_NO_ABORT;
        report->last_gate = GFOLD_OK;
    }
    return GFOLD_SOLVED;
}
