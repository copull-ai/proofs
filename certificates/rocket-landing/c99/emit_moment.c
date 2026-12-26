/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted generator for exact records of the time-dependent moment search.
 * Several objective values need more than 53 significant bits on input.
 */
#include "gfold_symmetric.h"
#include "gfold_moment.h"
#include "gfold_example.h"
#include <inttypes.h>
#include <stdio.h>

static void vector(const int64_t v[3])
{
    printf("[%" PRId64 ",%" PRId64 ",%" PRId64 "]", v[0], v[1], v[2]);
}

static void problem(const GFoldProblem *p)
{
    printf("{\"r0\":");
    vector(p->r0);
    printf(",\"v0\":");
    vector(p->v0);
    printf(",\"z0\":%" PRId64 ",\"z_dry\":%" PRId64 ",\"g0\":%" PRId64,
           p->z0, p->z_dry, p->g0);
    printf(",\"amin\":%" PRId64 ",\"amax\":%" PRId64, p->amin, p->amax);
    printf(",\"p_gs\":%" PRId64 ",\"q_gs\":%" PRId64, p->p_gs, p->q_gs);
    printf(",\"p_tilt\":%" PRId64 ",\"q_tilt\":%" PRId64 "}",
           p->p_tilt, p->q_tilt);
}

static void certificate(const GFoldCertificate *c)
{
    int k;
    printf("{\"d\":");
    vector(c->d);
    puts(",\"u\":[");
    for (k = 0; k < GFOLD_N; ++k) {
        vector(c->u[k]);
        puts(k + 1 == GFOLD_N ? "]," : ",");
    }
    printf("\"sigma\":[");
    for (k = 0; k < GFOLD_N; ++k) {
        printf("%s%" PRId64, k ? "," : "", c->sigma[k]);
    }
    printf("]}");
}

static int emit(const char *id, int thousandths)
{
    GFoldProblem p;
    GFoldCertificate c;
    GFoldAffineDirection d;
    GFoldAffinePacket packet;
    uint32_t status, constant, affine;
    int64_t total = 0, dual = 0, bound = 0;
    int i, k;
    gfold_default_problem(&p);
    p.v0[1] = 4 * (GFOLD_S / 1000) * thousandths;
    status = gfold_symmetric_recover(&p, &c);
    if (gfold_moment_recover(&p, &packet) != GFOLD_MOMENT_FOUND) {
        return 0;
    }
    c = packet.base;
    d = packet.direction;
    constant = gfold_flight_gate_continuous(&p, &c);
    affine = gfold_flight_gate_affine_continuous(&p, &c, &d);
    if (affine != GFOLD_OK) {
        return 0;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        total += c.sigma[k];
        for (i = 0; i < 3; ++i) {
            dual += c.d[i] * c.u[k][i];
            bound += ((31 - k) * d.left[i] + k * d.right[i]) * c.u[k][i];
        }
    }
    printf("{\"case\":\"%s\",\"problem\":", id);
    problem(&p);
    printf(",\n\"constant_search\":%" PRIu32 ",\"constant_gate\":%" PRIu32
           ",\"affine_gate\":%" PRIu32 ",\n\"packet\":", status, constant, affine);
    certificate(&c);
    printf(",\n\"direction\":{\"left\":");
    vector(d.left);
    printf(",\"right\":");
    vector(d.right);
    printf("},\n\"fuel_sum\":%" PRId64 ",\"dual_scaled\":%" PRId64
           ",\"gap_scaled\":%" PRId64, total, dual, GFOLD_S * total - dual);
    printf(",\"dual_scaled31\":%" PRId64 ",\"gap_scaled31\":%" PRId64 "}",
           bound, 31 * GFOLD_S * total - bound);
    return 1;
}

int main(void)
{
    const char *names[4] = {"plus_6", "minus_6", "plus_6_005", "minus_6_005"};
    const int speeds[4] = {6000, -6000, 6005, -6005};
    int i;
    puts("{\"SPDX-License-Identifier\":\"MIT\",");
    puts("\"copyright\":\"Copyright (c) 2026 Natsuki Yamaguchi (Copull)\",");
    puts("\"N\":32,\"S\":1000000,\"Z\":2400000000,\"dt\":[5,4],\"cases\":[");
    for (i = 0; i < 4; ++i) {
        if (i) {
            puts(",");
        }
        if (!emit(names[i], speeds[i])) {
            return 1;
        }
    }
    puts("]}");
    return ferror(stdout) ? 1 : 0;
}

