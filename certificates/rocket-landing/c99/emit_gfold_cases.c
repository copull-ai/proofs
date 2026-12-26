/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
/* Hosted driver. No arguments emit the three examples. A single argument
 * of g emits the tilt separation, a the active bound, x exact examples,
 * r the jump, v varying bounds, d two transverse cases or b a tight bound.
 */
#include "gfold_exact_family.h"
#include "gfold_int_solver.h"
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

static void report(const GFoldSolverReport *r)
{
    printf("{\"iterations\":%" PRIu32 ",\"seed_gate\":%" PRIu32,
           r->iterations, r->seed_gate);
    printf(",\"last_gate\":%" PRIu32 ",\"selected\":%" PRIu32,
           r->last_gate, r->selected);
    printf(",\"reason\":%" PRIu32 ",\"witness\":%" PRId64 ",\"bound\":%" PRId64 "}",
           r->reason, r->witness, r->bound);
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

static void emit(const char *id, GFoldProblem *p)
{
    GFoldCertificate c;
    GFoldSolverReport r;
    const uint32_t status = gfold_int_solve(p, &c, &r);
    const uint32_t gate = gfold_flight_gate(p, &c);
    int64_t total = 0, bound = 0;
    int i, k;
    for (k = 0; k < GFOLD_N; ++k) {
        total += c.sigma[k];
        for (i = 0; i < 3; ++i) {
            bound += c.u[k][i] * c.d[i];
        }
    }
    printf("{\"case\":\"%s\",\"problem\":", id);
    problem(p);
    printf(",\n\"solver\":%" PRIu32 ",\"gate\":%" PRIu32 ",\"report\":", status, gate);
    report(&r);
    printf(",\n\"packet_valid\":%s,\"packet\":", status == GFOLD_SOLVED ? "true" : "false");
    certificate(&c);
    printf(",\n\"fuel_sum\":%" PRId64 ",\"dual_scaled\":%" PRId64
           ",\"gap_scaled\":%" PRId64 "}", total, bound, GFOLD_S * total - bound);
}

int main(int argc, char **argv)
{
    GFoldProblem p;
    if (argc > 2 || (argc == 2 && ((argv[1][0] != 'g' && argv[1][0] != 'a' && argv[1][0] != 'x' && argv[1][0] != 'r'
        && argv[1][0] != 'v' && argv[1][0] != 'd' && argv[1][0] != 'b') || argv[1][1] != '\0'))) {
        return 2;
    }
    puts("{\"SPDX-License-Identifier\":\"MIT\",");
    puts("\"copyright\":\"Copyright (c) 2026 Natsuki Yamaguchi (Copull)\",");
    puts("\"N\":32,\"S\":1000000,\"Z\":2400000000,\"dt\":[5,4],\"cases\":[");
    gfold_default_problem(&p);
    if (argc == 1) {
        emit("reference", &p);
        puts(",");
        p.v0[1] = 4 * GFOLD_S;
        emit("lateral_1", &p);
        puts(",");
        gfold_default_problem(&p);
        p.z_dry = -200 * GFOLD_S;
        emit("insufficient_burn", &p);
    } else if (argv[1][0] == 'a') {
        p.r0[2] = 32 * GFOLD_S * 1450;
        p.v0[1] = 4 * GFOLD_S;
        p.amax = 11874000;
        p.amin = 4749600;
        emit("active_throttle", &p);
    } else if (argv[1][0] == 'x') {
        GFoldCertificate expected;
        int64_t c[GFOLD_N];
        int i, j;
        for (i = 0; i < 2; ++i) {
            for (j = 0; j < GFOLD_N; ++j) {
                c[j] = 748 + i * (2 * j - 31);
            }
            if (gfold_exact_example(c, &p, &expected) != GFOLD_OK) {
                return 3;
            }
            if (i) {
                puts(",");
            }
            emit(i ? "exact_affine" : "exact_constant", &p);
        }
    } else if (argv[1][0] == 'r') {
        GFoldCertificate expected;
        int64_t c[GFOLD_N];
        int j;
        for (j = 0; j < GFOLD_N; ++j) {
            c[j] = j < 16 ? 665 : 1200;
        }
        if (gfold_exact_example(c, &p, &expected) != GFOLD_OK) {
            return 3;
        }
        emit("ray_jump", &p);
    } else if (argv[1][0] == 'b') {
        p.r0[2] = 32 * GFOLD_S * 1450;
        p.v0[1] = 4 * GFOLD_S;
        p.amax = 11874950;
        p.amin = 4749980;
        emit("binding_upper", &p);
    } else if (argv[1][0] == 'v' || argv[1][0] == 'd') {
        p.r0[0] = INT64_C(16834150400);
        p.r0[1] = INT64_C(7350528000);
        p.r0[2] = INT64_C(198889267200);
        p.v0[0] = -90823680;
        p.v0[1] = -39657600;
        p.v0[2] = -858378240;
        if (argv[1][0] == 'v') {
            emit("time_dependent", &p);
        } else {
            p.v0[1] += 16 * GFOLD_S;
            emit("transverse_plus", &p);
            puts(",");
            p.v0[1] -= 32 * GFOLD_S;
            emit("transverse_minus", &p);
        }
    } else {
        p.v0[1] = 800 * GFOLD_S;
        emit("lateral_200", &p);
    }
    puts("]}");
    return ferror(stdout) ? 1 : 0;
}
