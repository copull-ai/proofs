/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_EXACT_FAMILY_H
#define GFOLD_EXACT_FAMILY_H

#include "gfold_example.h"

/* Generate a problem together with one exact optimal solution.
 * This fixture works backwards from the terminal state. The independent
 * solver receives only the resulting initial state and parameters.
 * All arguments are required and refer to disjoint objects.
 */
static inline uint32_t gfold_exact_example(const int64_t coefficients[GFOLD_N],
                                           GFoldProblem *problem,
                                           GFoldCertificate *packet)
{
    static const int64_t direction[3] = {584, 255, 15612};
    int i, k;
    if (!coefficients || !problem || !packet) {
        return GFOLD_NULL;
    }
    for (k = 0; k < GFOLD_N; ++k) {
        if (coefficients[k] < 665 || coefficients[k] > 1200) {
            return GFOLD_PARAMETER_RANGE;
        }
    }
    gfold_default_problem(problem);
    for (i = 0; i < 3; ++i) {
        problem->r0[i] = 0;
        problem->v0[i] = 0;
        packet->d[i] = 64 * direction[i];
    }
    for (k = 0; k < GFOLD_N; ++k) {
        packet->sigma[k] = 15625 * coefficients[k];
        for (i = 0; i < 3; ++i) {
            const int64_t u = coefficients[k] * direction[i];
            const int64_t net = u - (i == 2 ? problem->g0 : 0);
            packet->u[k][i] = u;
            problem->v0[i] -= 5 * net;
            problem->r0[i] += 25 * (2 * k + 1) * net;
        }
    }
    return gfold_flight_gate(problem, packet);
}

#endif
