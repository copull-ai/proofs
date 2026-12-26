/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_EXAMPLE_H
#define GFOLD_EXAMPLE_H

#include "gfold_flight_gate.h"

/* A test fixture for a forty-second descent. No solver code depends on it. */
static inline void gfold_default_problem(GFoldProblem *p)
{
    p->r0[0] = 32 * GFOLD_S * 350;
    p->r0[1] = 0;
    p->r0[2] = 32 * GFOLD_S * 1500;
    p->v0[0] = -70 * GFOLD_S;
    p->v0[1] = 0;
    p->v0[2] = -300 * GFOLD_S;
    p->z0 = 0;
    p->z_dry = -600 * GFOLD_S;
    p->g0 = 9810000;
    p->amin = 8 * GFOLD_S;
    p->amax = 20 * GFOLD_S;
    p->p_gs = 1;
    p->q_gs = 1;
    p->p_tilt = 966;
    p->q_tilt = 1000;
}

#endif
