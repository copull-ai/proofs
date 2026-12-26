/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_INT_SOLVER_H
#define GFOLD_INT_SOLVER_H

#include "gfold_flight_gate.h"

#define GFOLD_SOLVER_ITERATIONS UINT32_C(128)
#define GFOLD_SELECTED_RAY (GFOLD_SOLVER_ITERATIONS + UINT32_C(1))
#define GFOLD_SELECTED_VARYING (GFOLD_SOLVER_ITERATIONS + UINT32_C(2))
#define GFOLD_SELECTED_DIVERT (GFOLD_SOLVER_ITERATIONS + UINT32_C(3))
#define GFOLD_NOT_CHECKED UINT32_C(4294967295)

enum GFoldSolveStatus {
    GFOLD_SOLVED = 0,
    GFOLD_SOLVER_NULL = 1,
    GFOLD_INVALID_PROBLEM = 2,
    GFOLD_INFEASIBLE = 3,
    GFOLD_OFF_GRID = 4,
    GFOLD_NO_CERTIFICATE = 5,
    GFOLD_ITERATE_RANGE = 6
};

enum GFoldAbortReason {
    GFOLD_NO_ABORT = 0,
    GFOLD_ABORT_INITIAL = 1,
    GFOLD_ABORT_MIN_BURN = 2,
    GFOLD_ABORT_IMPULSE = 3,
    GFOLD_ABORT_MOMENT = 4,
    GFOLD_ABORT_TILT = 5,
    GFOLD_ABORT_V_GRID = 6,
    GFOLD_ABORT_R_GRID = 7,
    GFOLD_ABORT_PARITY = 8,
    GFOLD_ABORT_BUDGET = 9,
    GFOLD_ABORT_RANGE = 10
};

/* GFOLD_NOT_CHECKED denotes an absent gate result or selection.
 * On input validation failure last_gate holds the input error. Otherwise
 * it records the last gate result from the seed or primal-dual iteration.
 * A successful recovery replaces last_gate with GFOLD_OK. A failed
 * recovery trial leaves it unchanged. The last iteration can be rejected even
 * when the solver returns a packet selected at an earlier iteration.
 */
typedef struct {
    uint32_t iterations;     /* completed updates, excluding all recovery steps */
    uint32_t seed_gate;      /* gate at the initial affine projection */
    uint32_t last_gate;
    uint32_t selected;       /* 0 seed, 1..128 update, 129..131 as above */
    uint32_t reason;
    int64_t witness;         /* for infeasibility, witness > bound */
    int64_t bound;
} GFoldSolverReport;

/* Inputs and outputs are disjoint, aligned objects. All three are required.
 * Only GFOLD_SOLVED returns a packet. The gate must be checked independently
 * wherever a packet is used. A search limit gives no infeasibility result.
 */
uint32_t gfold_int_solve(const GFoldProblem *problem, GFoldCertificate *cert,
                         GFoldSolverReport *report);

#endif
