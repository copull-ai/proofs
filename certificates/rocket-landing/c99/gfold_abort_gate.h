/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_ABORT_GATE_H
#define GFOLD_ABORT_GATE_H

#include "gfold_int_solver.h"

enum GFoldAbortGateStatus {
    GFOLD_ABORT_GATE_OK = 0,
    GFOLD_ABORT_GATE_NULL = 1,
    GFOLD_ABORT_GATE_STATUS = 2,
    GFOLD_ABORT_GATE_INPUT = 3,
    GFOLD_ABORT_GATE_REPORT = 4,
    GFOLD_ABORT_GATE_REASON = 5,
    GFOLD_ABORT_GATE_BOUND = 6,
    GFOLD_ABORT_GATE_WITNESS = 7
};

/* Zero certifies the first strictly violated necessary inequality.
 * A rejection carries no conclusion about feasibility. Both objects
 * must remain immutable and aligned for the duration of this call.
 */
uint32_t gfold_abort_gate(const GFoldProblem *problem, uint32_t status,
                          const GFoldSolverReport *report);

#endif

