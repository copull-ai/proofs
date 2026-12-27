/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_ABORT_GATE_H
#define GFOLD_ABORT_GATE_H

#include "gfold_flight_gate.h"

enum GFoldAbortReason {
    GFOLD_ABORT_INITIAL = 1,
    GFOLD_ABORT_MIN_BURN = 2,
    GFOLD_ABORT_IMPULSE = 3,
    GFOLD_ABORT_MOMENT = 4,
    GFOLD_ABORT_TILT = 5
};

typedef struct {
    uint32_t reason;
    int64_t witness, bound;
} GFoldAbortCertificate;

enum GFoldAbortGateStatus {
    GFOLD_ABORT_GATE_OK = 0,
    GFOLD_ABORT_GATE_NULL = 1,
    GFOLD_ABORT_GATE_INPUT = 3,
    GFOLD_ABORT_GATE_REASON = 5,
    GFOLD_ABORT_GATE_BOUND = 6,
    GFOLD_ABORT_GATE_WITNESS = 7
};

/* Zero certifies the first strictly violated necessary inequality.
 * A rejection carries no conclusion about feasibility. Both objects
 * must remain immutable and aligned for the duration of this call.
 */
uint32_t gfold_abort_gate(const GFoldProblem *problem,
                          const GFoldAbortCertificate *report);

#endif
