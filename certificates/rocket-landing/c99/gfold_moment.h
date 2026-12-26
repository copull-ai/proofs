/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_MOMENT_H
#define GFOLD_MOMENT_H

#include "gfold_flight_gate.h"

enum GFoldMomentResult {
    GFOLD_MOMENT_FOUND = 0,
    GFOLD_MOMENT_NULL = 1,
    GFOLD_MOMENT_UNRESOLVED = 2
};

/* A bounded search using time-dependent limits on each vertical control.
 * The current implementation requires zero vertical centred moment.
 * Arguments are disjoint aligned objects. A nonzero result gives no
 * conclusion on feasibility and clears the output if it was supplied.
 */
uint32_t gfold_moment_recover(const GFoldProblem *problem, GFoldAffinePacket *packet);

/* Same input and return conventions. If the strict affine objective
 * comparison fails, this variant also tries one integer correction
 * preserving the two horizontal moments of the first component.
 */
uint32_t gfold_edge_recover(const GFoldProblem *problem, GFoldAffinePacket *packet);

#endif
