/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_SYMMETRIC_H
#define GFOLD_SYMMETRIC_H

#include "gfold_flight_gate.h"

enum GFoldSymmetricResult {
    GFOLD_SYMMETRIC_FOUND = 0,
    GFOLD_SYMMETRIC_NULL = 1,
    GFOLD_SYMMETRIC_UNRESOLVED = 2
};

/* Optional bounded search for zero centred vertical moment. Supply
 * disjoint aligned objects. A nonzero result gives no feasibility
 * conclusion and clears each supplied output. Require the corresponding
 * continuous gate again before relying on any returned certificate.
 */
uint32_t gfold_symmetric_recover(const GFoldProblem *problem, GFoldCertificate *packet);

#ifdef GFOLD_AFFINE_API
uint32_t gfold_symmetric_recover_affine(const GFoldProblem *problem,
                                        GFoldCertificate *packet,
                                        GFoldAffineDirection *direction);
#endif

#endif

