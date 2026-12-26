/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#ifndef GFOLD_RECORD_VOTE_H
#define GFOLD_RECORD_VOTE_H

#include "gfold_bytes.h"

typedef struct {
    const uint8_t *data;
    size_t size;
} GFoldRecord;

/* The common problem is a trusted input. Each of the three descriptors
 * may have a null buffer, which counts as a missing lane. Otherwise the
 * buffer must be readable for its advertised size. All inputs are stable
 * for the whole call. A nonnull output is disjoint from all inputs.
 * Only two identical complete records for this problem can qualify.
 * Recheck the winning packet with the appropriate continuous gate.
 * Any failure sets a nonnull output to GFOLD_NO_LANE.
 */
uint32_t gfold_vote_records_continuous(const GFoldProblem *common,
                                      const GFoldRecord records[3],
                                      uint32_t *chosen);

#ifdef GFOLD_AFFINE_API
uint32_t gfold_vote_affine_records_continuous(const GFoldProblem *common,
                                             const GFoldRecord records[3],
                                             uint32_t *chosen);
#endif
#endif
