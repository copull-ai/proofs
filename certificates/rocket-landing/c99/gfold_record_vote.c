/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 */
#include "gfold_record_vote.h"

static int equal_bytes(const uint8_t *a, const uint8_t *b, size_t n)
{
    size_t i;
    uint32_t diff = 0;
    for (i = 0; i < n; ++i) diff |= (uint32_t)(a[i] ^ b[i]);
    return diff == 0;
}

static uint32_t select_record(const GFoldProblem *common, const GFoldRecord records[3],
                              size_t n)
{
    uint8_t prefix[GFOLD_PROBLEM_BYTES];
    int ok[3];
    int i,j;
    if (gfold_encode_problem(prefix,GFOLD_PROBLEM_BYTES,common) != GFOLD_BYTES_OK)
        return GFOLD_NO_LANE;
    for (i = 0; i < 3; ++i) {
        ok[i] = records[i].data && records[i].size == n &&
                equal_bytes(prefix,records[i].data,GFOLD_PROBLEM_BYTES);
    }
    for (i = 0; i < 2; ++i) {
        if (ok[i]) for (j = i+1; j < 3; ++j) {
            if (ok[j] && equal_bytes(records[i].data,records[j].data,n))
                return (uint32_t)i;
        }
    }
    return GFOLD_NO_LANE;
}

uint32_t gfold_vote_records_continuous(const GFoldProblem *common,
                                      const GFoldRecord records[3],
                                      uint32_t *chosen)
{
    GFoldCertificate packet;
    uint32_t lane,status;
    if (!chosen) return GFOLD_NULL;
    *chosen = GFOLD_NO_LANE;
    if (!common || !records) return GFOLD_NULL;
    lane = select_record(common,records,GFOLD_RECORD_BYTES);
    if (lane == GFOLD_NO_LANE) return GFOLD_NO_MAJORITY;
    if (gfold_decode_certificate(&packet,records[lane].data+GFOLD_PROBLEM_BYTES,
                                 GFOLD_CERTIFICATE_BYTES) != GFOLD_BYTES_OK)
        return GFOLD_NO_MAJORITY;
    status = gfold_flight_gate_continuous(common,&packet);
    if (status == GFOLD_OK) *chosen = lane;
    return status;
}

#ifdef GFOLD_AFFINE_API
uint32_t gfold_vote_affine_records_continuous(const GFoldProblem *common,
                                             const GFoldRecord records[3],
                                             uint32_t *chosen)
{
    GFoldAffinePacket packet;
    uint32_t lane,status;
    if (!chosen) return GFOLD_NULL;
    *chosen = GFOLD_NO_LANE;
    if (!common || !records) return GFOLD_NULL;
    lane = select_record(common,records,GFOLD_AFFINE_RECORD_BYTES);
    if (lane == GFOLD_NO_LANE) return GFOLD_NO_MAJORITY;
    if (gfold_decode_affine_packet(&packet,records[lane].data+GFOLD_PROBLEM_BYTES,
                                   GFOLD_AFFINE_PACKET_BYTES) != GFOLD_BYTES_OK)
        return GFOLD_NO_MAJORITY;
    status = gfold_flight_gate_affine_continuous(common,&packet.base,&packet.direction);
    if (status == GFOLD_OK) *chosen = lane;
    return status;
}
#endif
