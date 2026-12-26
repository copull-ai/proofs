/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Integer certificates for a 32-interval powered descent.
 * All coordinates use an upward third axis and a zero landing target.
 */
#ifndef GFOLD_FLIGHT_GATE_H
#define GFOLD_FLIGHT_GATE_H

#include <stdint.h>

#define GFOLD_N 32
#define GFOLD_S INT64_C(1000000)
#define GFOLD_Z (INT64_C(2400) * GFOLD_S)
#define GFOLD_MAX_POSITION INT64_C(10000000000000)
#define GFOLD_MAX_VELOCITY INT64_C(40000000000)
#define GFOLD_MAX_LOG (64 * GFOLD_Z)
#define GFOLD_MAX_BURN (600 * GFOLD_S)
#define GFOLD_MAX_GRAVITY (25 * GFOLD_S)
#define GFOLD_MAX_CONTROL (25 * GFOLD_S)
#define GFOLD_MAX_LIMIT (20 * GFOLD_S)
#define GFOLD_MAX_RATIO INT64_C(1000)
#define GFOLD_NO_LANE UINT32_C(3)

typedef struct {
    int64_t r0[3];      /* 32 S units per metre */
    int64_t v0[3];      /* 4 S units per metre per second */
    int64_t z0, z_dry;  /* Z units per unit of log mass */
    int64_t g0;         /* positive downward magnitude, S units per m/s^2 */
    int64_t amin, amax; /* force bounds divided by initial mass, scaled by S */
    int64_t p_gs, q_gs; /* horizontal radius / height at most p_gs / q_gs */
    int64_t p_tilt, q_tilt; /* vertical component / slack at least p_tilt / q_tilt */
} GFoldProblem;

typedef struct {
    int64_t u[GFOLD_N][3];    /* S units per m/s^2 */
    int64_t sigma[GFOLD_N];   /* least integer bounding the scaled norm */
    int64_t d[3];             /* dual direction in the closed ball of radius S */
} GFoldCertificate;

enum GFoldStatus {
    GFOLD_OK = 0,
    GFOLD_NULL = 1,
    GFOLD_STATE_RANGE = 2,
    GFOLD_LOG_RANGE = 3,
    GFOLD_PARAMETER_RANGE = 4,
    GFOLD_RATIO_RANGE = 5,
    GFOLD_DUAL_RANGE = 6,
    GFOLD_DUAL_BALL = 7,
    GFOLD_GROUND = 8,
    GFOLD_GLIDE = 9,
    GFOLD_CONTROL_RANGE = 10,
    GFOLD_SIGMA_RANGE = 11,
    GFOLD_CONE = 12,
    GFOLD_SLACK = 13,
    GFOLD_TILT = 14,
    GFOLD_LINEAR_MIN = 15,
    GFOLD_LINEAR_MAX = 16,
    GFOLD_FORCE_MIN = 17,
    GFOLD_FORCE_MAX = 18,
    GFOLD_DRY = 19,
    GFOLD_TERMINAL_POSITION = 20,
    GFOLD_TERMINAL_VELOCITY = 21,
    GFOLD_DUAL_SIGN = 22,
    GFOLD_GAP = 23,
    GFOLD_NO_MAJORITY = 24
};

/* Return GFOLD_OK only on complete acceptance. Inputs must stay immutable
 * throughout evaluation. Pointers are typed, aligned objects or null.
 */
uint32_t gfold_flight_gate(const GFoldProblem *problem, const GFoldCertificate *cert);

/* Compare every certificate field. Recheck a matching pair against the
 * supplied common problem. On success *chosen is a matching lane (0,1,2).
 * On any failure *chosen is GFOLD_NO_LANE if the pointer is nonnull.
 * The output object must be disjoint from all inputs.
 */
uint32_t gfold_flight_vote(const GFoldProblem *problem, const GFoldCertificate *a,
                           const GFoldCertificate *b, const GFoldCertificate *c,
                           uint32_t *chosen);


/* After full discrete acceptance, check a sufficient condition for the
 * entire quadratic position path and both mass laws during each hold.
 * A rejection of the sufficient condition need not imply a violation.
 */
uint32_t gfold_flight_gate_continuous(const GFoldProblem *problem,
                                      const GFoldCertificate *cert);

/* The same voting policy with the extra whole-interval checks. */
uint32_t gfold_flight_vote_continuous(const GFoldProblem *problem,
                                      const GFoldCertificate *a,
                                      const GFoldCertificate *b,
                                      const GFoldCertificate *c,
                                      uint32_t *chosen);

/* A second, endpoint-derived lower bound. The direction at interval k
 * is ((31-k)*left + k*right)/31, with endpoints in the same units as d.
 */
#define GFOLD_AFFINE_API 1

typedef struct {
    int64_t left[3], right[3];
} GFoldAffineDirection;

typedef struct {
    GFoldCertificate base;
    GFoldAffineDirection direction;
} GFoldAffinePacket;

/* Retain the base packet checks through the positivity of its bound.
 * Replace its final gap test by the affine comparison. */
uint32_t gfold_flight_gate_affine(const GFoldProblem *problem,
                                  const GFoldCertificate *cert,
                                  const GFoldAffineDirection *direction);

uint32_t gfold_flight_gate_affine_continuous(const GFoldProblem *problem,
                                             const GFoldCertificate *cert,
                                             const GFoldAffineDirection *direction);

/* A matching pair must agree on all 137 words, including both endpoints. */
uint32_t gfold_flight_vote_affine(const GFoldProblem *problem,
                                  const GFoldAffinePacket *a,
                                  const GFoldAffinePacket *b,
                                  const GFoldAffinePacket *c,
                                  uint32_t *chosen);

uint32_t gfold_flight_vote_affine_continuous(const GFoldProblem *problem,
                                             const GFoldAffinePacket *a,
                                             const GFoldAffinePacket *b,
                                             const GFoldAffinePacket *c,
                                             uint32_t *chosen);

#endif
