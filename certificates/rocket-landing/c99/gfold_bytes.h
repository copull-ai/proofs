/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Fixed-length octet encoding of the integer problem and certificates.
 */
#ifndef GFOLD_BYTES_H
#define GFOLD_BYTES_H

#include "gfold_flight_gate.h"
#include <stddef.h>

#define GFOLD_PROBLEM_BYTES 120u
#define GFOLD_CERTIFICATE_BYTES 1048u
#define GFOLD_RECORD_BYTES 1168u

enum GFoldBytesStatus {
    GFOLD_BYTES_OK = 0,
    GFOLD_BYTES_NULL = 1,
    GFOLD_BYTES_SIZE = 2
};

/* A record concatenates the problem and certificate. Every signed word
 * is in big-endian two's complement. There is no padding or reserved word.
 * Pointers must refer to valid, disjoint, stable objects or be null.
 * Input sizes are exact. Failure leaves every destination unchanged.
 * Successful decoding requires a separate validity check by the gate.
 */
uint32_t gfold_encode_problem(uint8_t *out, size_t size, const GFoldProblem *p);
uint32_t gfold_decode_problem(GFoldProblem *p, const uint8_t *in, size_t size);
uint32_t gfold_encode_certificate(uint8_t *out, size_t size, const GFoldCertificate *c);
uint32_t gfold_decode_certificate(GFoldCertificate *c, const uint8_t *in, size_t size);
uint32_t gfold_encode_record(uint8_t *out, size_t size, const GFoldProblem *p,
                             const GFoldCertificate *c);
uint32_t gfold_decode_record(GFoldProblem *p, GFoldCertificate *c,
                             const uint8_t *in, size_t size);

#ifdef GFOLD_AFFINE_API
#define GFOLD_DIRECTION_BYTES 48u
#define GFOLD_AFFINE_PACKET_BYTES 1096u
#define GFOLD_AFFINE_RECORD_BYTES 1216u

/* An affine packet appends the two direction endpoints to the base
 * certificate. An affine record also prefixes the common problem.
 */
uint32_t gfold_encode_direction(uint8_t *out, size_t size, const GFoldAffineDirection *d);
uint32_t gfold_decode_direction(GFoldAffineDirection *d, const uint8_t *in, size_t size);
uint32_t gfold_encode_affine_packet(uint8_t *out, size_t size, const GFoldAffinePacket *c);
uint32_t gfold_decode_affine_packet(GFoldAffinePacket *c, const uint8_t *in, size_t size);
uint32_t gfold_encode_affine_record(uint8_t *out, size_t size, const GFoldProblem *p,
                                    const GFoldAffinePacket *c);
uint32_t gfold_decode_affine_record(GFoldProblem *p, GFoldAffinePacket *c,
                                    const uint8_t *in, size_t size);
#endif
#endif
