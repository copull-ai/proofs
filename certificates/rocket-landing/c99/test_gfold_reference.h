/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Fixed packet checks for the hosted test driver.
 */
#ifndef GFOLD_TEST_REFERENCE_H
#define GFOLD_TEST_REFERENCE_H

#include "gfold_flight_gate.h"

void reference_check(const GFoldProblem *p, const GFoldCertificate *c, uint32_t expected);

#endif
