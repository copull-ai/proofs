/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#include "driver.h"
#ifdef __cplusplus
#include "cpp20/ramp.hpp"
static_assert(ramp::step(0, 0, 1, 1) == 0);
static_assert(ramp::step(UINT32_MAX, UINT32_MAX, 1, 1) == UINT32_MAX);
static_assert(ramp::step(3, 5, 2, 0) == 4);
static_assert(ramp::step(3, 1, 1, 0) == 3);
static_assert(ramp::step(3, 1, 1, 2) == 2);
int main() { return exercise(ramp::step); }
#else
#include "c99/word.h"
int main(void) { return exercise(copull_word); }
#endif
