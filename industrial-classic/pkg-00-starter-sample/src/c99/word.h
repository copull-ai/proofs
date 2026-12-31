/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#ifndef RAMP_WORD_H
#define RAMP_WORD_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

/* One call advances one sample. Pass the result as the next previous code.
   A zero permission blocks its direction. Every other value permits it. */
uint32_t copull_word(uint32_t previous, uint32_t target,
                    uint32_t allow_rise, uint32_t allow_fall);

#ifdef __cplusplus
}
#endif
#endif
