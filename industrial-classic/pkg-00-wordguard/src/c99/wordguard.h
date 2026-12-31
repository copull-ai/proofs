/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
#ifndef WORDGUARD_H
#define WORDGUARD_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Equal words give UINT32_MAX. Different words give zero. */
uint32_t wg_equal_mask(uint32_t a, uint32_t b);

/* Select x when a equals b and y otherwise. */
uint32_t wg_choose(uint32_t a, uint32_t b, uint32_t x, uint32_t y);

/* Return a zero word. The caller's storage is unchanged. */
uint32_t wg_erase_word(uint32_t x);

/* Read n words from each sequence. Retain x exactly when all pairs match,
   with y as the fallback. Empty sequences yield x. The input ranges may
   overlap and must each be readable for n words. */
uint32_t wg_scan(uint32_t x, uint32_t y, const uint32_t *a, const uint32_t *b, size_t n);

/* Write zero to each of n writable words through a volatile lvalue.
   This covers only the specified range. For n == 0 all pointers passed
   to wg_scan and wg_wipe may be null. Counts are in words. */
void wg_wipe(volatile uint32_t *p, size_t n);

#ifdef __cplusplus
}
#endif
#endif
