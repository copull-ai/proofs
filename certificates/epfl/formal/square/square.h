/* SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull, https://copull.ai, https://github.com/copull-ai/proofs
 */
#ifndef COPULL_SQUARE_PATCH_H
#define COPULL_SQUARE_PATCH_H
#include <stdint.h>
/* Select a local signal with the low three bits of site. The low seven
 * bits of boundary are the ordered pin values. Code seven returns zero.
 */
uint8_t square_patch(uint8_t site, uint8_t boundary);
#endif
