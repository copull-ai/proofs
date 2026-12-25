/* SPDX-License-Identifier: MIT */
/* Copyright (c) 2026 Natsuki Yamaguchi | https://copull.ai */
/* Repository & Zero-Axiom Lean 4.36.0 Proofs: https://github.com/copull-ai/proofs */
#include "sha256.h"

/* One stream per module instance. The caller only writes the staging region
   and reads the returned digest while the instance is idle. */
static sha256_ctx stream;
static uint8_t input[65536], digest[32];
static int active;

uint8_t *sha_input(void) {
    return input;
}

int sha_init(void) {
    active = sha256_init(&stream);
    return active;
}

int sha_update(uint32_t n) {
    if (!active || n > sizeof input) return 0;
    return sha256_update(&stream, input, n);
}

uint8_t *sha_final(void) {
    if (!active || !sha256_final(&stream, digest)) return NULL;
    active = 0;
    return digest;
}
