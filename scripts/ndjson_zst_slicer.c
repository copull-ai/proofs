/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
 * https://copull.ai | https://github.com/copull-ai/proofs
 *
 * Single translation unit for the slicer and its generated step.
 * Define NDJSON_INDEXED to work from a file and an offset index.
 * The default build reads plain NDJSON. Define NDJSON_ZSTD and link with
 * -lzstd to read concatenated Zstandard frames on standard input.
 * The optional decoder adapts the author's indexed export reader. Only
 * decompressed bytes enter the digest, parser and dependency checks.
 */
#ifdef NDJSON_INDEXED
#include "../certificates/ndjson-slicer/c99/export_cone_slicer_kernel.c"
#include "../certificates/ndjson-slicer/c99/indexed_cone_slicer.c"
#else
#ifdef NDJSON_ZSTD
#include <stdio.h>
#include <stdlib.h>
#include <zstd.h>

#define COPULL_ZSTD_INPUT 1
#define INPUT_BLOCK 1048576u

static void fail(const char *msg);
static void *resize(void *p, size_t count, size_t size);

typedef struct {
    ZSTD_DCtx *decoder;
    ZSTD_inBuffer in;
    void *input;
    size_t pending;
} StreamInput;

static size_t zcheck(size_t rc)
{
    if (ZSTD_isError(rc)) fail(ZSTD_getErrorName(rc));
    return rc;
}

static void start_input(StreamInput *p)
{
    p->input = resize(NULL, INPUT_BLOCK, 1);
    p->decoder = ZSTD_createDCtx();
    if (!p->decoder) fail("cannot create decoder");
    zcheck(ZSTD_DCtx_setParameter(p->decoder, ZSTD_d_windowLogMax, 28));
}

static size_t read_input(StreamInput *p, char *buf, size_t room)
{
    ZSTD_outBuffer out = {buf, room, 0};
    while (out.pos < out.size) {
        if (p->in.pos == p->in.size) {
            p->in.src = p->input;
            p->in.size = fread(p->input, 1, INPUT_BLOCK, stdin);
            p->in.pos = 0;
            if (ferror(stdin)) fail("read failed");
            if (!p->in.size && !p->pending) break;
        }

        {
            size_t previous = out.pos;
            p->pending = zcheck(ZSTD_decompressStream(p->decoder, &out, &p->in));
            if (p->pending && !p->in.size && previous == out.pos)
                fail("truncated Zstandard source");
        }
    }
    return out.pos;
}

static void end_input(StreamInput *p)
{
    zcheck(ZSTD_freeDCtx(p->decoder));
    free(p->input);
}
#endif

#include "../certificates/ndjson-slicer/c99/export_cone_slicer_kernel.c"
#include "../certificates/ndjson-slicer/c99/ndjson_cone_slicer.c"
#endif
