/*
 * SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi
 * https://copull.ai | https://github.com/copull-ai/proofs
 *
 * Dependency slices of compact Lean NDJSON exports, format 3.1.
 * A line-aligned frame directory lets a reader visit a very large export
 * in both directions.  Dense ordinals preserve the original order in each
 * of the three identifier spaces.  Declarations remain indivisible.
 * Link with export_cone_slicer_kernel.c from ExportConeSlicerCore.lean.
 * The streaming reader and this indexed reader share cone_replay.h.
 * The default build uses only ISO C99. Define NDJSON_ZSTD and link with
 * -lzstd to read and produce concatenated independent Zstandard frames.
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef NDJSON_ZSTD
#include <zstd.h>
#endif

#if CHAR_BIT != 8
#error Byte-oriented exports require eight-bit bytes
#endif

typedef unsigned char Byte;
typedef uint32_t U32;
typedef uint64_t U64;

extern uint64_t l_ConeReplay_exportConeStepKernel(uint64_t, uint64_t, uint64_t,
                                                 uint64_t, uint64_t, uint64_t, uint64_t);
#define START UINT64_C(4294967296)
#define LIMIT UINT32_C(1073741824)

/* Check each table on its own clock. The observer sits one past the IDs
 * already defined. The end of a synthetic interval is one step beyond it.
 * This handles the two implicit zero entries without inventing file rows. */
static int earlier(U64 mark, U64 dst, U64 seen)
{
    U64 w = START + seen;
    return l_ConeReplay_exportConeStepKernel(w,mark,2,dst,seen,seen+1u,0) == w;
}

/* The table observer uses a synthetic end one past src. At UINT32_MAX
 * shift both positive addresses down by one to keep this end representable.
 * Zero remains strictly earlier in that boundary case. */
static int guarded(U64 mark, U64 dst, U64 src, U64 limit)
{
    if (src >= limit || limit > START) return 0;
    if (src == UINT32_MAX) {
        --src;
        if (dst) --dst;
    }
    return earlier(mark, dst, src);
}

static void fail(const char *msg)
{
    fprintf(stderr, "ndjson: %s\n", msg);
    exit(EXIT_FAILURE);
}

static void file_error(const char *path)
{
    fprintf(stderr, "ndjson: %s: %s\n", path, strerror(errno));
    exit(EXIT_FAILURE);
}

static FILE *open_file(const char *path, const char *mode)
{
    FILE *f = fopen(path, mode);
    if (!f) file_error(path);
    return f;
}

static void close_file(FILE *f)
{
    if (ferror(f) || fclose(f)) fail("file I/O failed");
}

static void write_all(FILE *f, const void *buf, size_t n)
{
    if (fwrite(buf, 1, n, f) != n) fail("short write");
}

static U64 plus64(U64 a, U64 b)
{
    if (b > UINT64_MAX - a) fail("size overflow");
    return a + b;
}

static void *resize(void *p, size_t count, size_t size)
{
    void *result;
    if (!size || count > SIZE_MAX / size) fail("array size overflow");
    result = realloc(p, (count ? count : 1) * size);
    if (!result) fail("out of memory");
    return result;
}

static int digit(char c)
{
    return c >= '0' && c <= '9';
}

static U64 decimal(const char **cursor)
{
    const char *s = *cursor;
    U64 val = 0;
    if (!digit(*s)) fail("expected a decimal integer");
    do {
        unsigned d = (unsigned)(*s++ - '0');
        if (val > (UINT64_MAX - d) / 10u) fail("integer out of range");
        val = val * 10u + d;
    } while (digit(*s));
    *cursor = s;
    return val;
}

static U64 arg_number(const char *s, U64 lo, U64 hi)
{
    U64 n = decimal(&s);
    if (*s || n < lo || n > hi) fail("numeric argument out of range");
    return n;
}

/* SHA-256. All word additions in the compression function are modulo 2^32. */
typedef struct {
    U32 h[8];
    U64 n;
    Byte block[64];
} Sha;

static Sha sha_new(void)
{
    const Sha seed = {
        {0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
         0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u}, 0, {0}
    };
    return seed;
}

static U32 rotr(U32 w, unsigned n)
{
    return (w >> n) | (w << ((0u - n) & 31u));
}

static void sha_block(Sha *s, const Byte *block)
{
    static const U32 k[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,
        0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,
        0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,
        0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,
        0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,
        0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,
        0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,
        0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,
        0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    U32 w[64], a = s->h[0], b = s->h[1], c = s->h[2], d = s->h[3];
    U32 e = s->h[4], f = s->h[5], g = s->h[6], h = s->h[7];
    unsigned i;
    for (i = 0; i < 16; ++i) {
        const Byte *p = block + 4u * i;
        w[i] = ((U32)p[0] << 24) | ((U32)p[1] << 16) | ((U32)p[2] << 8) | p[3];
    }
    for (i = 16; i < 64; ++i) {
        U32 x = w[i-15], y = w[i-2];
        w[i] = w[i-16] + (rotr(x,7) ^ rotr(x,18) ^ (x >> 3)) +
               w[i-7] + (rotr(y,17) ^ rotr(y,19) ^ (y >> 10));
    }
    for (i = 0; i < 64; ++i) {
        U32 x = h + (rotr(e,6) ^ rotr(e,11) ^ rotr(e,25)) +
                ((e & f) ^ (~e & g)) + k[i] + w[i];
        U32 y = (rotr(a,2) ^ rotr(a,13) ^ rotr(a,22)) +
                ((a & b) ^ (b & c) ^ (c & a));
        h = g; g = f; f = e; e = d + x;
        d = c; c = b; b = a; a = x + y;
    }
    s->h[0] += a; s->h[1] += b; s->h[2] += c; s->h[3] += d;
    s->h[4] += e; s->h[5] += f; s->h[6] += g; s->h[7] += h;
}

static void sha_update(Sha *s, const void *data, size_t len)
{
    const Byte *p = data;
    size_t off = (size_t)(s->n % 64u);
    s->n = plus64(s->n, len);
    if (s->n > UINT64_MAX / 8u) fail("SHA-256 length overflow");
    if (off) {
        size_t n = len < 64u - off ? len : 64u - off;
        memmove(s->block + off, p, n);
        p += n; len -= n;
        if (off + n == 64u) sha_block(s, s->block);
    }
    while (len >= 64u) {
        sha_block(s, p);
        p += 64; len -= 64u;
    }
    if (len) memmove(s->block, p, len);
}

static void sha_digest(const Sha *src, Byte out[32])
{
    Sha s = *src;
    size_t off = (size_t)(s.n % 64u);
    unsigned i;
    s.block[off++] = 128u;
    if (off > 56u) {
        memset(s.block + off, 0, 64u - off);
        sha_block(&s, s.block);
        off = 0;
    }
    memset(s.block + off, 0, 56u - off);
    for (i = 0; i < 8; ++i)
        s.block[63u-i] = (Byte)((s.n * 8u) >> (8u*i));
    sha_block(&s, s.block);
    for (i = 0; i < 32; ++i)
        out[i] = (Byte)(s.h[i / 4u] >> (24u - 8u * (i % 4u)));
}

static void sha_hex(const Sha *s, char out[65])
{
    static const char digits[] = "0123456789abcdef";
    Byte d[32];
    unsigned i;
    sha_digest(s, d);
    for (i = 0; i < 32; ++i) {
        out[2u*i] = digits[d[i] >> 4];
        out[2u*i+1u] = digits[d[i] & 15u];
    }
    out[64] = 0;
}

static void digest_file(const char *path)
{
    FILE *f = !strcmp(path, "-") ? stdin : open_file(path, "rb");
    Sha sha = sha_new();
    Byte buf[65536];
    size_t n;
    char hex[65];
    while ((n = fread(buf, 1, sizeof buf, f)) != 0) sha_update(&sha, buf, n);
    close_file(f);
    sha_hex(&sha, hex);
    printf("{\"bytes\":%" PRIu64 ",\"sha256\":\"%s\"}\n", sha.n, hex);
}

enum { MIB = 1048576, MAX_FRAME = 512 * MIB };
typedef struct {
    U64 z, size, offset, raw, before, lines;
} Frame;

typedef struct {
    FILE *data;
    Frame *f;
    size_t count, cap;
    U64 bytes, raw, lines;
    int packed;
    char hash[65];
} Archive;

static U64 lf_count(const char *p, size_t n)
{
    size_t i;
    U64 k = 0;
    for (i = 0; i < n; ++i) k += (unsigned)(p[i] == '\n');
    return k;
}

static void add_frame(Archive *a, Frame frame)
{
    if (frame.z != a->bytes || frame.offset != a->raw || frame.before != a->lines ||
        !frame.size || !frame.raw || frame.raw > MAX_FRAME ||
        !frame.lines || frame.lines > frame.raw || frame.size > MAX_FRAME + 8u*MIB ||
        (!a->packed && frame.size != frame.raw))
        fail("inconsistent frame directory");
    if (a->count == a->cap) {
        if (a->cap >= 1048576u) fail("too many frames");
        a->cap = a->cap ? 2u * a->cap : 16u;
        a->f = resize(a->f, a->cap, sizeof *a->f);
    }
    a->f[a->count++] = frame;
    a->bytes = plus64(a->bytes, frame.size);
    a->raw = plus64(a->raw, frame.raw);
    a->lines = plus64(a->lines, frame.lines);
}

static U64 read_field(const char **s)
{
    if (**s != ' ') fail("bad field separator");
    ++*s;
    return decimal(s);
}

static Archive archive_open(const char *data, const char *idx)
{
    FILE *f = open_file(idx, "rb");
    Archive a;
    char line[256];
    long n;
    int ended = 0;
    memset(&a, 0, sizeof a);
    if (!fgets(line, sizeof line, f)) fail("missing directory header");
    if (!strcmp(line, "NDS1\n")) a.packed = 1;
    else if (strcmp(line, "NDR1\n")) fail("unknown directory header");
    while (fgets(line, sizeof line, f)) {
        const char *s = line + 1;
        if (ended) fail("trailing directory data");
        if (*line == 'F') {
            Frame b;
            b.z = read_field(&s); b.size = read_field(&s);
            b.offset = read_field(&s); b.raw = read_field(&s);
            b.before = read_field(&s); b.lines = read_field(&s);
            if (strcmp(s, "\n")) fail("trailing frame data");
            add_frame(&a, b);
        } else if (*line == 'E') {
            if (!a.count || read_field(&s) != a.bytes || read_field(&s) != a.raw ||
                read_field(&s) != a.lines || *s++ != ' ' ||
                strspn(s, "0123456789abcdef") != 64u || strcmp(s+64, "\n"))
                fail("bad directory trailer");
            memmove(a.hash, s, 64);
            ended = 1;
        } else fail("unknown directory entry");
    }
    close_file(f);
    if (!ended) fail("incomplete directory");
    a.data = open_file(data, "rb");
    if (a.bytes > (U64)LONG_MAX || fseek(a.data, 0, SEEK_END) ||
        (n = ftell(a.data)) < 0 || (U64)n != a.bytes)
        fail("source size differs or host lacks large-file seek");
    return a;
}

static void archive_close(Archive *a)
{
    close_file(a->data);
    free(a->f);
}

#ifdef NDJSON_ZSTD
static size_t zcheck(size_t rc)
{
    if (ZSTD_isError(rc)) fail(ZSTD_getErrorName(rc));
    return rc;
}
#endif

static char *read_frame(const Archive *a, size_t i)
{
    const Frame *b;
    char *raw;
    if (i >= a->count) fail("invalid frame number");
    b = &a->f[i];
    raw = resize(NULL, (size_t)b->raw + 1u, 1);
    if (fseek(a->data, (long)b->z, SEEK_SET)) fail("seek failed");
    if (a->packed) {
#ifdef NDJSON_ZSTD
        Byte *buf = resize(NULL, (size_t)b->size, 1);
        if (fread(buf, 1, (size_t)b->size, a->data) != b->size ||
            zcheck(ZSTD_findFrameCompressedSize(buf, (size_t)b->size)) != b->size ||
            zcheck(ZSTD_decompress(raw, (size_t)b->raw, buf, (size_t)b->size)) != b->raw)
            fail("invalid compressed frame");
        free(buf);
#else
        fail("Zstandard input requires -DNDJSON_ZSTD and -lzstd, or use index on plaintext");
#endif
    } else if (fread(raw, 1, (size_t)b->raw, a->data) != b->raw)
        fail("truncated raw frame");
    raw[b->raw] = 0;
    if (raw[b->raw-1u] != '\n' || memchr(raw, 0, (size_t)b->raw) ||
        lf_count(raw, (size_t)b->raw) != b->lines)
        fail("line count differs from index");
    return raw;
}

/* Find the end of a one-based row by decoding just its containing frame.
 * The byte count can be used to serve an exact prefix without a raw copy. */
static void locate_row(const char *data, const char *idx, U64 line)
{
    Archive a = archive_open(data, idx);
    size_t i;
    if (!line || line > a.lines) fail("line outside export");
    for (i = 0; i < a.count; ++i) {
        const Frame *f = &a.f[i];
        char *buf, *end;
        U64 j;
        if (line > f->before + f->lines) continue;
        buf = read_frame(&a, i);
        end = buf;
        for (j = f->before; j < line; ++j) end = strchr(end, '\n') + 1;
        printf("{\"line\":%" PRIu64 ",\"bytes\":%" PRIu64
               ",\"frame\":%zu,\"frame_start\":%" PRIu64
               ",\"source_sha256\":\"%s\"}\n", line,
               f->offset + (U64)(end-buf), i, f->z, a.hash);
        free(buf);
        break;
    }
    archive_close(&a);
}

static void report_archive(const Archive *a)
{
    printf("{\"format\":\"%s\",\"frames\":%zu,\"bytes\":%" PRIu64
           ",\"raw_bytes\":%" PRIu64 ",\"lines\":%" PRIu64
           ",\"raw_sha256\":\"%s\"}\n", a->packed ? "NDS1" : "NDR1",
           a->count, a->bytes, a->raw, a->lines, a->hash);
}

static void verify_archive(const char *data, const char *idx, const char *expected)
{
    Archive a = archive_open(data, idx);
    Sha hash = sha_new();
    char hex[65];
    size_t i;
    for (i = 0; i < a.count; ++i) {
        char *buf = read_frame(&a, i);
        sha_update(&hash, buf, (size_t)a.f[i].raw);
        free(buf);
    }
    sha_hex(&hash, hex);
    if (strcmp(hex, a.hash) || (expected && strcmp(hex, expected)))
        fail("raw digest mismatch");
    report_archive(&a);
    archive_close(&a);
}

typedef struct {
    FILE *src, *dst, *index;
    Archive a;
    Sha hash;
    U64 limit;
    int compressed_input;
#ifdef NDJSON_ZSTD
    ZSTD_DCtx *decoder;
    ZSTD_CCtx *encoder;
    ZSTD_inBuffer in;
    size_t pending;
    Byte *input, *packed, *check;
    size_t bound;
#endif
} Packer;

static FILE *new_file(const char *path)
{
    FILE *old = fopen(path, "rb");
    if (old) {
        fclose(old);
        fprintf(stderr, "ndjson: refusing existing output: %s\n", path);
        exit(EXIT_FAILURE);
    }
    if (errno != ENOENT) file_error(path);
    return open_file(path, "wb");
}

static void init_codec(Packer *p, size_t span, int level, int workers)
{
#ifdef NDJSON_ZSTD
    if (p->compressed_input) {
        p->input = resize(NULL, MIB, 1);
        p->decoder = ZSTD_createDCtx();
        if (!p->decoder) fail("cannot create decoder");
        zcheck(ZSTD_DCtx_setParameter(p->decoder, ZSTD_d_windowLogMax, 28));
    }
    if (p->dst) {
        p->bound = zcheck(ZSTD_compressBound(span));
        p->packed = resize(NULL, p->bound, 1);
        p->check = resize(NULL, span, 1);
        p->encoder = ZSTD_createCCtx();
        if (!p->encoder) fail("cannot create encoder");
        zcheck(ZSTD_CCtx_setParameter(p->encoder, ZSTD_c_compressionLevel, level));
        zcheck(ZSTD_CCtx_setParameter(p->encoder, ZSTD_c_checksumFlag, 1));
        if (workers)
            zcheck(ZSTD_CCtx_setParameter(p->encoder, ZSTD_c_nbWorkers, workers));
    }
#else
    (void)span; (void)level; (void)workers;
    if (p->compressed_input || p->dst) fail("build with -DNDJSON_ZSTD -lzstd");
#endif
}

static size_t read_plain(Packer *p, char *buf, size_t room)
{
    if (!p->compressed_input) {
        size_t n = fread(buf, 1, room, p->src);
        if (ferror(p->src)) fail("read failed");
        return n;
    }
#ifdef NDJSON_ZSTD
    {
        ZSTD_outBuffer out = {buf, room, 0};
        while (out.pos < out.size) {
            if (p->in.pos == p->in.size) {
                p->in.src = p->input;
                p->in.size = fread(p->input, 1, MIB, p->src);
                p->in.pos = 0;
                if (ferror(p->src)) fail("read failed");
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
#else
    fail("compressed input unavailable");
    return 0;
#endif
}

static void output_frame(Packer *p, const char *buf, size_t n)
{
    Archive *a = &p->a;
    Frame b = {a->bytes, n, a->raw, n, a->lines, lf_count(buf, n)};
    sha_update(&p->hash, buf, n);
    if (memchr(buf, 0, n)) fail("NUL in NDJSON");
#ifdef NDJSON_ZSTD
    if (p->dst) {
        size_t len = zcheck(ZSTD_compress2(p->encoder, p->packed, p->bound, buf, n));
        if (zcheck(ZSTD_decompress(p->check, n, p->packed, len)) != n ||
            memcmp(p->check, buf, n)) fail("frame round trip failed");
        if (plus64(a->bytes, len) > p->limit) fail("compressed size budget exceeded");
        write_all(p->dst, p->packed, len);
        b.size = len;
    }
#endif
    add_frame(a, b);
    if (fprintf(p->index, "F %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64
                " %" PRIu64 " %" PRIu64 "\n", b.z, b.size, b.offset, b.raw,
                b.before, b.lines) < 0 || fflush(p->index))
        fail("frame directory write failed");
    fprintf(stderr, "frame=%zu lines=%" PRIu64 " raw=%" PRIu64 " stored=%" PRIu64 "\n",
            a->count, a->lines, a->raw, a->bytes);
}

static void finish_pack(Packer *p, const char *expected)
{
    Archive *a = &p->a;
    close_file(p->src);
    if (p->dst) close_file(p->dst);
    if (!a->count) fail("empty input");
    sha_hex(&p->hash, a->hash);
    if (expected && strcmp(expected, "-") && strcmp(expected, a->hash))
        fail("input digest does not match pin");
    fprintf(p->index, "E %" PRIu64 " %" PRIu64 " %" PRIu64 " %s\n",
            a->bytes, a->raw, a->lines, a->hash);
    close_file(p->index);
    report_archive(a);
    free(a->f);
#ifdef NDJSON_ZSTD
    ZSTD_freeDCtx(p->decoder);
    ZSTD_freeCCtx(p->encoder);
    free(p->input); free(p->packed); free(p->check);
#endif
}

static void make_index(int argc, char **argv)
{
    Packer p;
    size_t used = 0, span;
    char *buf;
    int raw = !strcmp(argv[1], "index");
    int level = 8, workers = 0;
    const char *expected = NULL;
    if ((raw && (argc < 4 || argc > 5)) || (!raw && (argc < 5 || argc > 10)))
        fail("index INPUT IDX [MiB] | pack[-raw] INPUT OUTPUT IDX [MiB [level [workers [pin [limit]]]]]");
#ifndef NDJSON_ZSTD
    if (!raw) fail("pack requires -DNDJSON_ZSTD -lzstd");
#endif
    memset(&p, 0, sizeof p);
    p.compressed_input = !strcmp(argv[1], "pack");
    p.hash = sha_new();
    span = MIB * (size_t)(argc > 5 - raw ? arg_number(argv[5-raw], 1, 512) : 480u);
    if (argc > 6) level = (int)arg_number(argv[6], 1, 19);
    if (argc > 7) workers = (int)arg_number(argv[7], 0, 32);
    if (argc > 8) expected = argv[8];
    p.limit = argc > 9 ? arg_number(argv[9], 1, UINT64_MAX) : UINT64_MAX;
    p.src = !strcmp(argv[2], "-") ? stdin : open_file(argv[2], "rb");
    if (!raw) p.dst = new_file(argv[3]);
    p.index = new_file(argv[4-raw]);
    p.a.packed = !raw;
    fputs(raw ? "NDR1\n" : "NDS1\n", p.index);
    init_codec(&p, span, level, workers);
    buf = resize(NULL, span, 1);
    for (;;) {
        size_t n = read_plain(&p, buf + used, span - used);
        size_t cut;
        used += n;
        if (!used) break;
        cut = used;
        while (cut && buf[cut-1u] != '\n') --cut;
        if (!cut) fail("record exceeds frame size or missing final LF");
        output_frame(&p, buf, cut);
        used -= cut;
        if (used) memmove(buf, buf + cut, used);
    }
    free(buf);
    finish_pack(&p, expected);
}

static void extract_rows(const char *data, const char *idx, U64 first, U64 last)
{
    Archive a = archive_open(data, idx);
    Sha sha = sha_new();
    size_t i;
    char hex[65];
    if (!first || first > last || last > a.lines) fail("line interval outside export");
    for (i = 0; i < a.count; ++i) {
        Frame b = a.f[i];
        char *buf, *start, *end;
        U64 j;
        if (b.before >= last || b.before + b.lines < first) continue;
        buf = read_frame(&a, i);
        start = buf; end = buf + b.raw;
        for (j = b.before + 1u; j < first; ++j) start = strchr(start, '\n') + 1;
        if (b.before + b.lines > last) {
            end = start;
            for (j = first > b.before ? first-1u : b.before; j < last; ++j)
                end = strchr(end, '\n') + 1;
        }
        write_all(stdout, start, (size_t)(end-start));
        sha_update(&sha, start, (size_t)(end-start));
        free(buf);
    }
    if (fflush(stdout)) fail("extract write failed");
    sha_hex(&sha, hex);
    fprintf(stderr, "{\"bytes\":%" PRIu64 ",\"lines\":%" PRIu64
            ",\"sha256\":\"%s\"}\n", sha.n, last-first+1u, hex);
    archive_close(&a);
}

/*
 * Parse the compact 3.1 wire grammar.  A reference retains its precise byte
 * interval.  Literals, binder metadata and indices such as the number of a
 * projection are never treated as references.  Owner references (constants,
 * projections and members of a mutual declaration) have two consequences:
 * keep the name and keep the declaration that binds the name.
 */
enum Space { NAME, LEVEL, EXPR, DECL, HEADER };
enum Kind { HEADER_ROW, STR, NUM, PARAM, SUCC, MAXIMUM, IMAX, APP, BVAR,
            CONST_REF, FORALL, LAMBDA, LET, PROJ, SORT, NAT, STRING, MDATA,
            AXIOM, DEF, THM, OPAQUE, QUOT, INDUCTIVE };
enum Role { NREF, LREF, EREF, OWNER, MEMBER, PARAMETER, TYPE_REF, VALUE_REF,
            NID, LID, EID };
typedef struct {
    const char *lo, *hi;
    U32 id;
    enum Role role;
} Ref;

typedef struct {
    const char *lo, *hi;
} Span;

typedef struct {
    const char *text, *end;
    enum Space space;
    enum Kind kind;
    U32 id;
    Ref *v;
    size_t n, cap;
    Span part, components[3];
    U64 line;
} Row;

static void bad_row(const Row *r, const char *msg)
{
    fprintf(stderr, "ndjson: line %" PRIu64 ": %s: %.180s\n", r->line, msg, r->text);
    exit(EXIT_FAILURE);
}

static const char *expect(const Row *r, const char *s, const char *token)
{
    size_t n = strlen(token);
    if (strncmp(s, token, n)) bad_row(r, "unexpected JSON token");
    return s + n;
}

static const char *quoted(const Row *r, const char *p)
{
    if (*p != '"') bad_row(r, "expected a string");
    ++p;
    while (*p != '"') {
        if ((unsigned char)*p < 32u) bad_row(r, "control character in string");
        if (*p == '\\') {
            ++p;
            if (*p == 'u') {
                unsigned i;
                for (i = 0; i < 4; ++i) {
                    ++p;
                    if (!*p || !strchr("0123456789ABCDEFabcdef", *p))
                        bad_row(r, "invalid unicode escape");
                }
            } else if (!*p || !strchr("\"\\/bfnrt", *p)) bad_row(r, "invalid escape");
        }
        ++p;
    }
    return p + 1;
}

static const char *natural(const Row *r, const char *s)
{
    if (!digit(*s)) bad_row(r, "expected a natural number");
    if (*s == '0' && digit(s[1])) bad_row(r, "leading zero");
    do { ++s; } while (digit(*s));
    return s;
}

static const char *boolean(const Row *r, const char *s)
{
    return *s == 't' ? expect(r, s, "true") : expect(r, s, "false");
}

/* Metadata is opaque to the kernel and never a source of expression IDs. */
static const char *json_value(const Row *r, const char *s, unsigned depth)
{
    char end;
    if (depth > 64u) bad_row(r, "metadata nesting limit");
    if (*s == '"') return quoted(r, s);
    if (*s == 't' || *s == 'f') return boolean(r, s);
    if (*s == 'n') return expect(r, s, "null");
    if (*s != '[' && *s != '{') return natural(r, s + (*s == '-'));
    end = *s++ == '[' ? ']' : '}';
    if (*s != end) {
        for (;;) {
            if (end == '}') s = expect(r, quoted(r, s), ":");
            s = json_value(r, s, depth + 1u);
            if (*s != ',') break;
            ++s;
        }
    }
    if (*s != end) bad_row(r, "malformed JSON group");
    return s + 1;
}

static U32 id32(const Row *r, const char **s)
{
    const char *q = *s;
    U32 v = 0;
    if (!digit(*q) || (*q == '0' && digit(q[1]))) bad_row(r, "invalid ID");
    do {
        unsigned d = (unsigned)(*q++ - '0');
        if (v > (UINT32_MAX - d) / 10u) bad_row(r, "ID exceeds 32 bits");
        v = 10u*v + d;
    } while (digit(*q));
    *s = q;
    return v;
}

static const char *reference(Row *r, const char *s, enum Role role)
{
    Ref *x;
    if (r->n == r->cap) {
        if (r->cap >= 1048576u) bad_row(r, "too many references in one record");
        r->cap = r->cap ? 2u*r->cap : 16u;
        r->v = resize(r->v, r->cap, sizeof *r->v);
    }
    x = &r->v[r->n++];
    x->lo = s; x->role = role;
    x->id = id32(r, &s);
    x->hi = s;
    if (role >= NID) r->id = x->id;
    return s;
}

static const char *ref_list(Row *r, const char *s, enum Role role)
{
    s = expect(r, s, "[");
    if (*s != ']') {
        for (;;) {
            s = reference(r, s, role);
            if (*s != ',') break;
            ++s;
        }
    }
    return expect(r, s, "]");
}

static enum Space ref_space(enum Role role)
{
    if (role == EREF || role == EID || role == TYPE_REF || role == VALUE_REF)
        return EXPR;
    if (role == LREF || role == LID) return LEVEL;
    return NAME;
}

static int matches(Span key, const char *what)
{
    size_t len = (size_t)(key.hi-key.lo);
    return strlen(what) == len && !memcmp(key.lo, what, len);
}

static Span get_key(const Row *r, const char **p)
{
    const char *s = *p;
    const char *end = quoted(r, s);
    Span k = {s + 1, end - 1};
    *p = expect(r, end, ":");
    return k;
}

static const char *name_row(Row *r, const char *s)
{
    s = reference(r, s, NID);
    if (!strncmp(s, ",\"str\":", 7)) {
        r->kind = STR;
        s = expect(r, s, ",\"str\":{\"pre\":");
        s = reference(r, s, NREF);
        s = expect(r, s, ",\"str\":");
        r->part.lo = s + 1;
        s = quoted(r, s);
        r->part.hi = s - 1;
    } else {
        r->kind = NUM;
        s = expect(r, s, ",\"num\":{\"i\":");
        r->part.lo = s;
        s = natural(r, s);
        r->part.hi = s;
        s = expect(r, s, ",\"pre\":");
        s = reference(r, s, NREF);
    }
    return expect(r, s, "}}");
}

static const char *level_row(Row *r, const char *s)
{
    Span key;
    s = reference(r, s, LID);
    s = expect(r, s, ",");
    key = get_key(r, &s);
    if (matches(key, "param")) {
        r->kind = PARAM;
        s = reference(r, s, NREF);
    } else if (matches(key, "succ")) {
        r->kind = SUCC;
        s = reference(r, s, LREF);
    } else {
        if (matches(key, "max")) r->kind = MAXIMUM;
        else if (matches(key, "imax")) r->kind = IMAX;
        else bad_row(r, "unknown universe constructor");
        s = ref_list(r, s, LREF);
        if (r->n != 3u) bad_row(r, "expected two level arguments");
    }
    return expect(r, s, "}");
}

static const char *binder_row(Row *r, const char *s)
{
    s = expect(r, s, "{\"binderInfo\":");
    s = quoted(r, s);
    s = reference(r, expect(r, s, ",\"body\":"), EREF);
    s = reference(r, expect(r, s, ",\"name\":"), NREF);
    s = reference(r, expect(r, s, ",\"type\":"), EREF);
    return expect(r, s, "}");
}

static const char *expr_after_id(Row *r, const char *s)
{
    Span key;
    s = reference(r, s, EID);
    s = expect(r, s, ",");
    key = get_key(r, &s);
    if (matches(key, "lam")) {
        r->kind = LAMBDA;
        s = binder_row(r, s);
    } else if (matches(key, "sort")) {
        r->kind = SORT;
        s = reference(r, s, LREF);
    } else if (matches(key, "letE")) {
        r->kind = LET;
        s = reference(r, expect(r, s, "{\"body\":"), EREF);
        s = reference(r, expect(r, s, ",\"name\":"), NREF);
        s = boolean(r, expect(r, s, ",\"nondep\":"));
        s = reference(r, expect(r, s, ",\"type\":"), EREF);
        s = reference(r, expect(r, s, ",\"value\":"), EREF);
        s = expect(r, s, "}");
    } else if (matches(key, "proj")) {
        r->kind = PROJ;
        s = natural(r, expect(r, s, "{\"idx\":"));
        s = reference(r, expect(r, s, ",\"struct\":"), EREF);
        s = reference(r, expect(r, s, ",\"typeName\":"), OWNER);
        s = expect(r, s, "}");
    } else if (matches(key, "natVal") || matches(key, "strVal")) {
        r->kind = matches(key, "strVal") ? STRING : NAT;
        s = quoted(r, s);
    } else if (matches(key, "mdata")) {
        r->kind = MDATA;
        s = expect(r, s, "{\"data\":");
        r->part.lo = s;
        s = json_value(r, s, 0);
        r->part.hi = s;
        s = reference(r, expect(r, s, ",\"expr\":"), EREF);
        s = expect(r, s, "}");
    } else bad_row(r, "unknown expression constructor");
    return expect(r, s, "}");
}

static const char *expr_before_id(Row *r, const char *s, Span k)
{
    if (matches(k, "const")) {
        r->kind = CONST_REF;
        s = reference(r, expect(r, s, "{\"name\":"), OWNER);
        s = ref_list(r, expect(r, s, ",\"us\":"), LREF);
        s = expect(r, s, "}");
    } else if (matches(k, "forallE")) {
        r->kind = FORALL;
        s = binder_row(r, s);
    } else if (matches(k, "bvar")) {
        r->kind = BVAR;
        s = natural(r, s);
    } else if (matches(k, "mdata")) {
        r->kind = MDATA;
        s = reference(r, expect(r, s, "{\"expr\":"), EREF);
        s = expect(r, s, ",\"data\":");
        r->part.lo = s;
        s = json_value(r, s, 0);
        r->part.hi = s;
        s = expect(r, s, "}");
    } else bad_row(r, "unknown record");
    s = reference(r, expect(r, s, ",\"ie\":"), EID);
    return expect(r, s, "}");
}

static const char *decl_obj(Row *r, const char *s, int rule);

static const char *object_list(Row *r, const char *s, int rule)
{
    s = expect(r, s, "[");
    if (*s != ']') {
        for (;;) {
            s = decl_obj(r, s, rule);
            if (*s != ',') break;
            ++s;
        }
    }
    return expect(r, s, "]");
}

static const char *decl_obj(Row *r, const char *s, int rule)
{
    unsigned flags = 0;
    s = expect(r, s, "{");
    for (;;) {
        Span k = get_key(r, &s);
        unsigned flag = 0;
        if (matches(k, "name")) {
            flag = 1u;
            s = reference(r, s, MEMBER);
            if (!r->id) r->id = r->v[r->n-1u].id;
        } else if (matches(k, "levelParams")) {
            flag = 2u;
            s = ref_list(r, s, PARAMETER);
        } else if (matches(k, "type")) {
            flag = 4u;
            s = reference(r, s, TYPE_REF);
        } else if (matches(k, "value")) {
            flag = 8u;
            s = reference(r, s, VALUE_REF);
        } else if (matches(k, "all") || matches(k, "ctors")) s = ref_list(r, s, OWNER);
        else if (matches(k, "rules")) {
            if (rule) bad_row(r, "nested reduction rules");
            s = object_list(r, s, 1);
        } else if (matches(k, "ctor") || matches(k, "induct")) {
            flag = 16u;
            s = reference(r, s, OWNER);
        } else if (matches(k, "rhs")) {
            flag = 32u;
            s = reference(r, s, EREF);
        } else if (matches(k, "cidx") || matches(k, "nfields") ||
                   matches(k, "numFields") || matches(k, "numParams") ||
                   matches(k, "numIndices") || matches(k, "numNested") ||
                   matches(k, "numMinors") || matches(k, "numMotives"))
            s = natural(r, s);
        else if (matches(k, "isUnsafe") || matches(k, "isRec") ||
                 matches(k, "isReflexive") || matches(k, "k"))
            s = boolean(r, s);
        else if (matches(k, "safety") || matches(k, "kind")) s = quoted(r, s);
        else if (matches(k, "hints")) s = json_value(r, s, 0);
        else bad_row(r, "unknown declaration field");
        if (flags & flag) bad_row(r, "duplicate declaration field");
        flags |= flag;
        if (*s != ',') break;
        ++s;
    }
    if (rule ? flags != 48u : (flags & 7u) != 7u) bad_row(r, "missing declaration field");
    if (!rule && ((r->kind == THM || r->kind == DEF || r->kind == OPAQUE) !=
                  ((flags & 8u) != 0u))) bad_row(r, "unexpected or missing value");
    return expect(r, s, "}");
}

static const char *inductive_row(Row *r, const char *s)
{
    unsigned i, mask = 0;
    s = expect(r, s, "{");
    for (i = 0; i < 3; ++i) {
        unsigned j;
        Span k;
        if (i) s = expect(r, s, ",");
        k = get_key(r, &s);
        if (matches(k, "types")) j = 0;
        else if (matches(k, "ctors")) j = 1;
        else if (matches(k, "recs")) j = 2;
        else { bad_row(r, "unknown inductive member"); return s; }
        if (mask & (1u << j)) bad_row(r, "duplicate member list");
        mask |= 1u << j;
        r->components[j].lo = s;
        s = object_list(r, s, 0);
        r->components[j].hi = s;
    }
    if (!r->id) bad_row(r, "empty inductive declaration");
    return expect(r, s, "}");
}

static const char *general_row(Row *r, const char *s)
{
    Span k;
    s = expect(r, s, "{");
    k = get_key(r, &s);
    if (matches(k, "in")) {
        r->space = NAME;
        return name_row(r, s);
    }
    if (matches(k, "il")) {
        r->space = LEVEL;
        return level_row(r, s);
    }
    if (matches(k, "ie")) {
        r->space = EXPR;
        return expr_after_id(r, s);
    }
    if (matches(k, "meta")) {
        r->space = HEADER;
        r->kind = HEADER_ROW;
        return expect(r, json_value(r, s, 0), "}");
    }
    r->space = DECL;
    if (matches(k, "axiom")) r->kind = AXIOM;
    else if (matches(k, "def")) r->kind = DEF;
    else if (matches(k, "thm")) r->kind = THM;
    else if (matches(k, "opaque")) r->kind = OPAQUE;
    else if (matches(k, "quot")) r->kind = QUOT;
    else if (matches(k, "inductive")) r->kind = INDUCTIVE;
    else {
        r->space = EXPR;
        return expr_before_id(r, s, k);
    }
    s = r->kind == INDUCTIVE ? inductive_row(r, s) : decl_obj(r, s, 0);
    return expect(r, s, "}");
}

static void parse_row(Row *r, const char *s, U64 line)
{
    static const char app[] = "{\"app\":{\"arg\":";
    r->line = line; r->text = s; r->n = 0; r->id = 0;
    if (!strncmp(s, app, sizeof app - 1u)) {
        r->space = EXPR; r->kind = APP;
        s = reference(r, s + sizeof app - 1u, EREF);
        s = reference(r, expect(r, s, ",\"fn\":"), EREF);
        s = reference(r, expect(r, s, "},\"ie\":"), EID);
        s = expect(r, s, "}");
    } else s = general_row(r, s);
    if (*s) bad_row(r, "trailing JSON data");
    if ((r->space == HEADER) != (line == 1)) bad_row(r, "expected one initial header");
    r->end = s;
}

typedef struct {
    U32 used[4];
    U64 line, bytes, kinds[INDUCTIVE + 1];
    Sha hash;
} Counts;

static Counts initial_counts(void)
{
    Counts c;
    memset(&c, 0, sizeof c);
    c.used[NAME] = 1;
    c.used[LEVEL] = 1;
    return c;
}

static void count_row(Counts *c, const Row *r)
{
    size_t i;
    if (r->space < DECL &&
        !guarded((U64)(r->id == c->used[r->space]), r->id,
                 (U64)c->used[r->space]+1u, UINT64_C(4294967296)))
        bad_row(r, "ID is not dense");
    for (i = 0; i < r->n; ++i) {
        const Ref *x = &r->v[i];
        if (x->role < NID &&
            !guarded(1, x->id, c->used[ref_space(x->role)], UINT64_C(4294967296)))
            bad_row(r, "forward or unknown reference");
        if ((x->role == OWNER || x->role == MEMBER) && x->id == 0)
            bad_row(r, "anonymous constant");
    }
    if (r->space != HEADER) {
        if (c->used[r->space] == UINT32_MAX) bad_row(r, "ID space exhausted");
        ++c->used[r->space];
    }
    ++c->kinds[r->kind];
    c->line = r->line;
    c->bytes = plus64(c->bytes, (size_t)(r->end-r->text)+1u);
}

static void print_counts(const Counts *c)
{
    printf("{\"lines\":%" PRIu64 ",\"bytes\":%" PRIu64 ",\"names\":%" PRIu32
           ",\"levels\":%" PRIu32 ",\"exprs\":%" PRIu32 ",\"decls\":%" PRIu32
           ",\"theorems\":%" PRIu64 ",\"axioms\":%" PRIu64 ",\"defs\":%" PRIu64
           ",\"opaque\":%" PRIu64 ",\"inductives\":%" PRIu64 ",\"quot\":%" PRIu64
           ",\"mdata\":%" PRIu64 "}\n", c->line, c->bytes, c->used[NAME]-1u,
           c->used[LEVEL]-1u, c->used[EXPR], c->used[DECL], c->kinds[THM],
           c->kinds[AXIOM], c->kinds[DEF], c->kinds[OPAQUE], c->kinds[INDUCTIVE],
           c->kinds[QUOT], c->kinds[MDATA]);
}

static char *split_line(char *s, const char *end)
{
    char *p = memchr(s, '\n', (size_t)(end-s));
    if (!p || memchr(s, 0, (size_t)(p-s))) fail("missing LF or embedded NUL");
    *p = 0;
    return p + 1;
}

typedef void (*Visitor)(void *, const Row *, const Counts *);

static Counts walk(const Archive *a, Visitor visit, void *ctx)
{
    Counts c = initial_counts();
    Row r;
    size_t i;
    Sha hash = sha_new();
    char hex[65];
    memset(&r, 0, sizeof r);
    for (i = 0; i < a->count; ++i) {
        char *buf = read_frame(a, i), *s = buf, *end = buf + a->f[i].raw;
        sha_update(&hash, buf, (size_t)a->f[i].raw);
        while (s < end) {
            char *next = split_line(s, end);
            parse_row(&r, s, c.line+1u);
            count_row(&c, &r);
            if (visit) visit(ctx, &r, &c);
            s = next;
        }
        free(buf);
        fprintf(stderr, "read=%zu/%zu lines=%" PRIu64 " decls=%" PRIu32 "\n",
                i+1u, a->count, c.line, c.used[DECL]);
    }
    sha_hex(&hash, hex);
    if (strcmp(hex, a->hash) || c.line != a->lines || c.bytes != a->raw)
        fail("source identity mismatch");
    c.hash = hash;
    free(r.v);
    return c;
}

static void scan_archive(const char *data, const char *idx)
{
    Archive a = archive_open(data, idx);
    Counts c = walk(&a, NULL, NULL);
    print_counts(&c);
    archive_close(&a);
}

/*
 * An input line of the request file is "lane cut selector".  A lane is
 * 0..63.  The selectors of one lane are unioned.  A positive cut removes
 * only the value of a theorem at or before that 1-based source line.
 * KEEP:CUT preserves all proofs through KEEP, including pinned primitives.
 * Targets are resolved by a component trie, with exact comparisons.
 */
#define NONE UINT32_MAX
#define TAG_NAME UINT32_C(0x80000000)
#define TAG_LEVEL UINT32_C(0xa0000000)
#define TAG_OWNER UINT32_C(0xc0000000)
#define TAG_LIST UINT32_C(0xe0000000)
#define LOWER UINT32_C(0x1fffffff)
#define EXPR_LIMIT UINT32_C(0x80000000)
#define LANE(i) (UINT64_C(1) << (i))

typedef struct {
    U32 parent, resolved;
    U64 mask;
    char *key;
    size_t len;
} Target;

typedef struct {
    U32 start, end;
    U64 mask;
} Range;

typedef struct {
    U64 active, remainder, covered;
    U32 cut[64], keep[64];
    Target *trie;
    U32 *table;
    size_t slots, tokens, cap;
    Range *range;
    size_t nr, rc;
} Query;

static U64 lanes_arg(const char *s);

static void *zeros(size_t n, size_t width)
{
    void *p;
    if (!width || n > SIZE_MAX / width) fail("array size overflow");
    p = calloc(n ? n : 1, width);
    if (!p) fail("allocation failed");
    return p;
}

static U32 component_hash(U32 parent, const char *s, size_t n)
{
    U32 h = parent * 2654435761u;
    size_t i;
    for (i = 0; i < n; ++i) h = (h ^ (Byte)s[i]) * 16777619u;
    return h ^ (h >> 16);
}

static size_t token_slot(const Query *q, U32 parent, const char *s, size_t n)
{
    size_t slot = component_hash(parent, s, n) & (q->slots-1u);
    while (q->table[slot]) {
        const Target *t = &q->trie[q->table[slot]];
        if (t->parent == parent && t->len == n && !memcmp(t->key, s, n)) break;
        slot = (slot+1u) & (q->slots-1u);
    }
    return slot;
}

static void grow_table(Query *q)
{
    size_t i;
    if (q->slots >= 4194304u) fail("too many target components");
    q->slots = q->slots ? 2u*q->slots : 256u;
    free(q->table);
    q->table = zeros(q->slots, sizeof *q->table);
    for (i = 1; i <= q->tokens; ++i) {
        const Target *t = &q->trie[i];
        q->table[token_slot(q, t->parent, t->key, t->len)] = (U32)i;
    }
}

static U32 add_part(Query *q, U32 parent, const char *s, size_t n)
{
    size_t slot;
    Target *t;
    if (!n) fail("empty name component");
    if (2u*(q->tokens+1u) >= q->slots) grow_table(q);
    slot = token_slot(q, parent, s, n);
    if (q->table[slot]) return q->table[slot];
    if (q->tokens+1u >= q->cap) {
        q->cap = q->cap ? q->cap*2u : 128u;
        q->trie = resize(q->trie, q->cap, sizeof *q->trie);
    }
    q->table[slot] = (U32)++q->tokens;
    t = &q->trie[q->tokens];
    t->parent = parent; t->len = n; t->mask = 0; t->resolved = 0;
    t->key = resize(NULL, n + 1u, 1);
    memmove(t->key, s, n); t->key[n] = 0;
    return (U32)q->tokens;
}

static void add_named(Query *q, const char *s, U64 mask)
{
    U32 part = 0;
    size_t depth = 0;
    for (;;) {
        const char *end = strchr(s, '.');
        if (++depth > 256u) fail("target name too deep");
        part = add_part(q, part, s, end ? (size_t)(end-s) : strlen(s));
        if (!end) break;
        s = end+1;
    }
    q->trie[part].mask |= mask;
}

static void add_range(Query *q, const char *s, U64 mask, U64 lines)
{
    U64 a = decimal(&s), b;
    Range *r;
    if (*s++ != '-') fail("expected @FIRST-LAST");
    b = decimal(&s);
    if (*s || !a || a > b || b > lines) fail("range outside source");
    if (q->nr == q->rc) {
        if (q->rc >= 65536u) fail("too many ranges");
        q->rc = q->rc ? 2u*q->rc : 16u;
        q->range = resize(q->range, q->rc, sizeof *q->range);
    }
    r = &q->range[q->nr++];
    r->start = (U32)a; r->end = (U32)b; r->mask = mask;
}

static Query read_query(const char *file, U64 lines)
{
    FILE *f = open_file(file, "rb");
    Query q;
    char buf[8192];
    memset(&q, 0, sizeof q);
    while (fgets(buf, sizeof buf, f)) {
        const char *s = buf;
        char *end = strchr(buf, '\n');
        U64 i, cut, mask, keep = 0;
        if (!end) fail("request line too long or missing LF");
        *end = 0;
        if (!*s || *s == '#') continue;
        i = decimal(&s);
        cut = read_field(&s);
        if (*s == ':') {
            ++s;
            keep = cut;
            cut = decimal(&s);
        }
        if (i >= 64u || keep > cut || cut > lines || *s++ != ' ' || !*s)
            fail("expected lane cut selector");
        mask = LANE(i);
        if ((q.active & mask) && (q.cut[i] != cut || q.keep[i] != keep))
            fail("mixed cuts in one lane");
        q.active |= mask; q.cut[i] = (U32)cut; q.keep[i] = (U32)keep;
        if (*s == '~') {
            if (cut || q.remainder) fail("use one uncut remainder selector");
            q.remainder = mask;
            q.covered = lanes_arg(s+1);
        } else if (*s == '@') add_range(&q, s+1, mask, lines);
        else add_named(&q, s, mask);
    }
    close_file(f);
    if (!q.active) fail("no targets");
    if (q.covered & (~q.active | q.remainder)) fail("bad remainder lane list");
    if (q.covered) {
        unsigned j;
        for (j = 0; j < 64; ++j)
            if (q.cut[j] && (q.covered & LANE(j)))
                fail("remainder requires complete proofs");
    }
    return q;
}

static void free_query(Query *q)
{
    size_t i;
    for (i = 1; i <= q->tokens; ++i) free(q->trie[i].key);
    free(q->trie); free(q->table); free(q->range);
}

static void target_path(FILE *out, const Query *q, U32 id)
{
    const Target *t = &q->trie[id];
    if (t->parent) {
        target_path(out, q, t->parent);
        fputc('.', out);
    }
    fputs(t->key, out);
}

/*
 * Most expressions are binary applications. They occupy exactly two words.
 * Larger fanout is stored in a segmented vector so its growth never needs
 * a second full copy. The top bit of a reference distinguishes an expression
 * from a name, a universe level, a declaration owner, or a reference list.
 */
enum { BLOCK_BITS = 20, BLOCK_SIZE = 1 << BLOCK_BITS, BLOCKS = 4096 };
typedef struct { U32 a, b; } Pair;
typedef struct { U32 parent, owner, token; } Name;
typedef struct {
    Pair deps;
    U32 top, line, name, proof;
    enum Kind kind;
} Declaration;

typedef struct {
    Pair *expr, *level;
    U32 *pool[BLOCKS];
    U64 words;
    Name *name;
    Declaration *decl;
    size_t cap[4];
    Counts c;
    Query q;
    U64 *mask[4];
} Graph;

static void *grow(void *old, size_t *cap, U32 id, size_t width)
{
    size_t n = *cap ? *cap : 1024u;
    while (id >= n) {
        if (n > SIZE_MAX / 2u) fail("too many nodes");
        n *= 2u;
    }
    *cap = n;
    return resize(old, n, width);
}

static U32 code(const Ref *x)
{
    if (ref_space(x->role) == EXPR) {
        if (x->id >= EXPR_LIMIT) fail("expression reference too large");
        return x->id;
    }
    if (x->id > LOWER) fail("name or level reference too large");
    if (x->role == OWNER) return TAG_OWNER | x->id;
    return (ref_space(x->role) == NAME ? TAG_NAME : TAG_LEVEL) | x->id;
}

static U32 *reserve_deps(Graph *g, Pair *p, size_t n)
{
    size_t start = (size_t)(g->words % BLOCK_SIZE), block;
    if (n > BLOCK_SIZE) fail("dependency vector too long");
    if (BLOCK_SIZE-start < n) {
        g->words += BLOCK_SIZE-start;
        start = 0;
    }
    block = (size_t)(g->words >> BLOCK_BITS);
    if (block >= BLOCKS) fail("dependency arena exhausted");
    if (!g->pool[block]) g->pool[block] = resize(NULL, BLOCK_SIZE, sizeof(U32));
    p->a = TAG_LIST | (U32)n; p->b = (U32)g->words;
    g->words += n;
    return g->pool[block] + start;
}

static Pair edges(Graph *g, const Row *r, U32 *proof)
{
    size_t i, n = r->n - (r->space < DECL ? 1u : 0u);
    Pair p = {NONE, NONE};
    U32 *list = NULL;
    if (r->kind == APP) {
        p.a = r->v[0].id; p.b = r->v[1].id;
        return p;
    }
    if (r->kind == THM) --n;
    if (n > 2u) list = reserve_deps(g, &p, n);
    n = 0;
    for (i = 0; i < r->n; ++i) {
        const Ref *x = &r->v[i];
        if (x->role >= NID) continue;
        if (r->kind == THM && x->role == VALUE_REF) {
            if (!proof) bad_row(r, "missing proof slot");
            *proof = x->id;
        } else {
            U32 v = code(x);
            if (list) list[n] = v;
            else if (!n) p.a = v;
            else p.b = v;
            ++n;
        }
    }
    return p;
}

static void save_name(Graph *g, const Row *r)
{
    Name *n;
    U32 parent = r->v[1].id;
    U32 token = g->name[parent].token;
    if (r->id >= g->cap[NAME])
        g->name = grow(g->name, &g->cap[NAME], r->id, sizeof *g->name);
    n = &g->name[r->id];
    n->parent = parent; n->owner = NONE; n->token = NONE;
    if (token != NONE && g->q.slots) {
        size_t slot = token_slot(&g->q, token, r->part.lo, (size_t)(r->part.hi-r->part.lo));
        U32 id = g->q.table[slot];
        if (id) n->token = id;
    }
}

static void save_decl(Graph *g, const Row *r, const Counts *c)
{
    Declaration *d;
    U32 id = c->used[DECL]-1u;
    size_t i;
    if (id >= g->cap[DECL])
        g->decl = grow(g->decl, &g->cap[DECL], id, sizeof *g->decl);
    d = &g->decl[id];
    d->top = c->used[EXPR]; d->line = (U32)r->line;
    d->kind = r->kind; d->name = r->id; d->proof = NONE;
    d->deps = edges(g, r, &d->proof);
    for (i = 0; i < r->n; ++i) {
        const Ref *x = &r->v[i];
        if (x->role == MEMBER) {
            Name *n = &g->name[x->id];
            if (n->owner != NONE) bad_row(r, "duplicate declaration name");
            n->owner = id;
            if (n->token != NONE && g->q.trie[n->token].mask) {
                Target *t = &g->q.trie[n->token];
                if (t->resolved) bad_row(r, "ambiguous target");
                t->resolved = x->id;
            }
        }
    }
}

static void save_row(void *ctx, const Row *r, const Counts *c)
{
    Graph *g = ctx;
    switch (r->space) {
    case HEADER: break;
    case EXPR:
        if (r->id >= g->cap[EXPR]) bad_row(r, "expression limit exceeded");
        g->expr[r->id] = edges(g, r, NULL);
        break;
    case LEVEL:
        if (r->id >= g->cap[LEVEL])
            g->level = grow(g->level, &g->cap[LEVEL], r->id, sizeof *g->level);
        g->level[r->id] = edges(g, r, NULL);
        break;
    case NAME: save_name(g, r); break;
    case DECL: save_decl(g, r, c); break;
    }
}

static void build_graph(Graph *g, const Archive *a, const char *targets)
{
    size_t i;
    if (a->lines >= EXPR_LIMIT) fail("source must contain fewer than 2^31 lines");
    memset(g, 0, sizeof *g);
    g->q = read_query(targets, a->lines);
    g->cap[EXPR] = (size_t)a->lines;
    g->expr = resize(NULL, g->cap[EXPR], sizeof *g->expr);
    g->name = grow(NULL, &g->cap[NAME], 0, sizeof *g->name);
    g->name[0].parent = 0; g->name[0].owner = NONE; g->name[0].token = 0;
    g->c = walk(a, save_row, g);
    for (i = 0; i < 4; ++i)
        g->mask[i] = zeros(g->c.used[i], sizeof(U64));
    fprintf(stderr, "graph pool=%" PRIu64 " words\n", g->words);
}

static void release_edges(Graph *g)
{
    size_t i;
    free(g->expr); free(g->level);
    for (i = 0; i < BLOCKS; ++i) free(g->pool[i]);
}

static void release_labels(Graph *g)
{
    size_t i;
    free(g->name); free(g->decl);
    for (i = 0; i < 4; ++i) free(g->mask[i]);
    free_query(&g->q);
}

static void seed(Graph *g, FILE *record)
{
    const Query *q = &g->q;
    size_t i;
    U32 j;
    U64 found = 0;
    for (i = 1; i <= q->tokens; ++i) {
        const Target *t = &q->trie[i];
        if (!t->mask) continue;
        if (!t->resolved) {
            fputs("missing target: ", stderr); target_path(stderr, q, (U32)i);
            fail(" (not declared)");
        }
        j = g->name[t->resolved].owner;
        g->mask[DECL][j] |= t->mask;
        found |= t->mask;
        fprintf(record, "%016" PRIx64 "\t%" PRIu32 "\t%" PRIu32 "\t%" PRIu32 "\t",
                t->mask, t->resolved, j, g->decl[j].line);
        target_path(record, q, (U32)i);
        fputc('\n', record);
    }
    for (i = 0; i < q->nr; ++i) {
        const Range *r = &q->range[i];
        for (j = 0; j < g->c.used[DECL]; ++j) {
            U32 line = g->decl[j].line;
            if (r->start <= line && line <= r->end) {
                g->mask[DECL][j] |= r->mask;
                found |= r->mask;
            }
        }
    }
    if (found != (q->active & ~q->remainder)) fail("missing or mixed target lanes");
}

static void mark(Graph *g, U32 ref, U64 mask, int *changed)
{
    U32 id;
    if (ref < EXPR_LIMIT) {
        g->mask[EXPR][ref] |= mask;
        return;
    }
    id = ref & LOWER;
    if ((ref & TAG_LIST) == TAG_LEVEL) g->mask[LEVEL][id] |= mask;
    else {
        g->mask[NAME][id] |= mask;
        if ((ref & TAG_LIST) == TAG_OWNER) {
            U32 d = g->name[id].owner;
            if (d == NONE) {
                fprintf(stderr, "undeclared reference to name %" PRIu32 "\n", id);
                fail("dependency lacks an owner");
            }
            if (mask & ~g->mask[DECL][d]) {
                g->mask[DECL][d] |= mask;
                *changed = 1;
            }
        }
    }
}

static void spread(Graph *g, Pair p, U64 mask, int *changed)
{
    if (p.a < EXPR_LIMIT && p.b < EXPR_LIMIT) {
        g->mask[EXPR][p.a] |= mask;
        g->mask[EXPR][p.b] |= mask;
    } else if (p.a == NONE) return;
    else if (p.a >= TAG_LIST) {
        const U32 *list = g->pool[p.b >> BLOCK_BITS] + (p.b & (BLOCK_SIZE-1u));
        U32 j, n = p.a & LOWER;
        for (j = 0; j < n; ++j) mark(g, list[j], mask, changed);
    } else {
        mark(g, p.a, mask, changed);
        if (p.b != NONE) mark(g, p.b, mask, changed);
    }
}

static U64 stub_mask(const Query *q, const Declaration *d)
{
    unsigned i;
    U64 result = 0;
    if (d->kind == THM) {
        for (i = 0; i < 64; ++i)
            if (q->keep[i] < d->line && d->line <= q->cut[i]) result |= LANE(i);
    }
    return result;
}

/* Insert declarations into reverse expression order where their final
 * expression has just been defined. Forward references to owners and mutual
 * blocks are settled by iteration to a fixed point, never by a pass limit. */
static unsigned close_masks(Graph *g)
{
    int changed;
    U32 i;
    unsigned passes = 0;
    do {
        U32 d = g->c.used[DECL], e = g->c.used[EXPR];
        changed = 0;
        while (e || d) {
            if (d && g->decl[d-1u].top == e) {
                U64 m = g->mask[DECL][--d];
                const Declaration *item = &g->decl[d];
                if (!m) continue;
                spread(g, item->deps, m, &changed);
                if (item->proof != NONE)
                    g->mask[EXPR][item->proof] |= m & ~stub_mask(&g->q, item);
            } else {
                U64 m = g->mask[EXPR][--e];
                if (m) spread(g, g->expr[e], m, &changed);
            }
        }
        ++passes;
        fprintf(stderr, "reverse pass=%u more=%d\n", passes, changed);
    } while (changed);
    for (i = g->c.used[LEVEL]; i > 1u; ) {
        U64 m = g->mask[LEVEL][--i];
        if (m) spread(g, g->level[i], m, &changed);
    }
    for (i = g->c.used[NAME]; i > 1u; ) {
        --i;
        g->mask[NAME][g->name[i].parent] |= g->mask[NAME][i];
    }
    g->mask[NAME][0] = g->q.active;
    g->mask[LEVEL][0] = g->q.active;
    return passes;
}

/* Built-in records and standalone roots can be absent from every named
 * target cone. Close all remaining vertices, including unattached records. */
static unsigned close_remainder(Graph *g)
{
    unsigned k;
    U64 total = 0;
    if (!g->q.remainder) return 0;
    for (k = 0; k < 4; ++k) {
        U32 i;
        for (i = k < 2u ? 1u : 0u; i < g->c.used[k]; ++i) {
            if (!(g->mask[k][i] & g->q.covered)) {
                g->mask[k][i] |= g->q.remainder;
                ++total;
            }
        }
    }
    fprintf(stderr, "residual vertices=%" PRIu64 "\n", total);
    return total ? close_masks(g) : 0;
}

/* A plan uses little-endian lengths and masks, plus a digest of its body.
 * The histogram counts nodes by their exact target membership. It supports
 * exact union costs, including the number of unselected declarations. */
typedef struct {
    U64 key;
    U32 count[4];
    int used;
} Bucket;

typedef struct {
    Bucket *table;
    size_t slots, n;
} Histogram;

static size_t bucket_at(const Histogram *h, U64 mask)
{
    U64 x = (mask ^ (mask >> 33)) * UINT64_C(0xff51afd7ed558ccd);
    size_t slot = (size_t)(x ^ (x >> 29)) & (h->slots-1u);
    while (h->table[slot].used && h->table[slot].key != mask)
        slot = (slot+1u) & (h->slots-1u);
    return slot;
}

static void histogram_add(Histogram *h, U64 mask, unsigned space, U32 count)
{
    size_t slot;
    if (2u*(h->n+1u) >= h->slots) {
        size_t i, n = h->slots;
        Bucket *prev = h->table;
        if (n >= 16777216u) fail("too many distinct membership masks");
        h->slots = n ? n*2u : 256u;
        h->table = zeros(h->slots, sizeof *h->table);
        for (i = 0; i < n; ++i)
            if (prev[i].used) h->table[bucket_at(h, prev[i].key)] = prev[i];
        free(prev);
    }
    slot = bucket_at(h, mask);
    if (!h->table[slot].used) {
        ++h->n;
        h->table[slot].used = 1;
        h->table[slot].key = mask;
    }
    h->table[slot].count[space] += count;
}

static void histogram_save(Histogram *h, FILE *out, U64 active)
{
    U32 totals[64][4] = {{0}};
    size_t j;
    unsigned i, k;
    int first = 1;
    fprintf(out, "mask\tnames\tlevels\texprs\tdecls\n");
    for (j = 0; j < h->slots; ++j) {
        Bucket *b = &h->table[j];
        if (!b->used) continue;
        fprintf(out, "%016" PRIx64 "\t%" PRIu32 "\t%" PRIu32 "\t%" PRIu32
                "\t%" PRIu32 "\n", b->key, b->count[0], b->count[1], b->count[2], b->count[3]);
        for (i = 0; i < 64; ++i) {
            if (!(b->key & LANE(i))) continue;
            for (k = 0; k < 4; ++k) totals[i][k] += b->count[k];
        }
    }
    close_file(out);
    printf("\"lanes\":[");
    for (i = 0; i < 64; ++i) {
        U32 *t = totals[i];
        if (!(active & LANE(i))) continue;
        printf("%s{\"lane\":%u,\"names\":%" PRIu32 ",\"levels\":%" PRIu32
               ",\"exprs\":%" PRIu32 ",\"decls\":%" PRIu32 ",\"lines\":%" PRIu64 "}",
               first ? "" : ",", i, t[0], t[1], t[2], t[3],
               UINT64_C(1)+t[0]+t[1]+t[2]+t[3]);
        first = 0;
    }
    puts("]}");
    free(h->table);
}

typedef struct {
    FILE *f;
    Sha hash;
} PlanIO;

static void put_word(PlanIO *w, U64 n, unsigned bytes)
{
    Byte buf[8];
    unsigned i;
    for (i = 0; i < bytes; ++i) buf[i] = (Byte)(n >> (8u*i));
    write_all(w->f, buf, bytes);
    sha_update(&w->hash, buf, bytes);
}

static void save_runs(PlanIO *w, const Graph *g, unsigned k, Histogram *h)
{
    const U64 *v = g->mask[k];
    U32 i = k < 2u ? 1u : 0u;
    while (i < g->c.used[k]) {
        U64 m = v[i];
        U32 start = i;
        do { ++i; } while (i < g->c.used[k] && v[i] == m);
        put_word(w, i-start, 4);
        put_word(w, m, 8);
        histogram_add(h, m, k, i-start);
    }
}

static void save_plan(const Graph *g, const Archive *a, const char *path, const char *hist)
{
    Histogram h = {NULL, 0, 0};
    PlanIO w;
    char hex[65];
    unsigned i;
    FILE *out = new_file(hist);
    w.hash = sha_new();
    w.f = new_file(path);
    write_all(w.f, "NDP2", 4);
    write_all(w.f, a->hash, 64);
    sha_update(&w.hash, a->hash, 64);
    put_word(&w, g->q.active, 8);
    for (i = 0; i < 64; ++i) put_word(&w, g->q.cut[i], 4);
    for (i = 0; i < 64; ++i) put_word(&w, g->q.keep[i], 4);
    for (i = 0; i < 4; ++i) put_word(&w, g->c.used[i], 4);
    for (i = 0; i < 4; ++i) save_runs(&w, g, i, &h);
    sha_hex(&w.hash, hex);
    write_all(w.f, hex, 64);
    close_file(w.f);
    printf("\"plan_body_sha256\":\"%s\",\"patterns\":%zu,", hex, h.n);
    histogram_save(&h, out, g->q.active);
}

/* Keep a declaration-to-lane witness separate from the run-length plan.
 * The mask covers the complete fixed point, not just seed memberships. */
static void save_members(const Graph *g, const char *path)
{
    static const char *const kind[] = {"axiom","def","thm","opaque","quot","inductive"};
    FILE *f = new_file(path);
    U32 i;
    fputs("decl\tline\tname\tkind\tmask\n", f);
    for (i = 0; i < g->c.used[DECL]; ++i) {
        const Declaration *d = &g->decl[i];
        if (d->kind < AXIOM || d->kind > INDUCTIVE) fail("invalid declaration kind");
        fprintf(f, "%" PRIu32 "\t%" PRIu32 "\t%" PRIu32 "\t%s\t%016" PRIx64 "\n",
                i, d->line, d->name, kind[d->kind-AXIOM], g->mask[DECL][i]);
    }
    close_file(f);
}

static void plan_archive(char **argv)
{
    Archive a = archive_open(argv[2], argv[3]);
    Graph g;
    unsigned passes;
    FILE *roots = new_file(argv[6]);
    build_graph(&g, &a, argv[4]);
    seed(&g, roots);
    close_file(roots);
    passes = close_masks(&g);
    passes += close_remainder(&g);
    release_edges(&g);
    if (argv[8]) save_members(&g, argv[8]);
    printf("{\"source_sha256\":\"%s\",\"passes\":%u,\"source\":", a.hash, passes);
    print_counts(&g.c);
    fputc(',', stdout);
    save_plan(&g, &a, argv[5], argv[7]);
    release_labels(&g);
    archive_close(&a);
}

/* The count in base[w] excludes word w.  Thus rank(id) counts strictly
 * smaller selected IDs. Bit zero is always set for names and levels and is
 * an ordinary, selectable expression for the expression table. */
typedef struct {
    U64 *bits;
    U32 *base;
    U32 size, total;
} Rank;

typedef struct {
    Rank rank[4];
    U64 lanes, rows;
    U32 cut, keep;
    char source[65], plan[65];
} Selection;

static int stub_at(const Selection *s, U64 line)
{
    return line > s->keep && line <= s->cut;
}

static unsigned ones(U64 x)
{
    x -= (x >> 1) & UINT64_C(0x5555555555555555);
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (unsigned)((x * UINT64_C(0x0101010101010101)) >> 56);
}

static U64 get_word(PlanIO *w, unsigned bytes)
{
    Byte b[8];
    U64 n = 0;
    unsigned i;
    if (fread(b, 1, bytes, w->f) != bytes) fail("truncated selection plan");
    sha_update(&w->hash, b, bytes);
    for (i = 0; i < bytes; ++i) n |= (U64)b[i] << (8u*i);
    return n;
}

static void rank_init(Rank *r, U32 size)
{
    size_t words = ((size_t)size+63u)/64u;
    r->bits = zeros(words, sizeof *r->bits);
    r->base = zeros(words, sizeof *r->base);
    r->size = size; r->total = 0;
}

static int selected(const Rank *r, U32 id)
{
    if (id >= r->size) fail("index out of range");
    return (r->bits[id >> 6] & LANE(id & 63u)) != 0u;
}

static void set_range(Rank *r, U32 lo, U32 hi)
{
    if (hi > r->size || lo > hi) fail("invalid selection range");
    while (lo < hi) {
        unsigned offset = lo & 63u;
        U32 take = hi-lo;
        U64 mask;
        if (take > 64u-offset) take = 64u-offset;
        mask = take == 64u ? UINT64_MAX : LANE(take)-1u;
        r->bits[lo >> 6] |= mask << offset;
        lo += take;
    }
}

static void rank_build(Rank *r)
{
    U32 i, n = 0, words = (r->size+63u)/64u;
    for (i = 0; i < words; ++i) {
        r->base[i] = n;
        n += ones(r->bits[i]);
    }
    r->total = n;
}

static U32 prefix(const Rank *r, U32 id)
{
    U32 w = id >> 6;
    if (id >= r->size) fail("rank index out of bounds");
    return r->base[w] + ones(r->bits[w] & (LANE(id & 63u)-1u));
}

static U32 rank_of(const Rank *r, U32 id)
{
    U64 mark = (U64)selected(r, id);
    U32 ordinal = prefix(r,id);
    if (!guarded(mark, ordinal, r->total, (U64)r->total+1u)) {
        fprintf(stderr, "reference to omitted ID %" PRIu32 "\n", id);
        fail("selection is not closed");
    }
    return ordinal;
}

static U64 lanes_arg(const char *s)
{
    U64 mask = 0;
    for (;;) {
        U64 i = decimal(&s);
        if (i >= 64u || (mask & LANE(i))) fail("unknown or repeated lane");
        mask |= LANE(i);
        if (!*s) break;
        if (*s++ != ',') fail("expected comma-separated lane numbers");
    }
    return mask;
}

static Selection read_selection(const Archive *a, const char *path, U64 lanes)
{
    Selection s;
    PlanIO w;
    char magic[4], trailer[64];
    U64 active, rows = 0;
    unsigned i;
    memset(&s, 0, sizeof s);
    s.lanes = lanes; s.cut = NONE;
    w.f = open_file(path, "rb"); w.hash = sha_new();
    if (fread(magic, 1, 4, w.f) != 4 ||
        (memcmp(magic, "NDP1", 4) && memcmp(magic, "NDP2", 4)) ||
        fread(s.source, 1, 64, w.f) != 64 || strcmp(s.source, a->hash))
        fail("plan belongs to another source");
    sha_update(&w.hash, s.source, 64);
    active = get_word(&w, 8);
    if (!lanes || (lanes & ~active)) fail("unavailable lane");
    for (i = 0; i < 64; ++i) {
        U32 cut = (U32)get_word(&w, 4);
        if (cut > a->lines) fail("bad cut position");
        if (!(lanes & LANE(i))) continue;
        if (s.cut != NONE && s.cut != cut) fail("cannot union different cuts");
        s.cut = cut;
    }
    if (magic[3] == '2') {
        s.keep = NONE;
        for (i = 0; i < 64; ++i) {
            U32 keep = (U32)get_word(&w, 4);
            if (!(lanes & LANE(i))) continue;
            if (keep > s.cut || (s.keep != NONE && keep != s.keep))
                fail("invalid or inconsistent retained prefix");
            s.keep = keep;
        }
    }
    for (i = 0; i < 4; ++i) {
        U32 n = (U32)get_word(&w, 4);
        if (n >= EXPR_LIMIT || (i < 2u && !n) || n > a->lines+1u)
            fail("bad plan dimensions");
        rows += n;
        rank_init(&s.rank[i], n);
    }
    if (rows != a->lines+1u) fail("plan size mismatch");
    for (i = 0; i < 4; ++i) {
        Rank *r = &s.rank[i];
        U32 j = i < 2u ? 1u : 0u;
        if (j) set_range(r, 0, 1);
        while (j < r->size) {
            U32 len = (U32)get_word(&w, 4);
            U64 m = get_word(&w, 8);
            if (!len || len > r->size-j || (m & ~active)) fail("invalid membership run");
            if (m & lanes) set_range(r, j, j+len);
            j += len;
        }
        rank_build(r);
        s.rows += r->total-(U32)(i < 2u);
    }
    sha_hex(&w.hash, s.plan);
    if (fread(trailer, 1, 64, w.f) != 64 || memcmp(trailer, s.plan, 64) ||
        fgetc(w.f) != EOF) fail("damaged plan or trailing data");
    close_file(w.f);
    return s;
}

static void selection_free(Selection *s)
{
    unsigned i;
    for (i = 0; i < 4; ++i) {
        free(s->rank[i].base); free(s->rank[i].bits);
    }
}

static void describe_selection(FILE *f, const Selection *s)
{
    U32 n = s->rank[NAME].total-1u, l = s->rank[LEVEL].total-1u;
    U32 e = s->rank[EXPR].total, d = s->rank[DECL].total;
    fprintf(f, "\"source_sha256\":\"%s\",\"plan_body_sha256\":\"%s\","
            "\"lanes\":\"%016" PRIx64 "\",\"cut\":%" PRIu32 ",\"keep\":%" PRIu32 ",\"names\":%" PRIu32
            ",\"levels\":%" PRIu32 ",\"exprs\":%" PRIu32 ",\"decls\":%" PRIu32
            ",\"lines\":%" PRIu64, s->source, s->plan, s->lanes, s->cut, s->keep, n, l, e, d,
            UINT64_C(1)+n+l+e+d);
}

static void show_selection(char **argv)
{
    Archive a = archive_open(argv[2], argv[3]);
    Selection s = read_selection(&a, argv[4], lanes_arg(argv[5]));
    putchar('{'); describe_selection(stdout, &s); puts("}");
    selection_free(&s); archive_close(&a);
}

typedef struct {
    char *buf;
    size_t len, cap;
} Text;

static void append(Text *t, const char *s, size_t n)
{
    if (n > SIZE_MAX - t->len) fail("line size overflow");
    if (t->len + n > t->cap) {
        t->cap = t->cap ? t->cap * 2u : 1024u;
        if (t->cap < t->len+n) t->cap = t->len+n;
        t->buf = resize(t->buf, t->cap, 1);
    }
    memmove(t->buf+t->len, s, n);
    t->len += n;
}

static void literal(Text *t, const char *s)
{
    append(t, s, strlen(s));
}

static void put_id(Text *t, U32 id)
{
    char buf[10];
    size_t n = sizeof buf;
    do {
        buf[--n] = (char)('0' + id % 10u);
        id /= 10u;
    } while (id);
    append(t, buf+n, sizeof buf-n);
}

static void rename_span(Text *t, const Row *r, const Selection *s, Span span)
{
    size_t i;
    const char *p = span.lo;
    for (i = 0; i < r->n; ++i) {
        const Ref *x = &r->v[i];
        if (x->lo < span.lo) continue;
        if (x->lo >= span.hi) break;
        append(t, p, (size_t)(x->lo-p));
        put_id(t, rank_of(&s->rank[ref_space(x->role)], x->id));
        p = x->hi;
    }
    append(t, p, (size_t)(span.hi-p));
}

static U32 field_id(const Row *r, enum Role role)
{
    size_t i;
    for (i = 0; i < r->n; ++i)
        if (r->v[i].role == role) return r->v[i].id;
    bad_row(r, "missing reference field");
    return 0;
}

static void make_axiom(Text *t, const Row *r, const Selection *s)
{
    size_t i, n = 0;
    if (!guarded((U64)(r->kind == THM && r->line > s->keep), r->line,
                 (U64)s->cut+1u, (U64)s->cut+2u))
        bad_row(r, "ineligible boundary theorem");
    literal(t, "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[");
    for (i = 0; i < r->n; ++i) {
        if (r->v[i].role == PARAMETER) {
            if (n++) literal(t, ",");
            put_id(t, rank_of(&s->rank[NAME], r->v[i].id));
        }
    }
    literal(t, "],\"name\":");
    put_id(t, rank_of(&s->rank[NAME], r->id));
    literal(t, ",\"type\":");
    put_id(t, rank_of(&s->rank[EXPR], field_id(r, TYPE_REF)));
    literal(t, "}}");
}

static void render(Text *t, const Row *r, const Selection *s, int canonical)
{
    Span all = {r->text, r->end};
    t->len = 0;
    if (r->kind == THM && stub_at(s, r->line)) make_axiom(t, r, s);
    else if (canonical && r->kind == INDUCTIVE) {
        literal(t, "{\"inductive\":{\"types\":");
        rename_span(t, r, s, r->components[0]);
        literal(t, ",\"ctors\":");
        rename_span(t, r, s, r->components[1]);
        literal(t, ",\"recs\":");
        rename_span(t, r, s, r->components[2]);
        literal(t, "}}");
    } else if (canonical && r->kind == MDATA) {
        literal(t, "{\"mdata\":{\"expr\":");
        put_id(t, rank_of(&s->rank[EXPR], field_id(r, EREF)));
        literal(t, ",\"data\":");
        append(t, r->part.lo, (size_t)(r->part.hi-r->part.lo));
        literal(t, "},\"ie\":");
        put_id(t, rank_of(&s->rank[EXPR], r->id));
        literal(t, "}");
    } else rename_span(t, r, s, all);
    literal(t, "\n");
}

#include "cone_replay.h"

static void begin_replay(Replay *w, const Selection *s, int allow_cuts)
{
    if (s->cut > s->keep && !allow_cuts) fail("cut plan requires --allow-cuts");
    if (s->rows >= START || s->rank[EXPR].total >= LIMIT) fail("projection budget exceeded");
    if (!s->rank[DECL].total) fail("no declarations in selection");
    memset(w, 0, sizeof *w);
    w->sel = s;
    w->word = START;
    w->hash = sha_new();
    start_positions(w);
}

static void end_replay(Replay *w, const Counts *c)
{
    finish(w, c);
    free(w->line.buf);
    free(w->pos.gaps);
    free(w->pos.sample);
    free(w->pos.owners);
    free(w->pos.named[0]);
    free(w->pos.named[1]);
}

typedef struct {
    Replay replay;
    FILE *stream;
} Writer;

static void emit_one(void *ctx, const Row *r, const Counts *c)
{
    Writer *w = ctx;
    Replay *v = &w->replay;
    U64 prior = v->cursor;
    visit(v, r, c);
    if (w->stream && (r->space == HEADER || prior != v->cursor))
        write_all(w->stream, v->line.buf, v->line.len);
}

static void emit_archive(char **argv, int canonical, int allow_cuts)
{
    Archive a = archive_open(argv[2], argv[3]);
    Selection s = read_selection(&a, argv[4], lanes_arg(argv[5]));
    Writer w;
    Counts source;
    char hex[65];
    FILE *report = stdout;
    w.stream = NULL;
    begin_replay(&w.replay, &s, allow_cuts);
    w.replay.canonical = canonical;
    if (!strcmp(argv[6], "-")) { w.stream = stdout; report = stderr; }
    else if (strcmp(argv[6], "digest")) w.stream = new_file(argv[6]);
    source = walk(&a, emit_one, &w);
    end_replay(&w.replay, &source);
    if (w.stream && fflush(w.stream)) fail("slice flush failed");
    if (w.stream && w.stream != stdout) close_file(w.stream);
    sha_hex(&w.replay.hash, hex);
    fputc('{', report);
    describe_selection(report, &s);
    fprintf(report, ",\"checked_edges\":%" PRIu64 ",\"stubs\":%" PRIu64 ",\"original_axioms\":%" PRIu64
            ",\"proved_theorems\":%" PRIu64 ",\"bytes\":%" PRIu64
            ",\"sha256\":\"%s\",\"canonical\":%s,\"events\":%" PRIu64 ",\"state\":\"%016" PRIx64 "\"}\n",
            w.replay.links+w.replay.implicit, w.replay.stubs, w.replay.axioms, w.replay.thms,
            w.replay.hash.n, hex, canonical ? "true" : "false",
            source.line+w.replay.links, w.replay.word);
    if (fflush(report)) fail("report write failed");
    selection_free(&s); archive_close(&a);
}

/*
 * Link an independently supplied byte stream to the original archive.
 * The verifier never calls the emitter. It checks every retained literal
 * and every ID edge. It also computes two separate Merkle evaluations of
 * the complete boundary type DAG, with no dense ordinal in the digest.
 */
typedef struct {
    Rank nodes[3];
    Byte *digest[3];
} Merkle;

typedef struct {
    Merkle original, output;
    U32 stubs;
} Types;

static enum Space line_space(const char *p)
{
    if (!strncmp(p, "{\"in\":", 6)) return NAME;
    if (!strncmp(p, "{\"il\":", 6)) return LEVEL;
    if (!strncmp(p, "{\"ie\":", 6) || !strncmp(p, "{\"app\":", 7) ||
        !strncmp(p, "{\"forallE\":", 11) || !strncmp(p, "{\"const\":", 9) ||
        !strncmp(p, "{\"bvar\":", 8) || !strncmp(p, "{\"mdata\":", 9)) return EXPR;
    if (!strncmp(p, "{\"meta\":", 8)) return HEADER;
    return DECL;
}

static void mark_type(Merkle *m, enum Space k, U32 id)
{
    if (k >= DECL || id >= m->nodes[k].size) fail("type reference outside table");
    m->nodes[k].bits[id >> 6] |= LANE(id & 63u);
}

static void type_edges(Merkle *m, const Row *r)
{
    size_t i;
    for (i = 0; i < r->n; ++i) {
        const Ref *x = &r->v[i];
        if (x->role >= NID || (r->space == DECL && x->role != MEMBER &&
            x->role != PARAMETER && x->role != TYPE_REF)) continue;
        mark_type(m, ref_space(x->role), x->id);
    }
}

static void type_frame(Types *t, const Selection *s, U32 next[4], Row *r,
                       char *buf, const Frame *f, const Rank *targets)
{
    char *end = buf + f->raw;
    U64 line = f->before + f->lines;
    while (end != buf) {
        char *p = end-1;
        enum Space k;
        U32 id;
        *p = 0;
        while (p > buf && p[-1] != '\n') --p;
        end = p;
        k = line_space(p);
        if (k != HEADER) {
            if (!next[k]) fail("reverse scan underflow");
            id = --next[k];
            if ((targets || line <= s->cut) &&
                (k == DECL ? (targets ? (selected(targets, id) || !strncmp(p, "{\"axiom\":", 9))
                                      : (stub_at(s, line) && selected(&s->rank[DECL], id) &&
                                         !strncmp(p, "{\"thm\":", 7)))
                           : selected(&t->original.nodes[k], id))) {
                parse_row(r, p, line);
                if (r->space != k || (k < DECL && r->id != id)) bad_row(r, "reverse order");
                if (k == DECL) {
                    if (r->kind == INDUCTIVE) bad_row(r, "signature expects a single declaration");
                    ++t->stubs;
                }
                type_edges(&t->original, r);
            }
        }
        --line;
    }
    if (line != f->before) fail("reverse line count mismatch");
}

static Byte *node_hash(Merkle *m, enum Space k, U32 id)
{
    return m->digest[k] + (size_t)rank_of(&m->nodes[k], id)*32u;
}

static void init_merkle(Merkle *m)
{
    unsigned k;
    for (k = 0; k < 3; ++k) {
        rank_build(&m->nodes[k]);
        m->digest[k] = zeros(m->nodes[k].total, 32);
        if (k != EXPR && selected(&m->nodes[k], 0)) {
            Sha h = sha_new();
            sha_update(&h, k == NAME ? "name:0" : "univ:0", 6);
            sha_digest(&h, node_hash(m, (enum Space)k, 0));
        }
    }
}

static void prepare_types(Types *t, const Archive *a, const Selection *s, const Rank *targets)
{
    size_t j;
    unsigned k;
    Row row;
    U32 next[4];
    memset(&row, 0, sizeof row);
    memset(t, 0, sizeof *t);
    if (!s->cut && !targets) return;
    for (k = 0; k < 4; ++k) next[k] = s->rank[k].size;
    for (k = 0; k < 3; ++k) {
        rank_init(&t->original.nodes[k], s->rank[k].size);
        if (!targets) rank_init(&t->output.nodes[k], s->rank[k].total);
    }
    for (j = a->count; j != 0; ) {
        char *buf = read_frame(a, --j);
        type_frame(t, s, next, &row, buf, &a->f[j], targets);
        free(buf);
        fprintf(stderr, "reverse frame=%zu stubs=%" PRIu32 "\n", j, t->stubs);
    }
    free(row.v);
    if (next[0] != 1 || next[1] != 1 || next[2] || next[3])
        fail("reverse table mismatch");
    if (!targets) {
        for (k = 0; k < 3; ++k) {
            U32 id;
            for (id = 0; id < s->rank[k].size; ++id)
                if (selected(&t->original.nodes[k], id))
                    mark_type(&t->output, (enum Space)k, rank_of(&s->rank[k], id));
        }
        init_merkle(&t->output);
    }
    init_merkle(&t->original);
    fprintf(stderr, "boundary types: names=%" PRIu32 " levels=%" PRIu32
            " expressions=%" PRIu32 "\n", t->original.nodes[0].total,
            t->original.nodes[1].total, t->original.nodes[2].total);
}

static void free_merkle(Merkle *m)
{
    unsigned k;
    for (k = 0; k < 3; ++k) {
        free(m->nodes[k].bits); free(m->nodes[k].base); free(m->digest[k]);
    }
}

/* Domain separation and length prefixes prevent ambiguity between a
 * literal substring and an embedded binary digest. */
static void hash_number(Sha *h, U64 n)
{
    unsigned i;
    Byte b[8];
    for (i = 0; i < 8; ++i) b[i] = (Byte)(n >> (8u*i));
    sha_update(h, b, 8);
}

static void hash_span(Sha *h, const char *start, const char *end)
{
    size_t n = (size_t)(end-start);
    hash_number(h, n);
    sha_update(h, start, n);
}

static void evaluate_node(Merkle *m, const Row *r)
{
    const char *s = r->text;
    Sha h = sha_new();
    size_t i;
    Byte tag[2] = {(Byte)r->space, (Byte)r->kind};
    sha_update(&h, "node1", 5);
    sha_update(&h, tag, 2);
    if (r->kind == MDATA) {
        hash_span(&h, r->part.lo, r->part.hi);
        sha_update(&h, node_hash(m, EXPR, field_id(r, EREF)), 32);
    } else {
        for (i = 0; i < r->n; ++i) {
            const Ref *x = &r->v[i];
            Byte role = (Byte)x->role;
            hash_span(&h, s, x->lo);
            sha_update(&h, &role, 1);
            if (x->role < NID) sha_update(&h, node_hash(m, ref_space(x->role), x->id), 32);
            s = x->hi;
        }
        hash_span(&h, s, r->end);
    }
    sha_digest(&h, node_hash(m, r->space, r->id));
}

static void hex32(const Byte b[32], char out[65])
{
    static const char digits[] = "0123456789abcdef";
    size_t i;
    for (i = 0; i < 32; ++i) {
        out[i*2u] = digits[b[i] >> 4]; out[i*2u+1u] = digits[b[i] & 15u];
    }
    out[64] = 0;
}

static void interface_hash(Merkle *m, const Row *r, char type[65], char sig[65])
{
    Sha h = sha_new();
    size_t i, n = 0;
    Byte *digest = node_hash(m, EXPR, field_id(r, TYPE_REF));
    sha_update(&h, "interface1", 10);
    sha_update(&h, node_hash(m, NAME, r->id), 32);
    for (i = 0; i < r->n; ++i) n += (size_t)(r->v[i].role == PARAMETER);
    hash_number(&h, n);
    for (i = 0; i < r->n; ++i)
        if (r->v[i].role == PARAMETER) sha_update(&h, node_hash(m, NAME, r->v[i].id), 32);
    sha_update(&h, digest, 32);
    hex32(digest, type); sha_hex(&h, sig);
}

static int same_literal(const char *a, const char *end, const char *b, const char *stop)
{
    return (end-a) == (stop-b) && !memcmp(a, b, (size_t)(end-a));
}

static void compare_spans(const Selection *s, const Row *r, Span a, const Row *c, Span b)
{
    size_t i = 0, j = 0;
    while (i < r->n && r->v[i].lo < a.lo) ++i;
    while (j < c->n && c->v[j].lo < b.lo) ++j;
    while (i < r->n && r->v[i].lo < a.hi) {
        const Ref *x = &r->v[i++], *y;
        if (j == c->n || c->v[j].lo >= b.hi) bad_row(c, "omitted reference");
        y = &c->v[j++];
        if (!same_literal(a.lo, x->lo, b.lo, y->lo) || x->role != y->role ||
            rank_of(&s->rank[ref_space(x->role)], x->id) != y->id)
            bad_row(c, "changed field or reference");
        a.lo = x->hi; b.lo = y->hi;
    }
    if ((j < c->n && c->v[j].lo < b.hi) || !same_literal(a.lo, a.hi, b.lo, b.hi))
        bad_row(c, "changed literal or extra reference");
}

static void check_retained(const Selection *s, const Row *r, const Row *c)
{
    if (c->kind != r->kind || c->space != r->space) bad_row(c, "record kind changed");
    if (r->kind == INDUCTIVE) {
        unsigned i;
        for (i = 0; i < 3; ++i) compare_spans(s, r, r->components[i], c, c->components[i]);
    } else if (r->kind == MDATA) {
        if (!same_literal(r->part.lo, r->part.hi, c->part.lo, c->part.hi) ||
            rank_of(&s->rank[EXPR], r->id) != c->id ||
            rank_of(&s->rank[EXPR], field_id(r, EREF)) != field_id(c, EREF))
            bad_row(c, "changed metadata");
    } else {
        Span a = {r->text, r->end}, b = {c->text, c->end};
        compare_spans(s, r, a, c, b);
    }
}

typedef struct {
    FILE *src, *ledger;
    const Selection *s;
    Types types;
    Sha prefix, candidate;
    Counts c;
    Row row;
    Text text;
    char block[65536];
    size_t pos, size;
    U32 prefix_decls, linked, retained;
    Replay replay;
} Link;

/* Split the candidate independently. In particular, a valid prefix followed
 * by an unread line must never be accepted as a matching candidate. */
static const char *next_candidate(Link *l)
{
    l->text.len = 0;
    for (;;) {
        char *p, *nl;
        size_t n;
        if (l->pos == l->size) {
            l->size = fread(l->block, 1, sizeof l->block, l->src);
            l->pos = 0;
            if (!l->size) {
                if (ferror(l->src) || l->text.len) fail("candidate missing final LF");
                return NULL;
            }
            if (memchr(l->block, 0, l->size)) fail("NUL in candidate");
            sha_update(&l->candidate, l->block, l->size);
        }
        p = l->block+l->pos;
        nl = memchr(p, '\n', l->size-l->pos);
        n = nl ? (size_t)(nl-p) : l->size-l->pos;
        l->pos += n + (nl ? 1u : 0u);
        if (nl && !l->text.len) {
            *nl = 0;
            return p;
        }
        if (n+l->text.len > MAX_FRAME) fail("candidate record too long");
        append(&l->text, p, n);
        if (nl) {
            append(&l->text, "", 1);
            return l->text.buf;
        }
    }
}

static void check_axiom(Link *l, const Row *r, const Row *c)
{
    const Selection *s = l->s;
    const char *p;
    char ta[65], tb[65], sa[65], sb[65];
    size_t i;
    unsigned params = 0;
    if (r->kind != THM || c->kind != AXIOM || !stub_at(s, r->line))
        bad_row(c, "invalid boundary kind");
    p = expect(c, c->text, "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[");
    for (i = 0; i < r->n; ++i) {
        if (r->v[i].role == PARAMETER) {
            if (params++) p = expect(c, p, ",");
            if (id32(c, &p) != rank_of(&s->rank[NAME], r->v[i].id))
                bad_row(c, "universe parameters changed");
        }
    }
    p = expect(c, p, "],\"name\":");
    if (id32(c, &p) != rank_of(&s->rank[NAME], r->id)) bad_row(c, "axiom renamed");
    p = expect(c, p, ",\"type\":");
    if (id32(c, &p) != rank_of(&s->rank[EXPR], field_id(r, TYPE_REF)) ||
        strcmp(p, "}}")) bad_row(c, "axiom type or fields changed");
    interface_hash(&l->types.original, r, ta, sa);
    interface_hash(&l->types.output, c, tb, sb);
    if (!guarded((U64)(r->kind == THM && c->kind == AXIOM && r->line > s->keep &&
                       !strcmp(ta, tb) && !strcmp(sa, sb)), r->line,
                 (U64)s->cut+1u, (U64)s->cut+2u))
        bad_row(c, "interface digest or cut mismatch");
    fprintf(l->ledger, "%" PRIu64 "\t%" PRIu64 "\t%" PRIu32 "\t%" PRIu32
            "\t%u\t%" PRIu32 "\t%" PRIu32 "\t%s\t%s\t%s\t%s\n",
            r->line, c->line, r->id, c->id, params, field_id(r, TYPE_REF),
            field_id(c, TYPE_REF), ta, tb, sa, sb);
    ++l->linked;
}

static void join_one(void *ctx, const Row *r, const Counts *counts)
{
    Link *l = ctx;
    const char *p;
    Row *c = &l->row;
    if (r->line <= l->s->cut) {
        sha_update(&l->prefix, r->text, (size_t)(r->end-r->text));
        sha_update(&l->prefix, "\n", 1);
        l->prefix_decls = counts->used[DECL];
    }
    if (r->space != HEADER) {
        U64 prior = l->replay.cursor;
        replay_row(&l->replay, r, counts);
        if (prior == l->replay.cursor) return;
    }
    p = next_candidate(l);
    if (!p) bad_row(r, "candidate truncated");
    parse_row(c, p, l->c.line+1u);
    count_row(&l->c, c);
    if (r->kind == THM && stub_at(l->s, r->line)) check_axiom(l, r, c);
    else {
        check_retained(l->s, r, c);
        if (r->space == DECL) ++l->retained;
        if (r->space < DECL && r->line <= l->s->cut &&
            selected(&l->types.original.nodes[r->space], r->id)) {
            evaluate_node(&l->types.original, r);
            evaluate_node(&l->types.output, c);
            if (memcmp(node_hash(&l->types.original, r->space, r->id),
                       node_hash(&l->types.output, c->space, c->id), 32))
                bad_row(c, "type DAG node differs");
        }
    }
}

static void link_archive(char **argv, int allow_cuts)
{
    Archive a = archive_open(argv[2], argv[3]);
    Selection s = read_selection(&a, argv[4], lanes_arg(argv[5]));
    Link l;
    Counts original;
    char prefix[65], candidate[65];
    unsigned k;
    memset(&l, 0, sizeof l);
    begin_replay(&l.replay, &s, allow_cuts);
    l.s = &s; l.prefix = sha_new(); l.candidate = sha_new(); l.c = initial_counts();
    l.src = !strcmp(argv[6], "-") ? stdin : open_file(argv[6], "rb");
    l.ledger = new_file(argv[7]);
    fputs("source_line\toutput_line\tsource_name\toutput_name\tparams\tsource_type\toutput_type"
          "\tsource_type_sha256\toutput_type_sha256\tsource_sig_sha256\toutput_sig_sha256\n", l.ledger);
    prepare_types(&l.types, &a, &s, NULL);
    original = walk(&a, join_one, &l);
    end_replay(&l.replay, &original);
    if (next_candidate(&l) || l.linked != l.types.stubs) fail("extra rows or missing stubs");
    for (k = 0; k < 4; ++k)
        if (l.c.used[k] != s.rank[k].total) fail("candidate table length mismatch");
    close_file(l.src); close_file(l.ledger);
    sha_hex(&l.prefix, prefix); sha_hex(&l.candidate, candidate);
    putchar('{'); describe_selection(stdout, &s);
    printf(",\"prefix_sha256\":\"%s\",\"prefix_bytes\":%" PRIu64
           ",\"prefix_decls\":%" PRIu32 ",\"bytes\":%" PRIu64
           ",\"sha256\":\"%s\",\"linked\":%" PRIu32 ",\"retained\":%" PRIu32
           ",\"type_exprs\":%" PRIu32 ",\"match\":true}\n",
           prefix, l.prefix.n, l.prefix_decls, l.candidate.n, candidate, l.linked,
           l.retained, l.types.original.nodes[EXPR].total);
    free(l.row.v); free(l.text.buf);
    free_merkle(&l.types.output); free_merkle(&l.types.original);
    selection_free(&s); archive_close(&a);
}

/* A statement inventory is computed from the actual declaration rows.
 * The root table is used only as a list of positions, and names are
 * reconstructed independently. Include every original axiom automatically. */
typedef struct {
    U32 parent;
    char *text;
} NamePart;

typedef struct {
    Types types;
    Rank targets;
    NamePart *names;
    FILE *out;
    U32 count, axioms, thms, other;
} Inventory;

static void load_targets(Rank *d, const Selection *s, const char *path)
{
    FILE *f = open_file(path, "rb");
    char buf[8192];
    rank_init(d, s->rank[DECL].size);
    while (fgets(buf, sizeof buf, f)) {
        const char *p;
        U64 id;
        if (!strchr(buf, '\n') || strspn(buf, "0123456789abcdef") != 16u ||
            buf[16] != '\t') fail("invalid root table");
        p = buf + 17;
        (void)decimal(&p);
        if (*p++ != '\t') fail("invalid root ordinal");
        id = decimal(&p);
        if (*p != '\t' || id >= d->size) fail("root ordinal out of range");
        if (selected(&s->rank[DECL], (U32)id)) set_range(d, (U32)id, (U32)id+1u);
    }
    close_file(f);
    rank_build(d);
    if (!d->total) fail("empty statement list");
}

static void inventory_name(Inventory *inv, U32 id, unsigned depth)
{
    const Rank *r = &inv->types.original.nodes[NAME];
    const NamePart *p = &inv->names[rank_of(r, id)];
    if (!id || !p->text || depth >= 256u) fail("unresolved or deep name");
    if (p->parent) {
        inventory_name(inv, p->parent, depth+1u);
        fputc('.', inv->out);
    }
    fputs(p->text, inv->out);
}

static void inventory_one(void *ctx, const Row *r, const Counts *c)
{
    Inventory *inv = ctx;
    Merkle *m = &inv->types.original;
    if (r->space < DECL && selected(&m->nodes[r->space], r->id)) {
        evaluate_node(m, r);
        if (r->space == NAME) {
            NamePart *p = &inv->names[rank_of(&m->nodes[NAME], r->id)];
            size_t n = (size_t)(r->part.hi-r->part.lo);
            p->parent = field_id(r, NREF);
            p->text = resize(NULL, n+1u, 1);
            memmove(p->text, r->part.lo, n); p->text[n] = 0;
        }
    } else if (r->space == DECL &&
               (r->kind == AXIOM || selected(&inv->targets, c->used[DECL]-1u))) {
        char type[65], sig[65];
        const char *kind;
        if (r->kind == THM) { kind = "thm"; ++inv->thms; }
        else if (r->kind == AXIOM) { kind = "axiom"; ++inv->axioms; }
        else { kind = "other"; ++inv->other; }
        interface_hash(m, r, type, sig);
        inventory_name(inv, r->id, 0);
        fprintf(inv->out, "\t%s\t%s\t%s\t%" PRIu32 "\t%" PRIu64 "\n",
                type, sig, kind, r->id, r->line);
        ++inv->count;
    }
}

static void inventory_archive(char **argv)
{
    Archive a = archive_open(argv[2], argv[3]);
    Selection s = read_selection(&a, argv[4], lanes_arg(argv[5]));
    Inventory inv;
    U32 n, j;
    memset(&inv, 0, sizeof inv);
    load_targets(&inv.targets, &s, argv[6]);
    prepare_types(&inv.types, &a, &s, &inv.targets);
    n = inv.types.original.nodes[NAME].total;
    inv.names = zeros(n, sizeof *inv.names);
    inv.out = new_file(argv[7]);
    (void)walk(&a, inventory_one, &inv);
    close_file(inv.out);
    if (inv.count != inv.types.stubs) fail("incomplete signature coverage");
    printf("{\"source_sha256\":\"%s\",\"selected_roots\":%" PRIu32
           ",\"theorems\":%" PRIu32 ",\"axioms\":%" PRIu32 ",\"other\":%" PRIu32
           ",\"type_exprs\":%" PRIu32 "}\n", s.source, inv.targets.total,
           inv.thms, inv.axioms, inv.other, inv.types.original.nodes[EXPR].total);
    for (j = 0; j < n; ++j) free(inv.names[j].text);
    free(inv.names); free(inv.targets.bits); free(inv.targets.base);
    free_merkle(&inv.types.original); selection_free(&s); archive_close(&a);
}

static void usage(void)
{
    fprintf(stderr,
        "Usage: ndjson_zst_slicer COMMAND ...\n"
        "  signatures DATA INDEX PLAN LANES ROOTS TSV\n"
        "  link DATA INDEX PLAN LANES CANDIDATE|- LEDGER [--allow-cuts]\n"
        "  size DATA INDEX PLAN LANES\n"
        "  emit DATA INDEX PLAN LANES FILE|-|digest [preserve] [--allow-cuts]\n"
        "  plan DATA INDEX REQUEST PLAN ROOTS HISTOGRAM [MEMBERS]\n"
        "  locate DATA INDEX last_line\n"
        "  scan DATA INDEX\n"
        "  digest INPUT\n"
        "  index PLAINTEXT INDEX [MiB]\n"
        "  pack[-raw] INPUT OUTPUT.zst INDEX [MiB [level [workers [pin [budget_bytes]]]]]\n"
        "  verify DATA INDEX [pin]\n"
        "  extract DATA INDEX first_line last_line > RANGE\n");
    exit(EXIT_FAILURE);
}

int main(int argc, char **argv)
{
    int allow_cuts = 0;
    if (argc < 2) usage();
    if ((!strcmp(argv[1], "link") && argc == 9) ||
        (!strcmp(argv[1], "emit") && argc >= 8)) {
        if (!strcmp(argv[argc-1], "--allow-cuts")) { allow_cuts = 1; --argc; }
    }
    if (!strcmp(argv[1], "digest") && argc == 3) digest_file(argv[2]);
    else if (!strcmp(argv[1], "scan") && argc == 4) scan_archive(argv[2], argv[3]);
    else if (!strcmp(argv[1], "plan") && (argc == 8 || argc == 9)) plan_archive(argv);
    else if (!strcmp(argv[1], "locate") && argc == 5)
        locate_row(argv[2], argv[3], arg_number(argv[4],1,UINT64_MAX));
    else if (!strcmp(argv[1], "size") && argc == 6) show_selection(argv);
    else if (!strcmp(argv[1], "link") && argc == 8) link_archive(argv, allow_cuts);
    else if (!strcmp(argv[1], "signatures") && argc == 8) inventory_archive(argv);
    else if (!strcmp(argv[1], "emit") && (argc == 7 ||
             (argc == 8 && !strcmp(argv[7], "preserve")))) emit_archive(argv, argc == 7, allow_cuts);
    else if (!strcmp(argv[1], "index") || !strcmp(argv[1], "pack") ||
             !strcmp(argv[1], "pack-raw")) make_index(argc, argv);
    else if (!strcmp(argv[1], "verify") && (argc == 4 || argc == 5))
        verify_archive(argv[2], argv[3], argc == 5 ? argv[4] : NULL);
    else if (!strcmp(argv[1], "extract") && argc == 6)
        extract_rows(argv[2], argv[3], arg_number(argv[4],1,UINT64_MAX),
                     arg_number(argv[5],1,UINT64_MAX));
    else usage();
    return fflush(stdout) == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
