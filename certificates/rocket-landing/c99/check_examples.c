/* SPDX-License-Identifier: MIT
 * Copyright (c) 2026 Natsuki Yamaguchi (Copull)
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Read the eleven fixed JSON files from the current directory. The reader
 * accepts the published field order, integer syntax and literal strings.
 */
#include "gfold_abort_gate.h"
#include "gfold_record_vote.h"
#include "test_gfold_reference.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *name;
    int affine;
    uint32_t constant, reason;
} Claim;

typedef struct {
    const char *file;
    Claim rows[6];
} Document;

static const Document documents[] = {
    {"active.json",     {{"active_throttle", 0, 0, 0}}},
    {"binding.json",    {{"binding_upper", 0, 0, 0}}},
    {"cases.json",      {{"reference", 0, 0, 0},
                         {"lateral_1", 0, 0, 0},
                         {"insufficient_burn", 0, GFOLD_SIGMA_RANGE, GFOLD_ABORT_MIN_BURN}}},
    {"edge.json",       {{"plus_6_006", 1, GFOLD_GAP, 0}, {"minus_6_006", 1, GFOLD_GAP, 0}}},
    {"exact.json",      {{"exact_constant", 0, 0, 0}, {"exact_affine", 0, 0, 0}}},
    {"gust.json",       {{"lateral_200", 0, GFOLD_SIGMA_RANGE, GFOLD_ABORT_TILT}}},
    {"moment.json",     {{"plus_6", 1, GFOLD_GAP, 0}, {"minus_6", 1, GFOLD_GAP, 0},
                         {"plus_6_005", 1, GFOLD_GAP, 0}, {"minus_6_005", 1, GFOLD_GAP, 0}}},
    {"ray.json",        {{"ray_jump", 0, 0, 0}}},
    {"symmetric.json",  {{"plus_4", 1, 0, 0}, {"minus_4", 1, 0, 0},
                         {"plus_5", 1, GFOLD_GAP, 0}, {"minus_5", 1, GFOLD_GAP, 0},
                         {"plus_5_8", 1, GFOLD_GAP, 0}, {"minus_5_8", 1, GFOLD_GAP, 0}}},
    {"transverse.json", {{"transverse_plus", 0, 0, 0}, {"transverse_minus", 0, 0, 0}}},
    {"variable.json",   {{"time_dependent", 0, 0, 0}}}
};

typedef struct {
    GFoldProblem p;
    GFoldAffinePacket packet;
    GFoldAbortCertificate report;
    int64_t fuel, dual, gap, dual31, gap31;
} Example;

typedef struct {
    char text[16384];
    const char *at;
} Reader;

typedef struct {
    unsigned base, affine, reports, changes, gaps;
} Counts;

static const char *file_name = "examples";
static const char *case_name = "header";

static void require(int ok, const char *reason)
{
    if (!ok) {
        fprintf(stderr, "%s (%s) rejected at %s\n", file_name, case_name, reason);
        exit(EXIT_FAILURE);
    }
}

static void read_document(Reader *r)
{
    FILE *f = fopen(file_name, "rb");
    size_t n;
    require(f != NULL, "open");
    n = fread(r->text, 1, sizeof r->text, f);
    require(!ferror(f) && n > 0 && n < sizeof r->text && feof(f), "file size or read");
    require(fclose(f) == 0, "close");
    require(memchr(r->text, 0, n) == NULL, "embedded null");
    r->text[n] = 0;
    r->at = r->text;
}

static void spaces(Reader *r)
{
    r->at += strspn(r->at, " \t\r\n");
}

static void token(Reader *r, const char *expected)
{
    size_t n = strlen(expected);
    spaces(r);
    require(strncmp(r->at, expected, n) == 0, "JSON syntax or field order");
    r->at += n;
}

static void label(Reader *r, const char *name)
{
    size_t n = strlen(name);
    token(r, "\"");
    require(strncmp(r->at, name, n) == 0 && r->at[n] == '"', "string literal");
    r->at += n + 1;
}

static void field(Reader *r, const char *name)
{
    token(r, ",");
    label(r, name);
    token(r, ":");
}

static int digit(char ch)
{
    return ch >= '0' && ch <= '9';
}

static int64_t integer(Reader *r)
{
    int negative;
    uint64_t magnitude = 0, limit;
    spaces(r);
    negative = *r->at == '-';
    if (negative) ++r->at;
    require(digit(*r->at), "integer");
    if (*r->at == '0') {
        require(!negative && !digit(r->at[1]), "integer zero");
        ++r->at;
        return 0;
    }
    limit = (uint64_t)INT64_MAX + (negative ? 1u : 0u);
    while (digit(*r->at)) {
        uint64_t value = (uint64_t)(*r->at - '0');
        require(magnitude <= (limit - value) / 10u, "integer range");
        magnitude = magnitude * 10u + value;
        ++r->at;
    }
    if (magnitude > (uint64_t)INT64_MAX) return INT64_MIN;
    return negative ? -(int64_t)magnitude : (int64_t)magnitude;
}

static int64_t number(Reader *r, const char *name)
{
    field(r, name);
    return integer(r);
}

static void vector(Reader *r, int64_t *v, int n)
{
    int i;
    token(r, "[");
    for (i = 0; i < n; ++i) {
        if (i) token(r, ",");
        v[i] = integer(r);
    }
    token(r, "]");
}

static void header(Reader *r)
{
    int64_t dt[2];
    token(r, "{");
    label(r, "SPDX-License-Identifier");
    token(r, ":");
    label(r, "MIT");
    field(r, "copyright");
    label(r, "Copyright (c) 2026 Natsuki Yamaguchi (Copull)");
    require(number(r, "N") == GFOLD_N, "interval count");
    require(number(r, "S") == GFOLD_S && number(r, "Z") == GFOLD_Z, "scales");
    field(r, "dt");
    vector(r, dt, 2);
    require(dt[0] == 5 && dt[1] == 4, "time step");
    field(r, "cases");
    token(r, "[");
}

static void problem(Reader *r, GFoldProblem *p)
{
    field(r, "problem");
    token(r, "{");
    label(r, "r0");
    token(r, ":");
    vector(r, p->r0, 3);
    field(r, "v0");
    vector(r, p->v0, 3);
    p->z0 = number(r, "z0");
    p->z_dry = number(r, "z_dry");
    p->g0 = number(r, "g0");
    p->amin = number(r, "amin");
    p->amax = number(r, "amax");
    p->p_gs = number(r, "p_gs");
    p->q_gs = number(r, "q_gs");
    p->p_tilt = number(r, "p_tilt");
    p->q_tilt = number(r, "q_tilt");
    token(r, "}");
}

static void packet(Reader *r, GFoldCertificate *c)
{
    int k;
    field(r, "packet");
    token(r, "{");
    label(r, "d");
    token(r, ":");
    vector(r, c->d, 3);
    field(r, "u");
    token(r, "[");
    for (k = 0; k < GFOLD_N; ++k) {
        if (k) token(r, ",");
        vector(r, c->u[k], 3);
    }
    token(r, "]");
    field(r, "sigma");
    vector(r, c->sigma, GFOLD_N);
    token(r, "}");
}

static void read_case(Reader *r, const Claim *claim, Example *e)
{
    token(r, "{");
    label(r, "case");
    token(r, ":");
    label(r, claim->name);
    problem(r, &e->p);
    if (claim->affine) {
        require(number(r, "constant_gate") == claim->constant, "constant status");
        require(number(r, "affine_gate") == GFOLD_OK, "affine status");
    } else {
        require(number(r, "gate") == claim->constant, "gate status");
        if (claim->reason) {
            field(r, "report");
            token(r, "{");
            label(r, "reason");
            token(r, ":");
            require(integer(r) == claim->reason, "report reason");
            e->report.reason = claim->reason;
            e->report.witness = number(r, "witness");
            e->report.bound = number(r, "bound");
            token(r, "}");
        }
        field(r, "packet_valid");
        token(r, claim->reason ? "false" : "true");
    }
    packet(r, &e->packet.base);
    if (claim->affine) {
        field(r, "direction");
        token(r, "{");
        label(r, "left");
        token(r, ":");
        vector(r, e->packet.direction.left, 3);
        field(r, "right");
        vector(r, e->packet.direction.right, 3);
        token(r, "}");
    }
    e->fuel = number(r, "fuel_sum");
    e->dual = number(r, "dual_scaled");
    e->gap = number(r, "gap_scaled");
    if (claim->affine) {
        e->dual31 = number(r, "dual_scaled31");
        e->gap31 = number(r, "gap_scaled31");
    }
    token(r, "}");
}

/* Only called after all control, endpoint and problem bounds have passed.
 * The direct sum has magnitude at most 32*3*31*S*GFOLD_MAX_CONTROL.
 * Independently evaluate the same affine expression at the endpoints. */
static int64_t endpoint(const GFoldProblem *p, const GFoldAffineDirection *d)
{
    int64_t twice = 0;
    int i;
    for (i = 0; i < 3; ++i) {
        int64_t a = d->left[i], b = d->right[i];
        int64_t u = (i == 2 ? 32*p->g0 : 0) - p->v0[i]/5;
        int64_t m = (p->r0[i] + 160*p->v0[i])/25;
        require(p->v0[i]%5 == 0 && (p->r0[i] + 160*p->v0[i])%25 == 0, "endpoints");
        require(u >= -GFOLD_MAX_BURN && u <= GFOLD_MAX_BURN, "impulse");
        require(m >= -31*GFOLD_MAX_BURN && m <= 31*GFOLD_MAX_BURN, "first moment");
        twice += 31*(a+b)*u + (b-a)*m;
    }
    require(twice%2 == 0, "affine parity");
    return twice/2;
}

static void quantities(const Claim *claim, const Example *e)
{
    const GFoldCertificate *c = &e->packet.base;
    const GFoldAffineDirection *d = &e->packet.direction;
    int64_t fuel = 0, dual = 0, affine = 0, gap;
    int i, k;
    for (k = 0; k < GFOLD_N; ++k) {
        fuel += c->sigma[k];
        for (i = 0; i < 3; ++i) {
            dual += c->d[i] * c->u[k][i];
            if (claim->affine)
                affine += ((31-k)*d->left[i] + k*d->right[i]) * c->u[k][i];
        }
    }
    gap = GFOLD_S*fuel - dual;
    require(e->fuel == fuel && e->dual == dual && e->gap == gap, "base totals");
    require(dual > 0 && gap >= 0, "base signs");
    require((gap <= (dual-1)/10000) == (claim->constant == GFOLD_OK), "strict gap");
    if (claim->affine) {
        gap = 31*GFOLD_S*fuel - affine;
        require(affine == endpoint(&e->p, d), "endpoint comparison");
        require(e->dual31 == affine && e->gap31 == gap, "affine totals");
        require(affine > 0 && gap >= 0 && gap <= (affine-1)/10000, "strict affine gap");
    }
}

static void report(const Example *e)
{
    const GFoldCertificate *c = &e->packet.base;
    int i, k;
    require(gfold_abort_gate(&e->p, &e->report) == GFOLD_ABORT_GATE_OK, "inequality");
    require(e->fuel == 0 && e->dual == 0 && e->gap == 0, "empty totals");
    for (i = 0; i < 3; ++i) require(c->d[i] == 0, "empty direction");
    for (k = 0; k < GFOLD_N; ++k) {
        require(c->sigma[k] == 0, "empty slack");
        for (i = 0; i < 3; ++i) require(c->u[k][i] == 0, "empty control");
    }
}

/* The prefix must match the common problem. Two matching records still
 * undergo the continuous check. A one-bit change destroys the only pair. */
static void vote(const Claim *claim, const Example *e)
{
    uint8_t bytes[GFOLD_AFFINE_RECORD_BYTES], twin[GFOLD_AFFINE_RECORD_BYTES];
    size_t n = claim->affine ? GFOLD_AFFINE_RECORD_BYTES : GFOLD_RECORD_BYTES;
    GFoldRecord records[3] = {{bytes, n}, {twin, n}, {NULL, 0}};
    uint32_t (*check)(const GFoldProblem *, const GFoldRecord *, uint32_t *) =
        claim->affine ? gfold_vote_affine_records_continuous : gfold_vote_records_continuous;
    uint32_t expected = claim->affine ? GFOLD_OK : claim->constant;
    uint32_t lane = 2;
    uint32_t code = claim->affine
        ? gfold_encode_affine_record(bytes, n, &e->p, &e->packet)
        : gfold_encode_record(bytes, n, &e->p, &e->packet.base);
    require(code == GFOLD_BYTES_OK, "encode");
    memcpy(twin, bytes, n);
    require(check(&e->p, records, &lane) == expected, "matching records");
    require(lane == (expected == GFOLD_OK ? 0u : GFOLD_NO_LANE), "chosen record");
    twin[n-1] ^= 1u;
    require(check(&e->p, records, &lane) == GFOLD_NO_MAJORITY, "different records");
    require(lane == GFOLD_NO_LANE, "missing majority");
}

static void perturb(const Example *e, Counts *counts)
{
    GFoldCertificate changed = e->packet.base;
    int k;
    for (k = 0; k < GFOLD_N; ++k) {
        int64_t value = changed.sigma[k];
        require(value > 1 && value < GFOLD_MAX_CONTROL, "test slack range");
        changed.sigma[k] = value - 1;
        require(gfold_flight_gate(&e->p, &changed) == GFOLD_CONE, "decreased slack");
        changed.sigma[k] = value + 1;
        require(gfold_flight_gate(&e->p, &changed) == GFOLD_SLACK, "increased slack");
        changed.sigma[k] = value;
        counts->changes += 2;
    }
}

static void check_case(const Claim *claim, const Example *e, Counts *counts)
{
    const GFoldProblem *p = &e->p;
    const GFoldCertificate *c = &e->packet.base;
    const GFoldAffineDirection *d = &e->packet.direction;
    require(gfold_flight_gate(p, c) == claim->constant, "discrete gate");
    require(gfold_flight_gate_continuous(p, c) == claim->constant, "interval gate");
    reference_check(p, c, claim->constant);
    if (claim->affine) {
        require(gfold_flight_gate_affine(p, c, d) == GFOLD_OK, "affine gate");
        require(gfold_flight_gate_affine_continuous(p, c, d) == GFOLD_OK, "affine interval");
        ++counts->affine;
        if (claim->constant == GFOLD_GAP) ++counts->gaps;
    }
    if (claim->reason) {
        report(e);
        ++counts->reports;
    } else {
        quantities(claim, e);
        perturb(e, counts);
        if (!claim->affine) ++counts->base;
    }
    vote(claim, e);
    printf("%s %s constant=%" PRIu32 " affine=%s inequality=%" PRIu32 "\n",
           file_name, case_name, claim->constant, claim->affine ? "0" : "-", claim->reason);
}

static void check_file(const Document *doc, Counts *counts)
{
    Reader r;
    size_t i;
    file_name = doc->file;
    case_name = "header";
    read_document(&r);
    header(&r);
    for (i = 0; i < sizeof doc->rows / sizeof doc->rows[0]; ++i) {
        const Claim *claim = &doc->rows[i];
        Example e = {0};
        if (!claim->name) break;
        case_name = claim->name;
        if (i) token(&r, ",");
        read_case(&r, claim, &e);
        check_case(claim, &e, counts);
    }
    token(&r, "]");
    token(&r, "}");
    spaces(&r);
    require(!*r.at, "trailing data");
}

int main(void)
{
    Counts counts = {0};
    size_t i;
    for (i = 0; i < sizeof documents / sizeof documents[0]; ++i)
        check_file(&documents[i], &counts);
    require(i == 11 && counts.base == 10 && counts.affine == 12 && counts.gaps == 10 &&
            counts.reports == 2 && counts.changes == 1408, "coverage");
    printf("%zu files, %u base packets, %u affine packets, %u inequality reports, "
           "%u rejected slack changes\n", i, counts.base, counts.affine, counts.reports,
           counts.changes);
    return EXIT_SUCCESS;
}
