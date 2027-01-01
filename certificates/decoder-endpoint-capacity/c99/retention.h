/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi
 * https://copull.ai  https://github.com/copull-ai/proofs
 *
 * Exact retention quotes. Slack and mean are in units of 2^-30.
 * The word predicate comes from the independently checked Lean module.
 */
#ifndef DECODER_ENDPOINT_RETENTION_H
#define DECODER_ENDPOINT_RETENTION_H

#include <stdint.h>

#define SCALE_UNIT UINT64_C(1073741824)

uint64_t l_EndpointCapacity_screen(uint64_t c,uint64_t t,uint64_t u,uint64_t r);

typedef struct {
    uint64_t witness;
    uint64_t value;
    int high;
} Quotation;

/* Largest t with t*t <= c*b. Precondition 0 <= c <= b <= 2^30. */
static uint64_t floor_contact(uint64_t b,uint64_t c) {
    uint64_t lo=0,hi=b+1;
    while (lo+1<hi) {
        uint64_t mid=lo+(hi-lo)/2u;
        if (mid*mid<=b*c) lo=mid;
        else hi=mid;
    }
    return lo;
}

/* Return floor(b times the retention). The low side uses
 * b*(denominator-u) rather than a rounded subtraction. */
static Quotation offer(uint64_t b,uint64_t c,uint64_t u) {
    uint64_t t=floor_contact(b,c);
    Quotation out;
    out.high=u>c+t;
    if (out.high) {
        uint64_t v=u-c;
        out.witness=v;
        out.value=v>UINT64_MAX-b ? 0 : b*b/(b+v);
    } else {
        uint64_t d=b+c+t+t;
        out.witness=t;
        out.value=b*(d-u)/d;
    }
    return out;
}

/* For an in-range quote, certify both acceptance and maximality.
 * Above the scale even an extra single unit is out of range. */
static int certifies(uint64_t c,uint64_t u,Quotation a) {
    const uint64_t q=SCALE_UNIT;
    uint64_t first=l_EndpointCapacity_screen(c,a.witness,u,a.value);
    uint64_t next=l_EndpointCapacity_screen(c,a.witness,u,a.value+1u);
    if (a.witness>UINT32_MAX)
        return a.high && first==2 && next==2;
    return a.value<=q && first==1 && next==(a.value==q ? 2u : 0u);
}
#endif
