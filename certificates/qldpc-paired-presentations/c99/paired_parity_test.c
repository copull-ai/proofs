/* SPDX-License-Identifier: LicenseRef-NatsukiYamaguchi-Academic-NC-1.0
 * Copull, Natsuki Yamaguchi, https://copull.ai
 * https://github.com/copull-ai/proofs
 * Exercise all binary cases and several boundary values of the word functions.
 */
#include <stdint.h>
#include <stdio.h>
uint8_t l_QldpcCongruentProof_active(uint64_t);
uint64_t l_QldpcCongruentProof_encode(uint8_t);
uint64_t l_QldpcCongruentProof_pulse(uint64_t, uint64_t, uint64_t);
uint64_t l_QldpcCongruentProof_crossed(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

static unsigned bit(uint64_t a)
{
    return a ? 1u : 0u;
}

int main(void)
{
    const uint64_t values[] = {0, 1, 2, UINT32_MAX, UINT64_C(1)<<32,
        UINT64_C(1)<<63, UINT64_MAX-1u, UINT64_MAX};
    const unsigned size = (unsigned)(sizeof(values)/sizeof(values[0]));
    unsigned tested=0;
    for (unsigned i=0; i<size; i++) {
        uint64_t s=values[i];
        if (l_QldpcCongruentProof_active(s) != bit(s)) return 1;
        if (l_QldpcCongruentProof_encode((uint8_t)bit(s)) != bit(s)) return 2;
        for (unsigned a=0; a<size; a++) for (unsigned b=0; b<size; b++) {
            uint64_t x=values[a], z=values[b];
            if (l_QldpcCongruentProof_pulse(s,x,z) != (bit(s) ^ (bit(x)&bit(z)))) return 3;
            for (unsigned c=0; c<size; c++) for (unsigned d=0; d<size; d++) {
                uint64_t u=values[c], v=values[d];
                unsigned expected=bit(s) ^ (bit(x)&bit(v)) ^ (bit(z)&bit(u));
                if (l_QldpcCongruentProof_crossed(s,x,z,u,v) != expected) return 4;
                ++tested;
            }
        }
    }
    printf("scalar parity tests passed %u\n",tested);
    return 0;
}
