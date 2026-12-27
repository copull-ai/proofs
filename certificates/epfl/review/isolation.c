/*
 * SPDX-License-Identifier: MIT
 * Natsuki Yamaguchi, Copull
 * https://copull.ai
 * https://github.com/copull-ai/proofs
 */
#include <stdio.h>
#include <string.h>

static unsigned faces(unsigned *masks, unsigned dim)
{
    unsigned i, j, k, n = 0;
    for (i = 0; i < 6; ++i)
        for (j = i+1; j < 6; ++j) {
            unsigned mask = (1u << i) | (1u << j);
            if (dim == 2) masks[n++] = mask;
            else for (k = j+1; k < 6; ++k) masks[n++] = mask | (1u << k);
        }
    return n;
}

static void face(FILE *out, unsigned v, unsigned x, unsigned mask)
{
    unsigned s;
    for (s = mask; s; s = (s-1u) & mask) {
        unsigned y = x ^ s;
        (void)fprintf(out,"-%u %u %u 0\n-%u -%u -%u 0\n",v,x+1u,y+1u,v,x+1u,y+1u);
    }
}

static void generate(FILE *out, unsigned dim)
{
    unsigned masks[20];
    unsigned n = faces(masks,dim), count = 64u;
    unsigned x, v = 64;
    (void)fprintf(out,"p cnf %u %u\n",64u + n*count,64u + 2u*((1u << dim)-1u)*n*count);
    for (x = 0; x < 64; ++x) {
        unsigned i;
        for (i = 0; i < n; ++i) face(out,v+i+1u,x,masks[i]);
        for (i = 0; i < n; ++i) (void)fprintf(out,"%u ",v+i+1u);
        (void)fputs("0\n",out);
        v += n;
    }
}

int main(int argc, char **argv)
{
    FILE *f;
    if (argc != 3 || (strcmp(argv[1],"n8") && strcmp(argv[1],"n7")))
        return 2;
    f = fopen(argv[2],"wb");
    if (!f) return 2;
    generate(f,!strcmp(argv[1],"n7") ? 2u : 3u);
    return ferror(f) || fclose(f) ? 1 : 0;
}
