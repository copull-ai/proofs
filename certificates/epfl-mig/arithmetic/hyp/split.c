/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
#include "arithmetic.h"
#include <stdlib.h>
#include <string.h>

static unsigned occupied[LIMIT], local[LIMIT];
static unsigned project(unsigned x)
{
    require(x<2u*LIMIT && (x<2u || local[x/2u]),"unbound frontier literal");
    return local[x/2u]^(x&1u);
}
static void extract(const Audit *a,Piece *g,FILE *f,unsigned ni,unsigned no,
                    unsigned count,const unsigned *pin,const unsigned *pout)
{
    unsigned i,k,prev=256;
    memset(g,0,sizeof *g);
    memset(local,0,sizeof local);
    g->ni=ni; g->no=no; g->limit=ni+1u+count;
    require(g->limit<=CAP && no<=256,"partition capacity");
    for(i=0;i<ni;++i){
        unsigned x=pin[i], v=x/2u;
        require(v && v<LIMIT && !local[v] && (v<=256 || occupied[v]),"cut pin");
        local[v]=2u*(i+1u)+(x&1u);
        if(ni==128){
            Mask *mask=&g->support[i+1u];
            if(i<64)mask->lo=UINT64_C(1)<<i;
            else mask->hi=UINT64_C(1)<<(i-64u);
        }
    }
    for(k=ni+1u;k<g->limit;++k){
        unsigned v=number(f);
        const Gate *wire;
        Gate *node=&g->gate[k];
        require(v>prev && v<LIMIT && !occupied[v] && !local[v],"partition order");
        wire=&a->gate[v];
        node->a=project(wire->a);
        node->b=project(wire->b);
        require(node->a>=2 && node->b>=2,"constant AND input");
        for(i=0;i<2;++i){
            unsigned u=(i?node->b:node->a)/2u;
            g->support[k].lo|=g->support[u].lo;
            g->support[k].hi|=g->support[u].hi;
        }
        local[v]=2u*k;
        occupied[v]=1;
        prev=v;
    }
    for(i=0;i<no;++i)g->output[i]=project(pout[i]);
}

static void labels(FILE *f,char kind,unsigned n)
{
    unsigned i;
    for(i=0;i<n;++i){
        fprintf(f,"%c%u",kind,i);
        if(i+1u==n)fputc('\n',f);
        else if(i%12u==11u){fputc(' ',f);fputc(92,f);fputc('\n',f);}
        else fputc(' ',f);
    }
}
static void wire(FILE *f,unsigned i)
{
    require(i>0,"nonterminal expected");
    if(i<=256)fprintf(f,"x%u",i-1u);
    else fprintf(f,"n%u",i);
}
static void parity_boundary(const Piece *g)
{
    unsigned i,k,seen=0;
    for(i=257;i<g->limit;++i){
        Gate t=g->gate[i];
        if(t.a<6 || t.b<6){
            require((t.a==3 && t.b==5)||(t.a==5 && t.b==3),"low pair must enter NOR");
            ++seen;
        }
    }
    require(seen==1,"unique use of low pair");
    for(i=0;i<128;++i)require(g->output[i]<2 || g->output[i]>=6,"raw parity as output");
    for(k=0;k<4;++k){
        unsigned x=k%2u,y=k/2u;
        require((x+y)==(x^y)+2u*(x&y) && (x|y)==((x^y)|(x&y)),"parity identity");
    }
}
static void export_root(const Piece *g,FILE *f)
{
    unsigned i;
    fputs(".model top\n.inputs ",f);labels(f,'x',256);
    fputs(".outputs ",f);labels(f,'y',128);
    for(i=257;i<g->limit;++i){
        const Gate *t=&g->gate[i];
        fputs(".names ",f);wire(f,t->a/2u);fputc(' ',f);wire(f,t->b/2u);
        fprintf(f," n%u\n%u%u 1\n",i,1u-t->a%2u,1u-t->b%2u);
    }
    for(i=0;i<128;++i){
        unsigned x=g->output[i];
        if(x<2)fprintf(f,".names y%u\n%u\n",i,x);
        else{
            fputs(".names ",f);wire(f,x/2u);
            fprintf(f," y%u\n%u 1\n",i,1u-x%2u);
        }
    }
    fputs(".end\n",f);
}
int main(int argc,char **argv)
{
    Audit *a=calloc(1,sizeof *a);
    Piece *g;
    require(a != NULL,"audit allocation");
    g=calloc(1,sizeof *g);
    require(g != NULL,"piece allocation");
    Network *net;
    unsigned pin[508],sq[2][256],u[256],i,k;
    FILE *f,*out;
    require(argc==6,"usage check hyp.blif identities.txt left.cnf right.cnf root.blif");
    net=blif(argv[1]);f=fopen(argv[2],"rb");
    require(f!=NULL,"open witness");bind_original(a,net,f);free(net);
    for(k=0;k<2;++k){
        for(i=0;i<128;++i)pin[i]=2u*(128u*k+1u+i);
        for(i=0;i<256;++i)sq[k][i]=number(f);
        require(sq[k][0]==pin[0] && !sq[k][1],"square bits zero and one");
        extract(a,g,f,128,256,k?69401u:69390u,pin,sq[k]);
        balance(g,k?31330u:31278u,k?37u:38u,f,argv[3u+k]);
    }
    for(i=0;i<508;++i)pin[i]=sq[i/254u][2u+i%254u];
    u[0]=sq[0][0];u[1]=sq[1][0];
    for(i=2;i<256;++i)u[i]=number(f);
    extract(a,g,f,508,254,2026,pin,u+2);
    balance(g,513,0,f,NULL);
    extract(a,g,f,256,128,73518,u,a->output);
    require(fgetc(f)==EOF && !ferror(f) && fclose(f)==0,"end of witness");
    for(i=257;i<LIMIT;++i)require(occupied[i]==1,"unaccounted gate");
    out=fopen(argv[5],"wb");require(out!=NULL,"root output");
    parity_boundary(g);
    export_root(g,out);
    require(!ferror(out) && fclose(out)==0,"root file");
    free(a);free(g);
    puts("Partition complete. Check both row exclusions and the exported output cone.");
    return 0;
}
