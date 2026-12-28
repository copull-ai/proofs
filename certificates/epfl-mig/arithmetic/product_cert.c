/* SPDX-License-Identifier: MIT */
/* Natsuki Yamaguchi | https://copull.ai | https://github.com/copull-ai/proofs */
/* Weighted Boolean columns, with a direct binding to the scalar netlist. */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { WIDTH=64, LAST=2*WIDTH, LIMIT=97000, BINS=160, TMAX=64 };
typedef struct { unsigned edge[3]; } Cell;
typedef struct { unsigned count, id[BINS]; } Bag;


enum { SLOTS=262144 };
typedef struct {
    Cell cell[LIMIT];
    unsigned outputs[LAST], ni, top, height[LIMIT];
    unsigned char live[LIMIT];
    FILE *in;
    unsigned slot[SLOTS], remap[LIMIT], rootout[LAST], endroot;
    Cell root[LIMIT];
} Verification;
static Verification proof;

static void check(int ok,const char *why)
{
    if (!ok) { fprintf(stderr,"rejected %s\n",why); exit(1); }
}
static void open_file(const char *path)
{
    proof.in=fopen(path,"rb");
    check(proof.in!=NULL,"open");
}
static int start(void)
{
    int c;
    do { c=fgetc(proof.in); } while(c==' '||c=='\t'||c=='\r'||c=='\n');
    return c;
}
static void finish(void)
{
    check(start()==EOF && !ferror(proof.in),"trailing token or read error");
    check(fclose(proof.in)==0,"close");
}
static int digit(int c) { return c>='0' && c<='9'; }
static int word(int c)
{
    return digit(c) || (c>='a'&&c<='z') || (c>='A'&&c<='Z') || c=='_' || c=='\'';
}
static void token(const char *s)
{
    int c=start();
    int is_word=word(c);
    while (*s) {
        check((int)(unsigned char)*s++==c,"netlist token");
        c=fgetc(proof.in);
    }
    check(!is_word || !word(c),"joined tokens");
    if (c!=EOF) check(ungetc(c,proof.in)!=EOF,"lookahead");
}
static unsigned number(int c,unsigned limit)
{
    unsigned v=0;
    check(digit(c),"unsigned decimal");
    do {
        check(v<=((UINT_MAX-9u)/10u),"integer overflow");
        v=v*10u+(unsigned)(c-'0');
        check(v<limit,"integer range");
        c=fgetc(proof.in);
    } while(digit(c));
    check(c==EOF || c==' ' || c=='\t' || c=='\n' || c=='\r',"numeric delimiter");
    return v;
}
static unsigned nat(unsigned limit) { return number(start(),limit); }
static unsigned max2(unsigned x,unsigned y) { return x>y?x:y; }
static void graph(const char *path,unsigned countin)
{
    unsigned i,j,num,deep=0;
    open_file(path);
    proof.ni=nat(257);
    check(proof.ni==countin,"input count");
    num=nat(LIMIT-proof.ni);
    check(num>0 && nat(LAST+1)==LAST,"graph size");
    proof.top=proof.ni+1u+num;
    for (i=proof.ni+1u;i<proof.top;++i) {
        unsigned *e=proof.cell[i].edge;
        for (j=0;j<3;++j) {
            unsigned k;
            e[j]=nat(2u*i);
            for (k=0;k<j;++k) check((e[k]>>1)!=(e[j]>>1),"repeated gate pin");
            proof.height[i]=max2(proof.height[i],proof.height[e[j]>>1]+1u);
        }
        check(e[1]>=2u && e[2]>=2u,"noncanonical constant");
    }
    for (i=0;i<LAST;++i) {
        proof.outputs[i]=nat(2u*proof.top);
        proof.live[proof.outputs[i]>>1]=1;
        deep=max2(deep,proof.height[proof.outputs[i]>>1]);
    }
    finish();
    for (i=proof.top-1u;i>proof.ni;--i) {
        check(proof.live[i],"unreachable gate");
        for (j=0;j<3;++j) proof.live[proof.cell[i].edge[j]>>1]=1;
    }
    for (i=1;i<=proof.ni;++i) check(proof.live[i],"unused input");
    fprintf(stderr,"gates %u levels %u\n",num,deep);
}
static void name(char prefix,unsigned id)
{
    char s[TMAX];
    int n=snprintf(s,sizeof(s),"%c%u",prefix,id);
    check(n>0 && (size_t)n<sizeof(s),"name");
    token(s);
}
static void pins(char p,unsigned first,unsigned end)
{
    unsigned i;
    for (i=first;i<end;++i) {
        if (i>first) token(",");
        name(p,i);
    }
}
static void literal(unsigned a)
{
    unsigned i=a>>1;
    if (!i) { token(a?"1'b1":"1'b0"); return; }
    if (a&1u) token("~");
    if (i<=proof.ni) name('x',i-1u); else name('n',i);
}
static void term(unsigned a,unsigned b)
{
    token("("); literal(a); token("&"); literal(b); token(")");
}
static void binding(const char *path)
{
    unsigned i;
    open_file(path);
    token("module"); token("top"); token("(");
    pins('x',0,proof.ni); token(","); pins('y',0,LAST); token(")"); token(";");
    token("input"); pins('x',0,proof.ni); token(";");
    token("output"); pins('y',0,LAST); token(";");
    token("wire"); pins('n',proof.ni+1u,proof.top); token(";");
    for (i=proof.ni+1u;i<proof.top;++i) {
        unsigned *e=proof.cell[i].edge;
        token("assign"); name('n',i); token("=");
        if (e[0]<2u) { literal(e[1]); token(e[0]?"|":"&"); literal(e[2]); }
        else {
            term(e[0],e[1]); token("|"); term(e[0],e[2]); token("|"); term(e[1],e[2]);
        }
        token(";");
    }
    for (i=0;i<LAST;++i) {
        token("assign"); name('y',i); token("="); literal(proof.outputs[i]); token(";");
    }
    token("endmodule");
    finish();
}

typedef struct { Bag b[256]; } Heap;
typedef struct { unsigned x[256]; } Row;
static unsigned find(unsigned a,unsigned b,unsigned c,unsigned fresh)
{
    unsigned h=(a*65537u+b*727u+c*131071u)&(SLOTS-1u);
    while(proof.slot[h]){
        unsigned i=proof.slot[h],*e=proof.cell[i].edge;
        if(e[0]==a && e[1]==b && e[2]==c) return 2u*i;
        h=(h+1u)&(SLOTS-1u);
    }
    check(fresh!=0u,"missing majority");
    proof.slot[h]=fresh;
    return fresh*2u;
}
static void order(unsigned *a,unsigned *b)
{
    if(*a>*b){unsigned t=*a; *a=*b; *b=t;}
}
static unsigned maj(unsigned a,unsigned b,unsigned c)
{
    unsigned p;
    order(&a,&b); order(&b,&c); order(&a,&b);
    if(a/2u==b/2u)return a==b?a:c;
    if(b/2u==c/2u)return b==c?b:a;
    p=a&1u;
    return find(a^p,b^p,c^p,0)^p;
}
static void put(Heap *h,unsigned k,unsigned x)
{
    if(k<256u && x){
        Bag *b=h->b+k;
        check(b->count<BINS,"column capacity");
        b->id[b->count++]=x;
    }
}
static void take(Heap *h,unsigned k,unsigned x)
{
    Bag *b=h->b+k;
    unsigned i;
    if(!x)return;
    for(i=0;i<b->count;i++) if(b->id[i]==x){
        --b->count; b->id[i]=b->id[b->count]; return;
    }
    check(0,"missing summand");
}
static unsigned lit(void){return nat(2u*proof.top);}
static Row reduce(Heap *h,unsigned n)
{
    Row out={{0}};
    unsigned i;
    token("b");check(nat(257)==n,"sum width");
    for(;;){
        int op=start();
        unsigned k,x,y,z,s,c;
        if(op=='o')break;
        check(op=='f'||op=='j',"compressor");
        k=nat(n); x=lit(); y=lit(); z=lit(); s=lit(); c=lit();
        take(h,k,x); take(h,k,y); take(h,k,z);
        if(op=='j'){
            unsigned t=lit();
            check(!z && y==maj(0,x,t) && c==y && s==maj(0,x,t^1u),"shared product");
        }else{
            check(c==maj(x,y,z) && s==maj(c^1u,maj(x,y,z^1u),z),"full adder");
        }
        put(h,k,s); if(k+1u<n)put(h,k+1u,c);
    }
    for(i=0;i<n;++i){
        out.x[i]=lit(); take(h,i,out.x[i]);
        check(!h->b[i].count,"unconsumed bit");
    }
    return out;
}
static Row halves(const unsigned *x,unsigned n,unsigned k)
{
    Heap h={0};
    unsigned i;
    for(i=0;i<n;i++)put(&h,i<k?i:i-k,x[i]);
    return reduce(&h,max2(k,n-k)+1u);
}
static Row product(const unsigned *a,const unsigned *b,unsigned n,unsigned sq,Heap *shared)
{
    Heap local={0},*h=shared?shared:&local;
    Row none={{0}};
    unsigned i,j,k;
    int op=start(),borrow=0;
    check(nat(129)==n,"width");
    if(op=='l'){
        check(!shared && nat(2)==sq,"leaf");
        for(i=0;i<n;i++)for(j=0;j<n;j++){
            unsigned v;
            if(sq && i<j)continue;
            token("p");
            check(nat(n)==i && nat(n)==j && lit()==a[i] && lit()==b[j],"product indices");
            v=lit();check(v==maj(0,a[i],b[j]),"partial product");
            put(h,i+j+(unsigned)(sq && i!=j),v);
        }
    }else{
        Row c,d,lo,hi,mid;
        unsigned s;
        check(op=='k' && n>=4,"split");
        k=nat(n);check(k>1 && k<n-1u && k>=n/2u && k<=(n+1u)/2u && nat(2)==sq,"limbs");
        s=max2(k,n-k)+1u;
        c=halves(a,n,k); d=sq?c:halves(b,n,k);
        lo=product(a,b,k,sq,NULL); hi=product(a+k,b+k,n-k,sq,NULL);
        mid=product(c.x,d.x,s,sq,NULL);
        for(i=0;i<2*k;i++){put(h,i,lo.x[i]);put(h,k+i,lo.x[i]^1u);}
        for(i=0;i<2*(n-k);i++){put(h,2*k+i,hi.x[i]);put(h,k+i,hi.x[i]^1u);}
        for(i=0;i<2*s;i++)put(h,k+i,mid.x[i]);
        for(i=k;i<2*n;i++){
            int bit;
            borrow+=(i==k?2:0)-(i==k+2*k)-(i==k+2*(n-k));
            bit=(borrow%2+2)%2;
            if(bit)put(h,i,1);
            borrow=(borrow-bit)/2;
        }
    }
    return shared?none:reduce(h,2*n);
}
static unsigned maplit(unsigned x){return proof.remap[x/2u]^(x&1u);}
static void distance(const unsigned *a)
{
    Heap shared={0};
    unsigned i,j,base;
    Row s;
    token("u");
    (void)product(a,a,128,1,&shared);
    (void)product(a+128,a+128,128,1,&shared);
    s=reduce(&shared,256);
    token("r");base=nat(LIMIT);
    check(base+proof.endroot==proof.top,"root boundary");
    for(i=1;i<=256;i++)proof.remap[i]=s.x[i-1];
    for(i=257;i<proof.endroot;i++){
        unsigned *e=proof.root[i].edge;
        for(j=0;j<3;j++)if(e[j]>=2 && e[j]<6)
            check(e[0]==0 && e[1]==3 && e[2]==5,"low bits only through NOR");
        proof.remap[i]=maj(maplit(e[0]),maplit(e[1]),maplit(e[2]));
        check(proof.remap[i]/2u==base+i,"root wiring");
    }
    token("e");
    for(i=0;i<LAST;i++)check(proof.rootout[i]>=6 && proof.outputs[i]==maplit(proof.rootout[i]) && lit()==proof.outputs[i],"root result");
}
int main(int argc,char **argv)
{
    unsigned i,inputs[256],n;
    check(argc==2,"input width"); n=strcmp(argv[1],"64")==0?64u:strcmp(argv[1],"128")==0?128u:256u;
    if(n==256){
        check(strcmp(argv[1],"256")==0,"width");
        graph("s128.mig",256);binding("s128.v");
        proof.endroot=proof.top;memcpy(proof.root,proof.cell,sizeof proof.root);memcpy(proof.rootout,proof.outputs,sizeof proof.rootout);
        memset(proof.live,0,sizeof proof.live);memset(proof.height,0,sizeof proof.height);
    }
    graph("network.mig",n);binding("network.v");
    for(i=n+1u;i<proof.top;i++){
        unsigned *e=proof.cell[i].edge;
        check(e[0]<e[1] && e[1]<e[2] && !(e[0]&1u) && find(e[0],e[1],e[2],i)==2u*i,"canonical graph");
    }
    for(i=0;i<n;i++)inputs[i]=2u*(i+1u);
    open_file("network.witness");
    if(n==256)distance(inputs);
    else{
        Row z=product(inputs,inputs+n-64u,64,(unsigned)(n==64),NULL);
        for(i=0;i<LAST;i++)check(proof.outputs[i]==z.x[i],"product output");
    }
    finish();puts("ACCEPT weighted columns");return 0;
}
