/* SPDX-License-Identifier: MIT
 * SPDX-FileCopyrightText: 2026 Natsuki Yamaguchi <https://copull.ai>
 * https://github.com/copull-ai/proofs
 */
#include "net.h"
#include <stdlib.h>
#include <string.h>

/* Strict structural grammar. One declaration or assignment per line. */
static void expect(const Tokens *r,unsigned i,const char *s)
{
    require(i<r->count && !strcmp(r->t[i],s),"unexpected Verilog token");
}
static unsigned named(Network *n,const char *label)
{
    size_t i;
    require(label[0]=='x' || label[0]=='y' || label[0]=='n',"signal prefix");
    require(label[1] && (label[1]!='0' || !label[2]),"signal number");
    for(i=1;label[i];++i)require(label[i]>='0' && label[i]<='9',"signal suffix");
    return symbol(n,label);
}
static void pins(Network *n,const Tokens *r,unsigned count,unsigned ni,int what)
{
    unsigned j,offset=what?1u:3u;
    expect(r,0,what==0?"module":what==1?"input":"output");
    if(!what){expect(r,1,"top");expect(r,2,"(");}
    require(r->count==offset+count*2u,"port count");
    for(j=0;j<count;++j){
        char b[32];
        int is_input=what==1 || (!what && j<ni);
        unsigned k=!what && j>=ni?j-ni:j;
        (void)snprintf(b,sizeof b,"%c%u",is_input?'x':'y',k);
        expect(r,offset+2u*j,b);
        expect(r,offset+2u*j+1u,j+1u<count?",":what?";":");");
        if(what){
            unsigned id=named(n,b);
            Signal *s=&n->s[id];
            require(!s->kind,"duplicate port");
            if(is_input){n->pi[n->ni++]=id;s->kind=INPUT;}
            else{n->po[n->no++]=id;s->kind=WIRE;s->output=1;}
        }
    }
}
static void declare(Network *n,const Tokens *r)
{
    unsigned i;
    require(r->count>=3 && r->count%2u==1,"wire list");
    for(i=1;i<r->count;i+=2){
        unsigned x=named(n,r->t[i]);
        require(!n->s[x].kind && r->t[i][0]=='n',"wire name repeated");
        n->s[x].kind=WIRE;
        expect(r,i+1u,i+2u<r->count?",":";");
    }
}
static unsigned sign_pin(Network *n,const char *txt,unsigned *id)
{
    unsigned neg=(unsigned)(txt[0]=='~');
    *id=named(n,txt+neg);
    require(n->s[*id].kind!=0,"undeclared input");
    return neg;
}
static void assign(Network *n,const Tokens *r)
{
    unsigned id,j,k=0,p[3]={0},flip=0;
    Signal *s;
    require(r->count>=5,"short assignment");
    expect(r,0,"assign");expect(r,2,"=");expect(r,r->count-1u,";");
    id=named(n,r->t[1]);s=&n->s[id];
    require(s->kind==WIRE,"assignment target");
    if(r->count==5 && (!strcmp(r->t[3],"1'b0")||!strcmp(r->t[3],"1'b1"))){
        set_pins(s,0,p);s->table=(uint64_t)(r->t[3][3]-'0');
    }else{
        if(r->count==5){
            k=1;flip=sign_pin(n,r->t[3],&p[0]);
        }else if(r->count==7){
            k=2;flip=sign_pin(n,r->t[3],&p[0]);
            flip|=sign_pin(n,r->t[5],&p[1])<<1;
            require(!strcmp(r->t[4],"&") || !strcmp(r->t[4],"|"),"binary operator");
        }else{
            require(r->count==21,"majority token count");
            for(j=3;j<=15;j+=6){
                expect(r,j,"(");expect(r,j+2u,"&");expect(r,j+4u,")");
                if(j<15)expect(r,j+5u,"|");
            }
            k=3;flip=sign_pin(n,r->t[4],&p[0]);
            flip|=sign_pin(n,r->t[6],&p[1])<<1;
            flip|=sign_pin(n,r->t[12],&p[2])<<2;
            expect(r,10,r->t[4]);expect(r,16,r->t[6]);expect(r,18,r->t[12]);
        }
        set_pins(s,k,p);
        for(j=0;j<(1u<<k);++j){
            unsigned u=j^flip,x=u&1u,y=(u>>1)&1u,z=u>>2;
            unsigned value=k==1?x:k==2?(r->t[4][0]=='&'?x&y:x|y):(unsigned)(x+y+z>=2u);
            s->table|=(uint64_t)value<<j;
        }
    }
    n->def[n->defined++]=id;
}
Network *majorities(const char *path,unsigned ni,unsigned no)
{
    FILE *f=fopen(path,"rb");
    Network *net=calloc(1,sizeof *net);
    Tokens *r=malloc(sizeof *r);
    int c,end=0;
    require(f != NULL,"Verilog input");
    require(net != NULL,"network allocation");
    require(r != NULL,"token allocation");
    while((c=fgetc(f))!=EOF)require(c!='#' && c!=92 && c!='\r',"restricted Verilog grammar");
    require(!ferror(f) && !fseek(f,0,SEEK_SET),"Verilog read");
    require(read_tokens(f,r),"module missing");pins(net,r,ni+no,ni,0);
    require(read_tokens(f,r),"inputs missing");pins(net,r,ni,ni,1);
    require(read_tokens(f,r),"outputs missing");pins(net,r,no,ni,2);
    while(read_tokens(f,r)){
        require(!end,"trailing Verilog data");
        if(!strcmp(r->t[0],"wire")){
            require(!net->defined,"late declaration");declare(net,r);
        }else if(!strcmp(r->t[0],"endmodule") && r->count==1)end=1;
        else assign(net,r);
    }
    require(end && !fclose(f),"incomplete module");
    free(r);schedule(net);return net;
}
