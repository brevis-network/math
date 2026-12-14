// Power certificates for paired labels in the 256-bit example.
// The transfer stage has already constructed the labels over a small field.
// This check requires no discrete logarithms.
#include "field256.hpp"
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using namespace field256;

const F alpha=parse("3d9b94d975e657f68e9f0108af48ddf251f38dbece4cb6a565261f24ceb56707");
const F root=parse("212a7c5c74262937ec54475141cccca0e9c6cd40f44e828de69feb653a4d2e5c");
const U p("59649589127497217"), r("5704689200685129054721");
array<F,65536> value;
array<U,65536> labels;

int main(int argc,char** argv) {
    assert(argc==1 || argc==3);
    assert(p*r==L && L*S0==N);
    for (int i=0;i<256;++i) for (int j=0;j<256;++j) {
        const F a=F(1)<<i,b=F(1)<<j;
        assert(mul(a,b)==plain(a,b));
        if (i==j) assert(mul(a,b)==square(a));
    }
    assert((power(root,16)^power(root,5)^power(root,3)^power(root,2)^1)==0);
    F v=1;
    for (int j=1; j<65536; j*=2) {
        for (int i=0;i<j;++i) value[i+j]=value[i]^v;
        v=mul(v,root);
    }
    const F C=value[15374];
    assert(value[16493]==parse("339e04c21fae26860eb3b7cc1d50ed45dc8056b7e94ca2c61d4c3ed88445ae2e"));
    assert(square(C)==value[37060] && square(value[37061])==C && power(alpha,L)==C);
    labels.fill(L);
    ifstream file("paired-labels");
    assert(file.good());
    int count=0, omega=0;
    while ((file>>ws).peek()!=EOF) {
        int id;
        U z;
        file>>id>>z;
        assert(file && 0<=id && id<65536 && z<L && labels[id]==L);
        labels[id]=z;
        ++count;
    }
    assert(file.eof() && count==36608 && labels[0]==L-8 && labels[37061]<L);
    const F base=power(square(alpha),S0*((L-1)/8));
    assert(8*((L-1)/8)+1==L && power(base,L)==1);
    assert(power(base,p)!=1 && power(base,r)!=1);
    for (int i=0;i<65536;++i) {
        F y=value[i], yy=power(y,256);
        assert(power(yy,256)==y);
        if (i) {
            F t=y^mul(C,power(y,65534)), a=0;
            for (int n=0; n<16; ++n) {a^=t;t=square(t);}
            assert(!a || a==1);
            if (a) {assert(labels[i]<L); ++omega;}
        }
        if (labels[i]<L) {
            F pair=mul(alpha^y,alpha^yy);
            assert(power(pair,S0)==power(base,labels[i]));
        }
    }
    assert(omega==32992);
    if (argc==1) {
        cout<<count<<' '<<omega<<' '<<hexout(base)<<'\n';
        return 0;
    }
    const F x=parse(argv[1]), scalar=parse(argv[2]);
    assert(x && scalar);
    const F b=power(x,S0);
    for (int i=0; i<65536; ++i) {
        F z=labels[i]==L ? F(0) : mul(scalar,power(b,labels[i]));
        cout<<hexout(z)<<'\n';
    }
}
