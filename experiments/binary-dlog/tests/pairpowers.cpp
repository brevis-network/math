// Certify all 34848 linear-factor pairs by powering and create the
// common-power input for paired128.cpp. No exponents are read or stored.
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#ifdef __PCLMUL__
#include <wmmintrin.h>
#endif

using namespace std;
using F=__uint128_t;
constexpr F N=~F(0);
constexpr uint64_t L=67280421310721ULL;
constexpr F S0=N/L;
static_assert(N%L==0 && S0%L!=0);

F parse(const string& text) {
    F out=0;
    assert(!text.empty() && text.size()<=32);
    for (char c:text) {
        unsigned x=unsigned(c>='0' && c<='9' ? c-'0' : c>='a' && c<='f' ? c-'a'+10 : 17);
        assert(x<16);
        out=(out<<4)^x;
    }
    return out;
}
string hexout(F x) {
    string s(32,'0');
    for (int i=31;i>=0;--i) {
        s[i]="0123456789abcdef"[int(x&15)];
        x>>=4;
    }
    return s;
}
F plain(F x,F y) {
    F z=0;
    while (y) {
        if (y&1) z^=x;
        x=(x<<1)^((x>>127) ? 135 : 0);
        y>>=1;
    }
    return z;
}
inline F mul(F x,F y) {
#ifdef __PCLMUL__
    __m128i a,b;
    __builtin_memcpy(&a,&x,sizeof(a));
    __builtin_memcpy(&b,&y,sizeof(b));
    const auto lo=_mm_clmulepi64_si128(a,b,0);
    const auto hi=_mm_clmulepi64_si128(a,b,17);
    const auto mid=_mm_xor_si128(_mm_clmulepi64_si128(a,b,1),_mm_clmulepi64_si128(a,b,16));
    const auto low=_mm_xor_si128(lo,_mm_slli_si128(mid,8));
    const auto high=_mm_xor_si128(hi,_mm_srli_si128(mid,8));
    const auto f=_mm_cvtsi64_si128(135);
    const auto h0=_mm_clmulepi64_si128(high,f,0);
    const auto h1=_mm_clmulepi64_si128(high,f,1);
    const auto h2=_mm_clmulepi64_si128(h1,f,1);
    const auto out=_mm_xor_si128(_mm_xor_si128(low,h0),
                        _mm_xor_si128(_mm_slli_si128(h1,8),h2));
    F result;
    __builtin_memcpy(&result,&out,sizeof(out));
    return result;
#else
    return plain(x,y);
#endif
}
F power(F x,F e) {
    F y=1;
    while (e) {
        if (e&1) y=mul(x,y);
        x=mul(x,x);
        e>>=1;
    }
    return y;
}

const F alpha=parse("638d0e9e95b5bfae37ebeb55ac13fe7b");
const F root=parse("5de72d989819fdbd73b5e20fc14e6bca");
array<F,65536> value;
array<int64_t,65536> labels;

int main(int argc,char** argv) {
    assert(argc==1 || argc==3);
    // Check both multiplication implementations on a binary basis.
    for (int i=0;i<128;++i) for (int j=0;j<128;++j)
        assert(mul(F(1)<<i,F(1)<<j)==plain(F(1)<<i,F(1)<<j));
    assert((power(root,16)^power(root,5)^power(root,3)^power(root,2)^1)==0);
    F r=1;
    for (int j=1;j<65536;j*=2) {
        for (int i=0;i<j;++i) value[i+j]=value[i]^r;
        r=mul(r,root);
    }
    F C=power(value[16493],128);
    assert(value[16493]==parse("4cf4b7439cbfbb84ec7759ca3488aee1"));
    assert(mul(value[789],value[789])==C && power(alpha,(F(1)<<64)+1)==C);
    labels.fill(-1);
    ifstream file("paired-labels");
    int id, count=0, omega=0;
    int64_t v;
    assert(file.good());
    while ((file>>ws).peek()!=EOF) {
        file>>id>>v;
        assert(file);
        assert(0<=id && id<65536 && v>=0 && uint64_t(v)<L && labels[id]<0);
        labels[id]=v;
        ++count;
    }
    assert(file.eof() && count==34848 && labels[0]>0 && labels[789]>=0);
    // The first label happens to be -8. The log scale is certified by
    // a group equation using the inverse of 8 modulo L.
    assert(uint64_t(labels[0])==L-8);
    F base=power(mul(alpha,alpha),S0*((L-1)/8));
    assert((F(8)*((L-1)/8)+1)%L==0 && base!=1 && power(base,L)==1);
    for (int i=0;i<65536;++i) {
        F y=value[i], yy=power(y,256);
        assert(power(yy,256)==y);
        if (i) {
            F t=y^mul(C,power(y,65534)), a=0;
            for (int n=0; n<16; ++n) {a^=t;t=mul(t,t);}
            assert(a<2);
            if (a) {assert(labels[i]>=0); ++omega;}
        }
        if (labels[i]>=0) {
            F pair=mul(alpha^y,alpha^yy);
            assert(power(pair,S0)==power(base,labels[i]));
        }
    }
    assert(omega==32656);
    if (argc==1) {
        cout<<count<<' '<<omega<<' '<<hexout(base)<<'\n';
        return 0;
    }
    F input=parse(argv[1]), lambda=parse(argv[2]);
    assert(input && lambda);
    F b=power(input,S0);
    for (int i=0; i<65536; ++i)
        cout<<hexout(labels[i]<0 ? 0 : mul(lambda,power(b,labels[i])))<<'\n';
}

