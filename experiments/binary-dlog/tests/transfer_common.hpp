#pragma once
// Shared small-field operations and the horizontal translation formula.
// W is primitive for the specified polynomial over F_2. All logarithm
// arrays in this file are for the 65536-element auxiliary field only.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace k2 {
using namespace std;
constexpr int q = 256, Q2 = q*q, inf = Q2, poly = 65581;
int m, B;
int expo[2*Q2], lg[Q2], conjk[Q2+1], recip[Q2], normk[Q2], tau;
vector<int> k, sphere[Q2];

int mul(int a, int b) {
    return a && b ? expo[lg[a]+lg[b]] : 0;
}
int quot(int a, int b) {
    assert(b != 0);
    return mul(a,recip[b]);
}
int sq(int a) {return mul(a,a);}
int sqrtk(int a) {
    for (int i=1; i<16; ++i) a=sq(a);
    return a;
}
void init_field() {
    int x=1;
    for (int i=0; i<Q2-1; ++i) {
        assert(i==0 || x!=1);
        expo[i]=expo[i+Q2-1]=x;
        lg[x]=i;
        x <<= 1;
        if (x>=Q2) x^=poly;
    }
    assert(x==1);
    for (x=0; x<Q2; ++x) {
        if (x) {
            recip[x]=expo[Q2-1-lg[x]];
            conjk[x]=expo[q*lg[x]%(Q2-1)];
        }
        if (conjk[x]==x) k.push_back(x);
        if ((conjk[x]^x)==1) tau=x;
        normk[x]=mul(x,conjk[x]);
        sphere[normk[x]].push_back(x);
    }
    conjk[inf]=inf;
    assert(k.size()==q && tau!=0);
    for (int h:k) assert(int(sphere[h].size())==(h ? q+1 : 1));
}

struct Point {
    int x=inf, y=0;
    bool operator==(Point a) const {return x==a.x && y==a.y;}
    Point neg() const {return x==inf ? *this : Point{x,x^y};}
    Point frob() const {return {conjk[x],conjk[y]};}
    bool on_curve() const {
        return x==inf || mul(y,y^x)==(mul(x,sq(x))^B);
    }
    Point operator+(Point v) const {
        if (x==inf) return v;
        if (v.x==inf) return *this;
        if (x==v.x && (!x || y!=v.y)) return {};
        int s=x==v.x ? x^quot(y,x) : quot(y^v.y,x^v.x);
        int a=sq(s)^s^x^v.x;
        return {a,mul(s,x^a)^y^a};
    }
};

Point R, Z;
int involution(int x) {
    return x==inf ? 0 : (x ? quot(Z.y,x) : inf);
}
int orbit(int x) {
    int y=involution(x);
    return min({x,y,conjk[x],conjk[y]});
}

// Translation by R and -2R of conjugate horizontal fibers gives a
// Hermitian equation e*N(x)+Tr(t*x)+f=0. An affine line also contains
// infinity. A tangent is counted with its full multiplicity.
using Circle=array<int,q+1>;
Circle circle(int y) {
    int a=R.x, b=(R+R).x, h=mul(a,b);
    int e=1, t=0, f=h;
    if (y!=inf) {
        e=normk[y]^h;
        t=mul(a,mul(a,conjk[y])^mul(b,y));
        f=B^mul(h,normk[y]);
    }
    assert(e||t||f);
    Circle xs;
    if (e) {
        int c=quot(conjk[t],e), r=normk[c]^quot(f,e);
        if (!r) xs.fill(c);
        else for (int i=0; i<=q; ++i) xs[i]=c^sphere[r][i];
    } else if (t) {
        for (int i=0; i<q; ++i) xs[i]=quot(k[i]^mul(tau,f),t);
        xs[q]=inf;
    } else xs.fill(inf);
    return xs;
}

} // namespace k2
