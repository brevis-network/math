// Finite translation test on E1/F_256. The program sees only small-field
// coefficients, the modulus, and the degree of the cyclic isogeny.
// Numbers representing k2 use F_2[W]/(W^16+W^5+W^3+W^2+1).
#include "transfer_common.hpp"
using namespace k2;
using namespace std;
int d, L, u;
int scale(int a, int b) {return int(int64_t(a)*b % L);}
int shift(int j) {
    int period = m;
    j = (j % period + period) % period;
    int a=1;
    for (int i=0; i<j; ++i) a=scale(a,u);
    return a;
}

struct Term {int col=-1, a=0;};
array<Term,Q2+1> label;
vector<int> dcols, free_orbits, split_orbits;
vector<Point> points;
int width;

void init_labels() {
    assert(m%(2*d)==0 && m%4==0 && m>4);
    assert(R.on_curve() && R.frob()==R && R.x!=inf);
    Z={0,sqrtk(B)};
    vector<int> j(Q2+1,-1), idx(Q2+1,-1);
    Point V;
    for (int i=0; i<m; ++i) {
        // Store the index by the smaller of the y-coordinates, restoring
        // its sign below. There is no indexing by a hidden logarithm.
        if (V.x==inf || V.x==0 || V.y<V.neg().y) {
            assert(j[V.x]<0);
            j[V.x]=i;
        }
        V=V+R;
    }
    assert(V==Point{} && j[0]==m/2);
    vector<int> as(Q2,-1);
    for (int t=0; t<Q2; ++t) as[sq(t)^t]=t;
    points={{},Z};
    for (int x=1; x<Q2; ++x) {
        int t=as[x^quot(B,sq(x))];
        if (t<0) continue;
        Point U{x,mul(x,t)};
        assert(U.on_curve());
        points.push_back(U);
        points.push_back(U.neg());
    }
    int anti=2*q+2-m;
    assert(int(points.size())==m*anti);
    for (Point U:points) if (U.frob()==U.neg() && idx[U.x]<0) {
        idx[U.x]=int(dcols.size());
        dcols.push_back(U.x);
    }
    assert(int(dcols.size())==anti/2+1 && dcols[0]==inf && dcols[1]==0);
    for (Point U:points) {
        Point trace=U+U.frob();
        int i=j[trace.x];
        assert(i>=0);
        if (trace.y>trace.neg().y) i=m-i;
        int a=idx[(U.frob()+U.neg()).x];
        assert(a>=0);
        // p(x(U)) = w(U)+w(-U).  The two d indices agree by symmetry.
        int v=(shift(-1-i)+shift(-1+i))%L;
        Term &t=label[U.x];
        if (t.col<0) t={a,v};
        else assert(t.col==a && t.a==v);
        assert((U+Z).x==involution(U.x));
    }
    width=int(dcols.size());
    for (int x=0; x<=inf; ++x) {
        int y=orbit(x);
        assert(y<=x);
        if (label[x].col>=0) {
            assert(label[x].col==label[y].col && label[x].a==label[y].a);
            if (x==y) split_orbits.push_back(x);
        } else {
            if (x==y) {
                free_orbits.push_back(x);
                label[x]={width++,1};
            } else {
                label[x]=label[y];
                assert(label[x].col>=int(dcols.size()));
            }
        }
    }
    assert(int(free_orbits.size())*4==Q2+1-(m*anti+2)/2);
}

void build(int extra) {
    // Every nonsplit orbit, then an evenly spaced subset of split orbits.
    // Membership is checked on all rows after the linear solve.
    vector<int> ys=free_orbits;
    if (extra<0) extra=int(split_orbits.size());
    assert(extra>0 && size_t(extra)<=split_orbits.size());
    for (int i=0; i<extra; ++i)
        ys.push_back(split_orbits[i*split_orbits.size()/extra]);
    ofstream file("transfer",ios::binary);
    vector<int64_t> r(width);
    vector<uint32_t> row(width);
    for (int y:ys) {
        fill(r.begin(),r.end(),0);
        auto a=label[y];
        r[a.col]=int64_t(q*q*q+1)*a.a;
        for (int x:circle(y)) {
            auto b=label[x];
            r[b.col]-=int64_t(q)*b.a;
        }
        for (int j=0; j<width; ++j) row[j]=(r[j]%L+L)%L;
        file.write(reinterpret_cast<char*>(row.data()),sizeof(uint32_t)*width);
    }
    assert(file.good());
    cout<<ys.size()<<' '<<width<<' '<<free_orbits.size()<<' '<<split_orbits.size()<<'\n';
    for (int x:dcols) cout<<x<<' ';
    cout<<'\n';
}

void verify() {
    ifstream file("solution");
    vector<int> coeff(width), p(Q2+1);
    for (auto &x:coeff) {file>>x; assert(file && 0<=x && x<L);}
    for (int x=0; x<=inf; ++x) p[x]=scale(coeff[label[x].col],label[x].a);
    int tangent=0, line=0;
    for (int y=0; y<=inf; ++y) {
        assert(p[conjk[y]]==p[y] && p[involution(y)]==p[y]);
        int64_t total=0;
        auto xs=circle(y);
        if (xs[0]==xs[1]) ++tangent;
        else if (xs[q]==inf) ++line;
        for (int x:xs) total+=p[x];
        assert(scale(q*q*q+1,p[y])==scale(q,int(total%L)));
    }
    cout<<Q2+1<<' '<<tangent<<' '<<line<<'\n';
}

int main(int argc,char** argv) {
    assert(argc==10);
    string mode=argv[1];
    m=stoi(argv[2]); d=stoi(argv[3]); B=stoi(argv[4]);
    R={stoi(argv[5]),stoi(argv[6])}; L=stoi(argv[7]); u=stoi(argv[8]);
    assert(0<u && u<L && q<L && L<(1<<25));
    init_field();
    assert(scale(u,u)==q && shift(2*d)==1 && scale(shift(m-1),u)==1);
    init_labels();
    if (mode=="build") build(stoi(argv[9]));
    else {assert(mode=="verify"); verify();}
}

