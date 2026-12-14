// Construct circle systems directly on the quotient elliptic curve.
// Run with grid_hermite.py, grid_hermite_d3.py or binary40.py.
// No bundle tables or target-field logarithms enter this program.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace std;

#ifdef GRID_BINARY40
constexpr int q=256, qq=q*q, inf=qq, L=61681, u=L-16, uinv=3855;
constexpr int d=5, N=240, curveB=16493, quotientB=63493, rx=50684, ry=10451;
constexpr int field_bits=16, field_poly=65581, sample_size=9100;
#else
constexpr int q=128, qq=q*q, inf=qq, L=qq+q+1, u=qq, uinv=q;
constexpr int field_bits=14, field_poly=16553, sample_size=2700;
#ifdef GRID_D3
constexpr int d=3, N=108, curveB=3580, quotientB=3236, rx=1, ry=15822;
#else
constexpr int d=6, N=120, curveB=15511, quotientB=5135, rx=4797, ry=8847;
#endif
#endif
constexpr int n_anti=2*q+2-N;
constexpr int umul(int x, int y) {return int(1LL*x*y%L);}
constexpr int upow(int n){return n==0 ? 1 : umul(u,upow(n-1));}
static_assert(umul(u,u)==q && umul(u,uinv)==1 && upow(d)==1);
static_assert(qq==(1<<field_bits) && L<65536);

namespace field {
int logarithm[qq], exponential[2*qq], reciprocal[qq], bar[qq+1], norm[qq], tau;
vector<int> k, spheres[qq];
inline int mul(int a,int b) {
    return a && b ? exponential[logarithm[a]+logarithm[b]] : 0;
}
inline int div(int a,int b) {
    assert(b);
    return mul(a,reciprocal[b]);
}
inline int sq(int a) { return mul(a,a); }
int root(int a) {
    for(int i=1;i<field_bits;i++) a=sq(a);
    return a;
}
void init() {
    int v=1;
    for(int i=0;i<qq-1;i++) {
        assert(i==0 || v!=1);
        exponential[i]=exponential[i+qq-1]=v;
        logarithm[v]=i;
        v<<=1;
        if(v>=qq) v^=field_poly;
    }
    assert(v==1);
    for(int a=0;a<qq;a++) {
        if(a) reciprocal[a]=exponential[qq-1-logarithm[a]];
        bar[a]=a ? exponential[q*logarithm[a]%(qq-1)] : 0;
        if(a==bar[a]) k.push_back(a);
        if((a^bar[a])==1) tau=a;
        norm[a]=mul(a,bar[a]);
        spheres[norm[a]].push_back(a);
    }
    bar[inf]=inf;
    assert(k.size()==q && tau);
    for(int r:k) assert(spheres[r].size()==(r ? q+1 : 1));
}
}
using field::mul;
using field::sq;
using field::bar;
using field::k;
using field::tau;

struct Point {
    int x=inf, y=0;
    bool operator==(Point v) const { return x==v.x && y==v.y; }
    bool operator!=(Point v) const { return !(*this==v); }
    bool operator<(Point v) const { return x==v.x ? y<v.y : x<v.x; }
    Point negative() const { return x==inf ? *this : Point{x,x^y}; }
    Point frob() const { return {bar[x],bar[y]}; }
    Point operator+(Point v) const {
        if(x==inf) return v;
        if(v.x==inf) return *this;
        if(x==v.x && (!x || y!=v.y)) return {};
        int s=x==v.x ? x^field::div(y,x) : field::div(y^v.y,x^v.x);
        int a=sq(s)^s^x^v.x;
        return {a,mul(s,x^a)^y^a};
    }
    Point operator-(Point v) const { return *this+v.negative(); }
};
const Point O, R{rx,ry};
Point Z;
vector<Point> gamma_points, anti;
map<Point,int> group_index, gamma_index;
int d_index[qq+1];

vector<Point> points(int B) {
    // Solve t^2 + t = x + B/x^2 for t = y/x.
    vector<int> as(qq,-1);
    for(int t=0;t<qq;t++) as[sq(t)^t]=t;
    vector<Point> result{O,{0,field::root(B)}};
    for(int x=1;x<qq;x++) {
        int t=as[x^field::div(B,sq(x))];
        if(t>=0) {
            Point U{x,mul(x,t)};
            result.push_back(U);
            result.push_back(U.negative());
        }
    }
    assert(result.size()==N*(2*q+2-N));
    return result;
}
void init_curve() {
    gamma_points=points(quotientB);
    for(int i=0;i<int(gamma_points.size());i++) gamma_index[gamma_points[i]]=i;
    assert(gamma_index.count(R) && R.frob()==R);
    Z={0,field::root(quotientB)};
    Point V;
    for(int i=0;i<N;i++) {
        assert(!group_index.count(V));
        group_index[V]=i;
        V=V+R;
    }
    assert(V==O && group_index.at(Z)==N/2);
    fill(begin(d_index),end(d_index),-1);
    for(Point U:gamma_points) {
        if(U.frob()!=U.negative() || U.negative()<U) continue;
        d_index[U.x]=int(anti.size());
        anti.push_back(U);
    }
    assert(anti.size()==n_anti/2+1 && anti[0]==O && anti[1]==Z);
    // Two choices of c=omega+pi(omega) cover all determinant classes
    // b=omega-pi(omega). Each occurs for exactly two choices of omega.
    map<Point,int> determinants;
    for(int i=0;i<2;i++) {
        Point c=i ? R+R : R;
        map<Point,int> count;
        for(Point W:gamma_points) if(W+W.frob()==c) count[W-W.frob()]++;
        assert(count.size()==n_anti/2);
        for(auto [b,n]:count) {
            assert(b.frob()==b.negative() && n==2 && !determinants.count(b));
            determinants[b]=i;
        }
    }
    assert(determinants.size()==n_anti);
}
struct Term { int column=-1, weight=0; };
Term derivative(Point U) {
    Point V=U.frob();
    int col=d_index[(V-U).x];
    int j=group_index.at(U+V)%d;
    assert(col>=0);
    int w=1;
    for(int i=0;i<d-1-j;i++) w=umul(w,u);
    return {col,w};
}

// Every three of the four conditions on a hyperplane section determine it.
// Coordinates are (1,X+Y,tau*(X+Y)+Y,XY), in homogeneous form.
using Vec=array<int,4>;
using Jet=array<Vec,4>;
inline int dot(const Vec& a,const Vec& b) {
    return mul(a[0],b[0])^mul(a[1],b[1])^mul(a[2],b[2])^mul(a[3],b[3]);
}
Vec kernel(const Vec& a,const Vec& b,const Vec& c) {
    int h01=mul(a[0],b[1])^mul(a[1],b[0]);
    int h02=mul(a[0],b[2])^mul(a[2],b[0]);
    int h03=mul(a[0],b[3])^mul(a[3],b[0]);
    int h12=mul(a[1],b[2])^mul(a[2],b[1]);
    int h13=mul(a[1],b[3])^mul(a[3],b[1]);
    int h23=mul(a[2],b[3])^mul(a[3],b[2]);
    Vec r={mul(c[1],h23)^mul(c[2],h13)^mul(c[3],h12),
           mul(c[0],h23)^mul(c[2],h03)^mul(c[3],h02),
           mul(c[0],h13)^mul(c[1],h03)^mul(c[3],h01),
           mul(c[0],h12)^mul(c[1],h02)^mul(c[2],h01)};
    auto it=find_if(r.begin(),r.end(),[](int x){return x!=0;});
    assert(it!=r.end());
    int s=field::reciprocal[*it];
    for(int& x:r) x=mul(x,s);
    return r;
}

int coord(int mode,Point U) {
    if(mode==0) return U.x;
    if(U==O || U==R.negative()) return inf;
    return U==R ? R.x^field::div(R.y,R.x) : field::div(U.y^R.y,U.x^R.x);
}
int project(const Vec& M,int x) {
    int r=x==inf ? 1 : x, s=x==inf ? 0 : 1;
    int top=mul(M[0],r)^mul(M[1],s);
    int bot=mul(M[2],r)^mul(M[3],s);
    assert(top || bot);
    return bot ? field::div(top,bot) : inf;
}
template<class F> Vec mobius(F data) {
    set<int> seen;
    vector<Vec> rows;
    for(Point U:gamma_points) {
        auto [x,y]=data(U);
        if(!seen.insert(x).second) continue;
        int a=x==inf ? 1 : x, b=x==inf ? 0 : 1;
        int c=y==inf ? 1 : y, d0=y==inf ? 0 : 1;
        rows.push_back({mul(d0,a),mul(d0,b),mul(c,a),mul(c,b)});
        if(rows.size()==3) break;
    }
    auto M=kernel(rows[0],rows[1],rows[2]);
    assert(mul(M[0],M[3])!=mul(M[1],M[2]));
    for(Point U:gamma_points) {
        auto [x,y]=data(U);
        assert(project(M,x)==y);
    }
    return M;
}
Jet local_jet(Point U,const Vec& M) {
    // The local point near U is U+V, with t=x(V)/y(V) near the origin.
    // Use the numerator and denominator modulo t^4, then apply M in both
    // coordinates. This handles ramification and all repeated divisors.
    auto series=[](Point P)->pair<Vec,Vec>{
        if(P==O) return {{0,0,1,1},{1,0,0,0}};
        int v=P.x^P.y^sq(P.x);
        return {{1,0,0,0},{P.x,P.x,v,v}};
    };
    auto [x0,x1]=series(U);
    auto [y0,y1]=series(U+R);
    auto [a,b,c,f]=M;
    int det=mul(a,f)^mul(b,c);
    Jet result;
    for(int j=0;j<4;j++) {
        auto product=[j](const Vec& v,const Vec& w){
            int s=0;
            for(int i=0;i<=j;i++) s^=mul(v[i],w[j-i]);
            return s;
        };
        int z=product(x0,y0), h=product(x0,y1);
        int t=product(x1,y0)^h, w=product(x1,y1);
        h^=mul(tau,t);
        result[j]={mul(sq(f),z)^mul(mul(c,f),t)^mul(sq(c),w),
                   mul(det,t),
                   mul(mul(b,f),z)^mul(mul(b,c),t)^mul(det,h)^mul(mul(a,c),w),
                   mul(sq(b),z)^mul(mul(a,b),t)^mul(sq(a),w)};
    }
    return result;
}

using Pair=array<int,2>;
using Divisor=array<int,4>;
using Circle=array<int,q+1>;
struct Grid {
    int mode;
    vector<Jet> jets;
    vector<Term> D;
    vector<array<Term,2>> boundary;
    vector<array<Term,4>> flags;
    array<int,4> width{};
    vector<pair<vector<Pair>,vector<Pair>>> pencils;
    static constexpr int block=(q+1)*(q+1);

    explicit Grid(int i):mode(i),boundary(qq+1),flags(qq+1) {
        Point half;
        if(i) {
            for(Point U:gamma_points) if(U+U==R) {half=U;break;}
            assert(half+half==R);
        }
        Vec M=mobius([i,half](Point U){
            return pair<int,int>{(U+half).x,coord(i,U)};
        });
        Vec T=mobius([i](Point U){
            return pair<int,int>{coord(i,U),coord(i,U+Z)};
        });
        for(int x:T) assert(x==bar[x]);
        Point deck=i ? R.negative() : O;
        Point center=deck-R;
        vector<int> fixed;
        map<Point,vector<Pair>> table;
        for(int t=0;t<int(gamma_points.size());t++) {
            Point U=gamma_points[t], V=center-U.frob();
            int v=gamma_index.at(V);
            if(v==t) fixed.push_back(t);
            if(t<v) table[U+V].push_back({t,v});
            D.push_back(derivative(U));
            boundary[coord(i,U)]={D.back(),derivative(deck-U)};
            jets.push_back(local_jet(U+half,M));
        }
        assert(fixed.size()==n_anti);
        for(int t:fixed) for(int s:fixed) if(t<=s)
            table[gamma_points[t]+gamma_points[s]].push_back({t,s});
        assert(table.size()==n_anti);
        for(auto& item:table) assert(item.second.size()==q+1);
#ifdef GRID_SINGLE
        assert(i==0 && N%4==0 && n_anti%4==2);
        // With c=R there is a lift omega with omega-pi(omega)=Z. Use
        // only a in 2*T1 minus the origin, up to the sign involution.
        bool found=false;
        for(Point W:gamma_points) if(W+W.frob()==R && W-W.frob()==Z) found=true;
        assert(found);
        set<int> twice;
        for(Point a:anti) twice.insert((a+a).x);
        for(Point a:anti) if(a!=O && twice.count(a.x))
            pencils.emplace_back(table.at(center-a),table.at(center+a));
        assert(pencils.size()==(n_anti-2)/4);
#else
        for(Point a:anti) pencils.emplace_back(table.at(center-a),table.at(center+a));
#endif

        // Characters of the commuting involutions conjugation and translation
        // by Z. Mode 0 is the invariant part. All d_a lie in this part.
        width[0]=int(anti.size());
        for(int x=0;x<=inf;x++) {
            int y=project(T,x);
            assert(project(T,y)==x);
            Vec orbit={x,bar[x],y,bar[y]};
            for(int z:orbit) assert((boundary[x][0].column<0)==(boundary[z][0].column<0));
            if(boundary[x][0].column>=0 || *min_element(orbit.begin(),orbit.end())!=x) continue;
            for(int s=0;s<4;s++) {
                auto sign=[s](int j){return ((j&s)==1 || (j&s)==2) ? -1 : 1;};
                bool good=true;
                for(int j=0;j<4;j++) if(orbit[j]==x && sign(j)<0) good=false;
                if(!good) continue;
                int col=width[s]++;
                for(int j=0;j<4;j++) flags[orbit[j]][s]={col,sign(j)};
            }
        }
        int free_count=count_if(boundary.begin(),boundary.end(),
                                [](auto& a){return a[0].column<0;});
        assert(accumulate(width.begin(),width.end(),0)==free_count+int(anti.size()));
    }

    Divisor divisor(int id) const {
        auto& pool=pencils[id/block];
        auto a=pool.first[(id%block)/(q+1)];
        auto b=pool.second[id%(q+1)];
        return {a[0],a[1],b[0],b[1]};
    }

    Circle circle(const Divisor& v,bool& repeated) const {
        array<const Vec*,4> rows;
        repeated=false;
        for(int j=0;j<4;j++) {
            int mult=0;
            for(int h=0;h<j;h++) mult+=(v[h]==v[j]);
            repeated|=mult>0;
            rows[j]=&jets[v[j]][mult];
        }
#ifdef GRID_SINGLE
        assert(v[0]!=v[1] && v[2]!=v[3]);
        int third=(v[2]==v[0] || v[2]==v[1]) ? v[3] : v[2];
        assert(third!=v[0] && third!=v[1]);
        Vec plane=kernel(jets[v[0]][0],jets[v[1]][0],jets[third][0]);
        // The jets are used only as an independent check of this plane.
        for(auto row:rows) assert(dot(plane,*row)==0);
#else
        Vec plane=kernel(*rows[0],*rows[1],*rows[2]);
        assert(dot(plane,*rows[3])==0);
#endif
        for(int w:plane) assert(w==bar[w]);
        auto [f,b0,b1,e]=plane;
        int b=b0^mul(tau,b1);
        Circle roots;
        if(e) {
            int center=field::div(bar[b],e);
            int r=field::norm[center]^field::div(f,e);
            if(!r) roots.fill(center);
            else for(int i=0;i<=q;i++) roots[i]=center^field::spheres[r][i];
        } else if(b) {
            int h=mul(tau,f);
            for(int i=0;i<q;i++) roots[i]=field::div(k[i]^h,b);
            roots[q]=inf;
        } else roots.fill(inf);
        return roots;
    }

    int total() const {return int(pencils.size())*block;}
    void sample() const {
        array<ofstream,4> files;
        for(int s=0;s<4;s++) files[s].open("matrix"+to_string(mode)+to_string(s),ios::binary);
        mt19937 rng(44561+mode);
        set<int> selected;
        while(int(selected.size())<sample_size) selected.insert(rng()%total());
        for(int id:selected) {
            auto v=divisor(id);
            bool repeated;
            auto roots=circle(v,repeated);
            for(int s=0;s<4;s++) {
                vector<int> row(width[s]);
                for(int x:roots) {
                    if(!s && boundary[x][0].column>=0) {
                        for(Term a:boundary[x]) row[a.column]+=a.weight;
                    } else {
                        Term a=flags[x][s];
                        if(a.column>=0) row[a.column]+=a.weight;
                    }
                }
                if(!s) for(int j:v) row[D[j].column]-=D[j].weight;
                vector<uint16_t> red;
                red.reserve(row.size());
                for(int a:row) red.push_back((a%L+L)%L);
                files[s].write(reinterpret_cast<char*>(red.data()),red.size()*sizeof(uint16_t));
            }
        }
        cout<<mode<<' '<<sample_size;
        for(int w:width) cout<<' '<<w;
        cout<<'\n';
    }

    vector<int> verify() const {
        vector<int> sol(width[0]);
        ifstream input("solution"+to_string(mode));
        for(int& w:sol) {input>>w; assert(input && w>=0 && w<L);}
        assert(sol[d==3 ? 1 : 0]==1);
        vector<int> p(qq+1);
        auto val=[&](Term a){return umul(sol[a.column],a.weight);};
        for(int x=0;x<=inf;x++) {
            if(boundary[x][0].column>=0) p[x]=(val(boundary[x][0])+val(boundary[x][1]))%L;
            else p[x]=val(flags[x][0]);
        }
        Point deck=mode ? R.negative() : O;
        for(Point U:gamma_points) {
            int x=coord(mode,U);
            assert(p[x]==(val(derivative(U))+val(derivative(deck-U)))%L);
            assert(p[bar[x]]==p[x] && p[x]==p[coord(mode,U+Z)]);
        }
        int repeats=0,tangents=0;
        for(int id=0;id<total();id++) {
            auto v=divisor(id);
            bool repeated;
            auto roots=circle(v,repeated);
            repeats+=repeated;
            tangents+=(roots[0]==roots[1]);
            int sum=0;
            for(int x:roots) sum+=p[x];
            for(int j:v) sum-=val(D[j]);
            assert(sum%L==0);
        }
        cout<<mode<<' '<<total()<<' '<<repeats<<' '<<tangents<<'\n';
        sol.resize(anti.size());
        return sol;
    }
};

void source_labels(const vector<int>& delta) {
    // The unique rational subgroup of order d. Compute the normalized
    // Velu x-map by summing its translations and compare with the formula
    // grouping the two pairs {V,-V}.
    auto source=points(curveB);
    vector<Point> torsion;
    for(Point U:source) if(U.frob()==U) {
        Point V;
        for(int i=0;i<d;i++) V=V+U;
        if(V==O && U!=O) torsion.push_back(U);
    }
    assert(torsion.size()==d-1);
    ofstream kernel_file("kernel");
    for(Point V:torsion) if(V<V.negative()) kernel_file<<V.x<<'\n';
    int C=d%2 ? 0 : field::root(curveB), a4=C;
    for(Point V:torsion) if(V<V.negative()) a4^=V.x;
    auto image=[&](Point U){
        if(U==O || find(torsion.begin(),torsion.end(),U)!=torsion.end()) return O;
        Point W=U;
        W.y^=a4;
        int direct=U.x;
        if(C) direct^=field::div(C,U.x);
        for(Point V:torsion) {
            Point T=U+V;
            W.x^=T.x^V.x;
            W.y^=T.y^V.y;
            if(V<V.negative()) direct^=field::div(mul(U.x,V.x),sq(U.x^V.x));
        }
        assert(W.x==direct && gamma_index.count(W));
        return W;
    };
    set<Point> rational_image;
    map<int,int> out;
    for(Point U:source) {
        Point W=image(U);
        if(U.frob()==U) {
            assert(group_index.at(W)%d==0);
            rational_image.insert(W);
        }
        if(U==O || U.frob()!=U.negative()) continue;
        int x=U.x, j=d_index[W.x];
        assert(W.frob()==W.negative());
        assert(j>=0);
        int c=(delta[j]-delta[0]+L)%L;
        int label=umul(2*uinv,c);
        assert(!out.count(x) || out.at(x)==label);
        out[x]=label;
    }
    assert(rational_image.size()==N/d);
    assert(out.size()==n_anti/2 && (d%2 || out.at(0)==0));
    ofstream labels("labels");
    for(auto [x,c]:out) labels<<x<<' '<<c<<'\n';
    ofstream xs("index");
    for(Point a:anti) xs<<a.x<<'\n';
}

int main(int argc,char** argv) {
    assert(argc==2 && (string(argv[1])=="sample" || string(argv[1])=="verify"));
    field::init();
    init_curve();
    vector<int> delta;
    for(int i=0;i<2;i++) {
#ifdef GRID_SINGLE
        if(i) break;
#endif
        Grid g(i);
        if(string(argv[1])=="sample") g.sample();
        else {
            auto values=g.verify();
            if(!i) delta=values;
            else assert(values==delta);
        }
    }
    if(!delta.empty()) source_labels(delta);
}
