// Boundary arithmetic, lifecycle and order encoding, with independent answers.
// Compile without NDEBUG. --full reaches the advertised horizon limits.
#define CHECK_STRUCTURE
#include "narrow.hpp"
#include "short.hpp"
#include <iostream>
#include <type_traits>
#ifdef NDEBUG
#error use assertions
#endif
using namespace mixedww;
using narrowww::Narrow;
using admission::Frontier;
using shortclock::Solver;
static int rejected=0;
template<class F> void reject(F f) {
    try { f(); }
    catch(const std::logic_error&) { ++rejected; return; }
    throw std::runtime_error("invalid invocation accepted");
}
void edges() {
    constexpr I M=std::numeric_limits<I>::max(),L=std::numeric_limits<I>::min();
    constexpr W Y=std::numeric_limits<W>::min(),X=std::numeric_limits<W>::max();
    static_assert(!std::is_copy_constructible_v<admission::Pool<admission::Node>>);
    assert(show(Y)=="-170141183460469231731687303715884105728");
    assert(show(X)=="170141183460469231731687303715884105727");
    assert(show(0)=="0" && show(-31)=="-31");
    reject([&]{ Narrow a(1,L); });
    reject([&]{ Solver a(1,L); });
    reject([&]{ Narrow a(1,0); a.priced({0,0,0,0,0,1},[&](I i){return i?X:Y;}); });
    reject([&]{ Mixed a(0); });
    reject([&]{ Frontier a(1); a.append({M,M,1}); });
    reject([&]{ Solver a(1,0); a.add(M,M,1); });
    reject([&]{ Mixed a(2); a.append({0,0,0,0,0,M}); });
    reject([&]{ Narrow a(2,0); a.append({0,0,0,0,0,M}); });
    reject([&]{ Mixed a(2); a.append({0,M,0,0,0,1}); });
    reject([&]{ Narrow a(2,0); a.append({L,0,0,0,0,1}); });
    reject([&]{ Mixed a(UNIT); a.append({0,0,0,0,0,NMAX}); a.append({0,0,0,0,0,1}); });
    reject([&]{ Narrow a(UNIT,0); a.append({0,0,0,0,0,NMAX}); a.append({0,0,0,0,0,1}); });
    reject([&]{ Mixed a(1); a.append({0,0,0,0,0,0}); a.append({0,0,0,1,0,0}); });
    reject([&]{ Narrow a(1,0); a.append({0,0,0,UNIT,UNIT,0}); a.append({0,0,0,0,0,0}); });
    reject([&]{ Frontier a(1); a.lastCut(); });
    reject([&]{ Frontier a(1); a.append({0,0,M}); });
    reject([&]{ Solver a(1,0); a.add(L,1,1); });
    reject([&]{ admission::recover(1,{},std::vector<I>{1}); });
    reject([&]{ admission::recover(1,{{0,1,1}},{L},L); });
    reject([&]{ admission::divmod(L,-1); });
    { Frontier a(1,1); a.append({0,1,1}); a.append({1,2,1});
      reject([&]{ a.append({2,3,1}); }); assert(a.finish().value()==2);
      reject([&]{ a.finish(); }); }
    for(I v:{-admission::LIMIT_TIME,admission::LIMIT_TIME}) {
        Frontier a(1); assert(a.append({v,v,admission::LIMIT_X})==0);
        auto s=a.finish(); assert(s.cover.size()==1 && s.take[0]==0);
        Solver b(1,0); assert(b.add(v,v,admission::LIMIT_X)==0 && b.plan()[0]==0);
    }
    // A bad callback may be corrected and the row retried. Its failure
    // must not apply the delayed holding charge twice.
    Narrow a(10,9);
    assert(a.append({0,9,0,0,3,1}));
    Period p{5,9,60,0,0,2};
    reject([&]{ a.priced(p,[](I i){return i==2?0:i;}); });
    reject([&]{ a.priced(p,[](I i){return i?1:2;}); });
    assert(a.append(p) && a.value()==15);
    assert(!a.append({10,0,0,0,0,0}));
    reject([&]{ a.append(p); });
    assert(a.finish().production==std::vector<I>({5,0}));
    reject([&]{ a.finish(); });
    Mixed b(1);
    assert(!b.append({1,0,0,0,0,0}));
    reject([&]{ b.append(p); });
    assert(b.finish().production.empty());
    reject([&]{ b.finish(); });
    // Distinct rational coordinates almost indistinguishable in floating point.
    for(I n=UNIT;n>=UNIT-10000;--n) {
        for(I x:{I(0),n-1}) {
            Position u(x*n+1,n),v(x*(n-1)+1,n-1);
            assert(u<v && u.code()<v.code());
            Position w((x+1)*n-1,n),z((x+1)*(n-1)-1,n-1);
            assert(z<w && z.code()<w.code());
            assert(Position(x*n,n).code()==Position(x).code());
        }
    }
    // q*m = 10^15 and a total quote of 10^18, with k=m.
    Narrow c(NMAX,NMAX-1);
    int calls=0;
    assert(c.priced({SCALE,0,0,UNIT,UNIT,UNIT},[&](I i) {
        ++calls; assert(i==UNIT); return W(i)*UNIT;
    }));
    assert(calls==1 && c.value()==W(SCALE)*UNIT+W(UNIT)*UNIT);
    assert(c.finish().production==std::vector<I>({SCALE}));
    std::cout<<"checked unsafe calls "<<rejected<<" rational inequalities "<<40004<<'\n';
}
template<class T> void production(T& a,I n,I q,I m) {
    // Every demand equals capacity. Prefix choices are forced.
    const I d=q*m;
    const W unit=W(d+m)*UNIT;
    a.reserve(n);
    for(I i=1;i<=n;++i) {
        assert(a.append({d,q-1,UNIT,UNIT,i==1 || i==n ? UNIT : 0,m}));
        assert(a.value()==i*unit);
    }
    if(n==NMAX) reject([&]{a.append({0,0,0,UNIT,0,0});});
    auto s=a.finish();
    assert(I(s.production.size())==n && I(s.prefix.size())==n);
    for(I i=0;i<n;++i) assert(s.production[i]==d && s.prefix[i]==(i+1)*unit);
    std::cout<<"forced n "<<n<<" q "<<q<<" m "<<m<<" final "<<show(unit*n)<<'\n';
}
void clocks(I n) {
    constexpr I q=admission::LIMIT_X;
    { Frontier solver(q); solver.reserve(n);
      for(I i=0;i<n;++i) assert(solver.append({i*q,(i+1)*q,q})==(i+1)*q);
      if(n==admission::LIMIT_N) reject([&]{solver.append({n*q,n*q,0});});
      auto s=solver.finish();
      assert(I(s.cover.size())==n && I(s.take.size())==n && I(s.prefix.size())==n);
      for(I i=0;i<n;++i) {
          auto [a,c,z]=s.cover[i];
          assert(a==i && c==i && z==q && s.take[i] && s.prefix[i]==(i+1)*q);
      }
    }
    { Solver solver(q,0); solver.reserve(n);
      for(I i=0;i<n;++i) assert(solver.add(i*q,(i+1)*q,q)==(i+1)*q);
      if(n==admission::LIMIT_N) reject([&]{solver.add(n*q,n*q,0);});
      auto s=solver.plan();
      assert(I(s.size())==n && std::all_of(s.begin(),s.end(),[](int v){return v==1;}));
    }
    { // A single mass q at row n-1 folds to row 0, losing (n-1)*q.
      Frontier solver(q); solver.reserve(n);
      for(I i=0;i<n-1;++i) assert(solver.append({0,(n-1)*q,q})==(i+1)*q);
      assert(solver.append({0,0,-q})==0);
      auto s=solver.finish();
      assert(I(s.cover.size())<=2*n && s.value()==0);
      assert(std::all_of(s.take.begin(),s.take.end(),[](int v){return v==0;}));
      // Each positive-weight event is covered, every interval has width zero.
      std::vector<I> z(n+1);
      for(auto item:s.cover) {
          assert(item.a>=0 && item.a<=item.c && item.c==n-1 && item.z>0);
          z[item.a]+=item.z; z[item.c+1]-=item.z;
      }
      I price=0;
      for(I i=0;i<n-1;++i) { price+=z[i]; assert(price>=q); }
    }
    std::cout<<"clock n "<<n<<" total "<<n*q<<" loss "<<(n-1)*q<<'\n';
}
int main(int argc,char** argv) {
    edges();
    bool full=argc==2 && std::string(argv[1])=="--full";
    I n=full?NMAX:3000;
    { Mixed a(UNIT); production(a,n,UNIT,1); }
    { Narrow a(UNIT,UNIT-1); production(a,n,UNIT,1); }
    { Mixed a(1); production(a,n,1,UNIT); }
    { Narrow a(1,0); production(a,n,1,UNIT); }
    clocks(full?admission::LIMIT_N:9000);
    std::cout<<"PASS rejections "<<rejected<<'\n';
}
