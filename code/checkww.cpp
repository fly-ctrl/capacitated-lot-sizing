// Combinatorial differential tests for ww.hpp. Every reachable integral
// inventory cell is recomputed by literal production enumeration.
#define CHECK_STRUCTURE
#include "narrow.hpp"
#include "intervals.hpp"
#include <iostream>
#include <numeric>
#include <random>

using namespace mixedww;
using Tick=std::uint64_t;
Tick samples=0,cells=0,failed=0,feasible=0,fract=0,thick=0,widest=0,starts=0;
I den=0;
Tick tiny=0,tinyCells=0,shortCuts=0,shortAfr=0;

W pay(I q, Period r, I x, I b) {
    assert(x>=0 && x<=q*r.m && b>=0 && b<=r.cap);
    return W(x)*r.p+W(r.h)*b+W((x+q-1)/q)*r.f;
}
void verify(I q,const std::vector<Period>& a,const Result& z) {
    assert(z.production.size()==z.prefix.size());
    W cost=0;
    I b=0;
    for(std::size_t i=0;i<z.production.size();i++) {
        I x=z.production[i];
        b+=x-a[i].d;
        cost+=pay(q,a[i],x,b);
    }
    assert(!b && (z.prefix.empty() ? cost==0 : cost==z.prefix.back()));
}

void test(I q,const std::vector<Period>& data,I quantityFactor=1,I feeFactor=1) {
    constexpr W BIG=W(1)<<110;
    ++samples;
    auto scaled=data;
    for(auto& [d,h,f,p,u,m]:scaled) {
        d*=quantityFactor; h*=quantityFactor; f*=feeFactor*quantityFactor;
        p*=feeFactor; u*=feeFactor;
    }
    validate(q*quantityFactor,scaled);
    Mixed s(q*quantityFactor);
    I maxH=0;
    for(auto r:scaled) maxH=std::max(maxH,r.cap);
    bool checked=maxH<q*quantityFactor;
    narrowww::Narrow bnds(q*quantityFactor,checked?maxH:0);
    if(checked) ++tiny;
    std::vector<W> dp{0},prefix;
    for(std::size_t i=0;i<data.size();++i) {
        auto row=data[i];
        auto [d,H,f,p,h,m]=row;
        I top=std::min(H,I(dp.size())-1+m*q-d);
        bool ok=s.append(scaled[i]);
        assert(ok==(top>=0));
        if(checked) {
            bool valid=bnds.append(scaled[i]);
            assert(valid==ok);
            bnds.check();
        }
        if(!ok) { ++failed; break; }
        assert(s.limit()==top*quantityFactor);
        s.check();
        std::vector<W> ndp(top+1,BIG);
        for(I b=0;b<I(dp.size());++b) {
            for(I x=0;x<=m*q;++x) {
                I y=x+b-d;
                if(y<0 || y>H) continue;
                ndp[y]=std::min(ndp[y],dp[b]+pay(q,row,x,y));
            }
        }
        ++feasible;
        for(I b=0;b<=top;++b) {
            ++cells;
            if(checked) {
                ++tinyCells;
                assert(bnds.at(b*quantityFactor)==ndp[b]*quantityFactor*feeFactor);
            }
            assert(ndp[b]<BIG && s.at(b*quantityFactor)==ndp[b]*quantityFactor*feeFactor);
        }
        dp.swap(ndp);
        prefix.push_back(dp[0]*quantityFactor*feeFactor);
        assert(s.value()==prefix.back());
    }
    auto t=s.counts();
    fract+=t.nonintegral;
    thick+=t.partial;
    starts+=t.cuts;
    if(t.rows>widest) widest=t.rows;
    den=std::max(den,t.max_den);
    auto z=s.finish();
    assert(z.prefix==prefix);
    verify(q*quantityFactor,scaled,z);
    auto interval=intervalww::solve(q*quantityFactor,scaled);
    assert(interval.prefix==prefix);
    verify(q*quantityFactor,scaled,interval);
    if(checked) {
        auto c=bnds.counts();
        shortCuts+=c.partial;
        shortAfr+=c.nonintegral;
        auto r=bnds.finish();
        assert(r.prefix==prefix && r.production==z.production);
        verify(q*quantityFactor,scaled,r);
    }
}
void all(I q,std::vector<Period>& data,int steps) {
    if(!steps) { test(q,data); return; }
    for(I d:{I(0),q-1,q+1})
        for(I H:{q-1,q+1})
            for(I f:{0,2})
                for(I h:{0,3})
                    for(I m:{0,1,2}) {
                        data.push_back({d,H,f,2,h,m});
                        all(q,data,steps-1);
                        data.pop_back();
                    }
}
void edge() {
    test(1,{});
    test(2,{{0,8,2,0,1,3},{2,7,5,0,0,0},{0,0,7,0,0,0}});
    test(7,{{0,12,0,0,9,2},{0,15,7,0,1,1},{11,3,8,0,4,3}},100000000,1);
    // An almost zero fractional cutoff and near-10^9 denominator.
    test(10,{{0,20,0,0,UNIT,2},{3,6,1,0,0,1}});
    test(8,{{0,20,0,0,0,2},{1,20,0,0,3,0},{2,12,5,0,0,3},{8,1,9,0,4,1}},1,100'000'000);
    for(I q:{I(1),I(999'999'937),UNIT}) {
        I m=std::min(UNIT,SCALE/q);
        std::vector<Period> a{{1,SCALE,UNIT,UNIT,UNIT,m},{m*q-1,0,UNIT,UNIT,0,0}};
        Counts c;
        auto r=solve(q,a,&c);
        verify(q,a,r);
        assert(r.prefix.size()==2);
        auto alt=intervalww::solve(q,a);
        verify(q,a,alt);
        assert(alt.prefix==r.prefix);
        assert(r.prefix[1]==W(m)*UNIT+W(m*q)*UNIT+W(m*q-1)*UNIT);
    }
    I q=999'999'937;
    std::vector<Period> b{{0,SCALE,0,0,UNIT,999'998},
                          {0,SCALE,UNIT-1,0,0,1},
                          {q*999'998,0,UNIT,0,0,1}};
    auto r=solve(q,b);
    verify(q,b,r);
    assert(r.prefix[2]==W(q)*999'996*UNIT+2*UNIT-1);
    auto intervals=intervalww::solve(q,b);
    verify(q,b,intervals);
    assert(intervals.prefix==r.prefix);
    W v=(W(1)<<100)+5;
    assert(show(v)=="1267650600228229401496703205381");
    for(const auto& a:std::vector<std::vector<Period>>{
        {{0,0,0,0,0,1},{0,0,0,1,0,1}}, {{0,0,0,0,0,-1}},
        {{0,0,0,0,UNIT,0},{0,0,0,0,1,1},{0,0,0,0,0,0}},
        {{0,0,0,0,0,UNIT}}}) {
        bool caught=false;
        try { (void)solve(UNIT,a); } catch(const std::invalid_argument&) { caught=true; }
        assert(caught);
    }
}
void randoms(int n) {
    std::mt19937_64 g(7963);
    auto roll=[&](I a) { return I(g()%a); };
    for(int it=0;it<n;it++) {
        int size=1+roll(34);
        I q=1+roll(10),z=0,rate=roll(13);
        std::vector<Period> a;
        for(int j=0;j<size;j++) {
            I m=roll(5), d=roll((it%9?z+m*q+1:5*q+1));
            if(it%4==0) d=std::min(d,m*q);
            I H=it%5?roll(4*q+1):100;
            I f=it%3==0?roll(4):roll(5*q+1);
            I p=it%6?roll(std::min<I>(rate,14)+1):rate;
            I h=it%6?roll(11):0;
            a.push_back({d,H,f,p,h,m});
            z=std::max<I>(0,std::min(H,z+m*q-d)); rate=p+h;
        }
        test(q,a);
        for(auto& r:a) r.cap=roll(q);
        test(q,a);
        if(it%67==0) test(q,a,10'000'019,1);
        if(it%101==0) test(q,a,1,1'000'003);
    }
}
void stress(int n) {
    for(int mode=0;mode<4;mode++) {
        I q=200003;
        std::mt19937_64 g(mode+238956);
        std::vector<Period> a;
        I z=0;
        for(int i=0;i<n;i++) {
            I m=mode==3?(i%5==0?0:17):1;
            I H=mode==1?q*3:SCALE;
            I f=mode==0?(i%2?0:UNIT-i):I(g()%UNIT);
            I h=mode==0?0:3;
            I d=std::min(z+m*q,mode<2?I(g()%q):I(g()%(q*2+1)));
            if(i==n-1) d=z+m*q;
            a.push_back({d,H,f,1,h,m});
            z=std::min(H,z+m*q-d);
        }
        validate(q,a);
        Mixed s(q);
        for(int i=0;i<n;i++) {
            bool ok=s.append(a[i]); assert(ok);
            if(std::has_single_bit(unsigned(i+1)) || i+1==n) s.check();
        }
        auto c=s.counts();
        auto r=s.finish();
        verify(q,a,r);
        std::cout<<"stress "<<mode<<" n "<<n<<" marks "<<c.marks<<" rowSlots "<<c.rows
                 <<" trieSlots "<<c.nodes<<" meldVisits "<<c.melds
                 <<" nonIntegral "<<c.nonintegral<<" value "<<show(r.prefix.back())<<'\n';
    }
}

void packed(int n) {
    I q=3*n+7;
    for(int mode=0;mode<5;mode++) {
        std::mt19937_64 rng(mode+68879);
        std::vector<Period> a;
        I H=mode==4?q/3:q-1;
        I z=0;
        for(int i=0;i<n;i++) {
            I m=mode==3?10:1;
            I d=mode==0?1:mode==1?2:mode==3?I(rng()%(m*q)):I(rng()%q);
            I f=mode==0?2*i+1:mode==1?I(i)*1001+q:I(rng()%(q*10));
            if(i==n-1 && mode==3) d=z+m*q;
            a.push_back({d,H,f,0,(mode==0?0:1),m});
            z=std::min(H,z+q*m-d);
        }
        auto ref=mixedww::solve(q,a);
        narrowww::Narrow s(q,H);
        for(int i=0;i<n;i++) {
            bool ok=s.append(a[i]); assert(ok);
            if(std::has_single_bit(unsigned(i+1)) || i+1==n) s.check();
        }
        auto r=s.finish();
        assert(ref.prefix==r.prefix && ref.production==r.production);
        verify(q,a,r);
        auto c=s.counts();
        std::cout<<"packed "<<mode<<" n "<<n<<" peakBlocks "<<c.maxBlocks<<" pops "<<c.pops
                 <<" marks "<<c.marks<<" markSlots "<<c.markSlots
                 <<" nonIntegral "<<c.nonintegral<<" value "<<show(r.prefix.back())<<'\n';
    }
}

int main(int argc,char** argv) {
    bool full=argc==2 && std::string(argv[1])=="--full";
    edge();
    std::vector<Period> a;
    for(I q:{2,3,4,5}) all(q,a,full?3:2);
    randoms(full?100000:2000);
    packed(full?100000:2048);
    stress(full?100000:2048);
    std::cout<<"OK narrow nInstances "<<tiny<<" cells "<<tinyCells<<" interpolations "<<shortCuts<<" nonIntegral "<<shortAfr<<'\n';
    std::cout<<"OK regeneration prefixes "<<feasible<<" instances "<<samples<<'\n';
    std::cout<<"OK WW nInstances "<<samples<<" prefixes "<<feasible<<" cells "<<cells
             <<" infeasible "<<failed<<" strictCuts "<<starts<<" interpolations "<<thick
             <<" nonIntegral "<<fract<<" maxDenBound "<<den<<" maxSmallRows "<<widest<<'\n';
}
