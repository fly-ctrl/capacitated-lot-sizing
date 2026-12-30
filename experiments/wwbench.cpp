// Common generated inputs. One method per fresh process. Timed section
// includes validation, all prefixes, traceback and solver destruction.
// The benchmark driver independently checks the physical bill afterwards.
#include "../code/narrow.hpp"
#include "../code/intervals.hpp"
#include "../code/short.hpp"
#include "../independent/margins/margins.hpp"
#include <chrono>
#include <iomanip>
#include <iostream>
#include <random>
#include <sys/resource.h>
using namespace mixedww;

using S=std::string;
using U=std::uint64_t;
using Rows=std::vector<Period>;

struct Input {
    I q,H;
    Rows a;
};
struct Trace {
    U cells=0, extra=0, visits=0, cuts=0;
};

void require(bool ok) {
    if(!ok) throw std::logic_error("verification failed");
}
U peak() {
    struct rusage u{};
    require(getrusage(RUSAGE_SELF,&u)==0);
#ifdef __APPLE__
    return u.ru_maxrss;
#elif defined(__linux__)
    return U(1024)*u.ru_maxrss;
#else
    return 0;
#endif
}

Input recipe(const S& fam,I n,unsigned seed) {
    std::mt19937_64 r(seed);
    auto choose=[&](I cap) { return I(r()%cap); };
    I q=1000003,H=SCALE;
    if(fam=="tiny") { q=7; H=4; }
    else if(fam=="buffer") { q=29; H=127; }
    else if(fam=="warehouse") H=q*7;
    else if(fam=="shelf") H=q/2;
    else if(fam=="near") H=q-1;
    else if(fam=="fan") { q=2000003; H=q-1; }
    else if(fam=="prices") H=q-1;
    else if(fam=="bulk") { q=49; H=41; }
    else if(fam=="var") q=7919;
    else if(fam!="unbounded" && fam!="stack") throw std::invalid_argument("unknown family");
    Input t{q,H,{}};
    t.a.reserve(n);
    I z=0;
    for(I i=0;i<n;i++) {
        I m=1,cap=H,d=choose(q+1),p=1+choose(19),h=20-p;
        I f=choose(q*83);
        if(fam=="warehouse" || fam=="buffer") {
            cap=(i%43==10)?choose(H+1):H;
            if(i%17==0) d=std::min(z+m*q,q+choose(q+1));
        }
        if(fam=="fan") { d=1; f=2*i+1; p=h=0; }
        if(fam=="prices") { d=2; f=997*i+q; p=h=1; }
        if(fam=="bulk") {
            m=1+choose(10000000);
            d=m*q-choose(q+1);
        }
        if(fam=="var") {
            m=choose(8);
            d=std::min(z+m*q,choose((m+2)*q));
        }
        if(fam=="stack") {
            p=1; h=0; f=1+i; d=(i+1==n?n*q:0);
        }
        z=std::min(cap,z+m*q-d);
        require(z>=0);
        t.a.push_back({d,cap,f,p,h,m});
    }
    return t;
}

W price(I q,const Period& r,I made,I b) {
    return W(made)*r.p + W(b)*r.h + W((made+q-1)/q)*r.f;
}

// A grid baseline for integral quantities. Charge thresholds are read
// from the full old row. One predecessor suffices per new reachable cell.
Result grid(const Input& t,Trace& stats) {
    validate(t.q,t.a);
    I q=t.q;
    std::vector<W> v{0},w;
    std::vector<I> tau;
    Result ans;
    tau.reserve(t.a.size()); ans.prefix.reserve(t.a.size());
    auto produce=[&](I x,I cut,I m) {
        I j=x<=cut?0:std::min(m,(x-cut+q-1)/q);
        return std::min(x,q*j);
    };
    for(const auto& e:t.a) {
        I Z=I(v.size())-1;
        I next=std::min(e.cap,Z+q*e.m-e.d);
        if(next<0) break;
        if(next>10'000'000) throw std::invalid_argument("grid cap limit");
        I l=0,r=Z+1;
        while(l+1<r) {
            I k=(l+r)/2,j=std::max<I>(0,k-q);
            if(v[k]-v[j]-W(e.p)*(k-j)<=e.f) l=k;
            else r=k;
        }
        tau.push_back(l);
        w.resize(next+1);
        for(I b=0;b<=next;b++) {
            I x=e.d+b,made=produce(x,l,e.m);
            w[b]=v[x-made]+price(q,e,made,b);
        }
        ans.prefix.push_back(w[0]);
        stats.cells+=w.size(); v.swap(w);
        stats.extra=std::max<U>(stats.extra,U(next)+1);
    }
    ans.production.resize(tau.size());
    I b=0;
    for(int i=int(tau.size());i-->0;) {
        I x=t.a[i].d+b;
        ans.production[i]=produce(x,tau[i],t.a[i].m);
        b=x-ans.production[i];
    }
    return ans;
}

Result fast(const Input& in,const S& method,Trace& stats) {
    if(method=="grid") return grid(in,stats);
    if(method=="intervals") {
        intervalww::Counts c;
        auto ans=intervalww::solve(in.q,in.a,&c);
        stats={c.starts,c.extensions,c.removedRuns,0};
        return ans;
    }
    if(method=="mixed") {
        Counts c;
        auto ans=mixedww::solve(in.q,in.a,&c);
        stats={c.nodes,c.rows,c.melds,c.nonintegral};
        return ans;
    }
    if(method=="narrow") {
        narrowww::Stats c;
        auto ans=narrowww::solve(in.q,in.a,&c);
        stats={c.markSlots,c.blockSlots,c.pops,c.nonintegral};
        return ans;
    }
    if(method=="margin") {
        std::vector<wwmarg::Period> rows;
        rows.reserve(in.a.size());
        for(auto [d,H,f,p,h,m]:in.a) {
            require(m==1);
            rows.push_back({d,H,f,p,h});
        }
        auto s=wwmarg::solve(in.q,rows);
        Result ans{std::move(s.prefix),{}};
        ans.production.reserve(s.production.size());
        for(auto x:s.production) ans.production.push_back(I(x));
        return ans;
    }
    if(method=="short") {
        validate(in.q,in.a);
        shortclock::Solver s(in.q,in.H); s.reserve(in.a.size());
        I e=0,r=0,fee=0;
        Result out;
        out.prefix.reserve(in.a.size());
        for(auto [d,H,f,p,h,m]:in.a) {
            require(m==1 && p==0 && h==0);
            e+=in.q-d;
            fee+=f;
            if(e<r) break;
            out.prefix.push_back(fee-s.add(r,e,f));
            r=std::max(r,e-H);
        }
        auto bits=s.plan();
        out.production.resize(bits.size()); I b=0;
        for(int i=int(bits.size());i-->0;) {
            I x=in.a[i].d+b;
            out.production[i]=std::min(x,(1-bits[i])*in.q);
            b=x-out.production[i];
        }
        auto c=s.counters();
        stats={c.births,U(c.max_blocks),c.scans,0};
        return out;
    }
    throw std::invalid_argument("method");
}

std::pair<U,U> verify(const Input& t,const Result& ans) {
    require(ans.prefix.size()==ans.production.size() && ans.prefix.size()<=t.a.size());
    I b=0, z=0;
    W cost=0;
    U digest=1469598103934665603ULL,plan=digest;
    auto mix=[](U a,U b) { return (a^b)*1099511628211ULL; };
    for(std::size_t i=0;i<ans.production.size();i++) {
        auto v=ans.production[i];
        const auto& r=t.a[i];
        b+=v-r.d;
        require(0<=v && v<=r.m*t.q && 0<=b && b<=r.cap);
        cost+=price(t.q,r,v,b);
        z=std::min(r.cap,z+r.m*t.q-r.d);
        digest=mix(mix(digest,U(ans.prefix[i])),U(ans.prefix[i]>>64));
        plan=mix(plan,U(v));
    }
    require(!b && cost==(ans.prefix.empty()?0:ans.prefix.back()));
    if(ans.prefix.size()!=t.a.size()) {
        auto r=t.a[ans.prefix.size()];
        require(r.d>z+r.m*t.q);
    }
    return {digest,plan};
}

void cross() {
    std::mt19937_64 rng(7852);
    int tests=0;
    for(int k=0;k<5000;k++) {
        I q=1+rng()%33,H=(k%3==0?q-1:2*q+7);
        Input t{q,H,{}};
        int n=1+rng()%35;
        I z=0;
        for(int i=0;i<n;i++) {
            I m=k%4==1?I(rng()%5):1;
            I p=k%5?I(rng()%13):0;
            I h=k%5?I(12-p):0;
            I d=rng()%(z+m*q+1+(k%13==0?10:0));
            I f=rng()%(5*q+1);
            I cap=rng()%(H+1);
            t.a.push_back({d,cap,f,p,h,m});
            z=std::max<I>(0,std::min(cap,z+q*m-d));
        }
        Trace stats;
        auto ref=grid(t,stats);
        verify(t,ref);
        auto check=[&](const S& mode) {
            auto a=fast(t,mode,stats);
            verify(t,a);
            require(a.prefix==ref.prefix);
            if(mode=="narrow" || mode=="mixed") require(a.production==ref.production);
            ++tests;
        };
        check("mixed");
        check("intervals");
        if(H<q) check("narrow");
        if(k%4!=1) {
            check("margin");
            if(H<q && k%5==0) check("short");
        }
    }
    std::cout<<"PASS WW baseline qualification instances=5000 agreements="<<tests<<'\n';
}

int main(int argc,char** argv) try {
    if(argc==2 && S(argv[1])=="--check") { cross(); return 0; }
    if(argc!=5) throw std::invalid_argument("usage: wwbench family n seed method");
    int n=std::stoi(argv[2]); unsigned seed=std::stoul(argv[3]);
    if(n<1 || n>1000000) throw std::invalid_argument("n");
    S fam=argv[1],method=argv[4];
    auto in=recipe(fam,n,seed);
    Trace stats;
    auto zero=peak();
    auto start=std::chrono::steady_clock::now();
    auto ans=fast(in,method,stats);
    auto stop=std::chrono::steady_clock::now();
    auto bytes=peak();
    auto [digest,plan]=verify(in,ans);
    require(ans.prefix.size()==in.a.size());
    std::cout<<fam<<','<<n<<','<<seed<<','<<in.q<<','<<in.H<<','<<method<<','
             <<std::fixed<<std::setprecision(9)<<std::chrono::duration<double>(stop-start).count()
             <<','<<zero<<','<<bytes<<','<<show(ans.prefix.back())<<','<<digest<<','<<plan
             <<','<<stats.cells<<','<<stats.extra<<','<<stats.visits<<','<<stats.cuts<<'\n';
} catch(const std::exception& ex) {
    std::cerr<<ex.what()<<'\n'; return 1;
}
