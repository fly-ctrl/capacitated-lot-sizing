// Each run generates one deterministic common clock input, then times one
// complete solver with all prefixes and a recovered terminal plan.
// Assertions are retained in qualification. The measured release build
// validates the answer again outside its timed region.
#include "../code/frontier.hpp"
#include "../code/short.hpp"
#include "legacy/adaptive_quota.hpp"
#include "legacy/work_quota.hpp"
#include <chrono>
#include <iomanip>
#include <iostream>
#include <random>
#include <string>
#include <sys/resource.h>
#include <utility>

using namespace admission;
using S=std::string;

struct Data {
    I q=1, C=0, H=-1;
    std::vector<Event> a;
    I add(std::size_t i) const { return i?a[i].r-a[i-1].r:0; }
};
struct Info {
    std::uint64_t cells=0,extra=0;
    int switched=-1;
};
static void ensure(bool ok) {
    if(!ok) throw std::logic_error("qualification failed");
}
Data recipe(const S& kind,int n,unsigned seed) {
    Data t; t.a.reserve(n);
    std::mt19937_64 rnd(seed);
    I r=0;
    if(kind=="triangle") { t.q=n; t.C=t.q*(t.q-1)+1; }
    else if(kind=="compete") { t.q=n; t.C=t.q*(1+n/5)+n/3; }
    else if(kind=="unit") { t.q=1; t.C=128; }
    else if(kind=="pulse") { t.q=997; t.C=4041; }
    else if(kind=="flat") { t.q=1'000'003; t.C=2*t.q; }
    else if(kind=="mix") { t.q=1'000'003; t.C=64*t.q+143; }
    else if(kind=="drop") t.q=1'000'003;
    else if(kind=="packed" || kind=="thin" || kind=="shuttle") {
        t.q=20*I(n)+7; t.H=kind=="packed"?t.q/2:t.q-1;
        t.C=(kind=="shuttle"?0:t.H+t.q-(kind=="thin"?7:1));
    } else throw std::invalid_argument("family");
    for(int i=0;i<n;++i) {
        I w=rnd()%1000000+1;
        if(kind=="compete") r=i;
        if(kind=="triangle" || kind=="flat") { r=i; w=i+1; }
        if(kind=="unit" && i) r+=(rnd()%100<58);
        if(kind=="pulse" && i) r+=rnd()%8<2?0:rnd()%2100;
        if(kind=="mix" && i) r+=rnd()%1300000;
        I d=r+t.C;
        if(kind=="drop") {
            r+=(i>0?rnd()%31:0);
            d=(i%521==520)?r+I(rnd()%t.q):r+700*t.q;
            w=(i%521+1)*1000+w%500;
        } else if(t.H>=0) {
            I u=kind=="packed"?1:(kind=="thin"?7:1+I(rnd()%(i<n/2?5:t.q)));
            w=i+1;
            d=r+t.H+t.q-u;
        }
        t.a.push_back({r,d,w});
        if(t.H>=0) r=d-t.H;
    }
    return t;
}

template<class P>
void fill(const Data& t,Solution& ans,std::vector<I>& cuts,P& cur) {
    for(std::size_t i=0;i<t.a.size();++i) {
        auto e=t.a[i];
        cuts[i]=e.r+cur.step(t.add(i),e.w);
        ans.prefix[i]=cur.value();
    }
}

// Adapt the historical threshold and cumulative-work switches to also
// return every prefix and use the common input and traceback representation.
Solution old(const Data& t,const S& name,Info& log) {
    ensure(t.C>=t.q);
    std::size_t n=t.a.size();
    Solution ans; ans.prefix.resize(n);
    std::vector<I> cuts(n);
    if(name=="dense") {
        ensure(t.C<=1000000);
        std::vector<I> f(t.C+1);
        for(std::size_t i=0;i<n;++i) {
            auto e=t.a[i];
            I add=t.add(i);
            for(I x=0;x<=t.C;++x) f[x]=f[std::min(t.C,x+add)];
            cuts[i]=INF;
            for(I x=t.C;x>=t.q;--x) if(f[x]<f[x-t.q]+e.w) {
                f[x]=f[x-t.q]+e.w;
                cuts[i]=e.r+x;
            }
            ans.prefix[i]=f.back();
        }
    } else if(name=="avl") {
        quota::Curve c(t.C,t.q); fill(t,ans,cuts,c);
    } else {
        ensure(name=="sparse" || name=="budget" || name=="adaptive");
        {
            quota::Sparse fast(t.C,t.q);
            std::uint64_t slack=0;
            for(std::size_t i=0;i<n;++i) {
                auto e=t.a[i];
                cuts[i]=e.r+fast.step(t.add(i),e.w);
                ans.prefix[i]=fast.value();
                if(name=="sparse") continue;
                slack+=(name=="budget"?512*std::bit_width(n):0);
                if(fast.width()>(name=="budget"?slack:2048)) {
                    log.switched=int(i); break;
                }
                if(name=="budget") slack-=fast.width();
            }
        }
        if(log.switched>=0) {
            quota::Curve c(t.C,t.q); fill(t,ans,cuts,c);
        }
    }
    ans.take=recover(t.q,t.a,cuts);
    return ans;
}

// B9. One full G table. Keep the old high tail, translate one middle
// segment and merge it with that tail. Coincident points are combined.
struct Atom { I y,z; };
Solution sweep(const Data& t,Info& info) {
    ensure(t.C>=t.q);
    Solution ans; ans.prefix.reserve(t.a.size());
    std::vector<I> cuts;
    cuts.reserve(t.a.size());
    std::vector<Atom> x,y;
    I value=0;
    for(auto e:t.a) {
        std::size_t a=0,b=x.size();
        while(a<b && x[a].y<=e.r) ++a;
        I g=e.w;
        while(b>a && x[b-1].y>e.d-t.q) g-=x[--b].z;
        I p=INF;
        y.clear();
        if(g<=0) {
            y.insert(y.end(),x.begin()+a,x.end());
        } else {
            value+=g;
            auto m=b;
            while(m>a && g>x[m-1].z) g-=x[--m].z;
            p=e.r+t.q;
            if(m>a) {
                p=x[m-1].y+t.q;
                x[m-1].z-=g;
            }
            y.insert(y.end(),x.begin()+a,x.begin()+m);
            if(!y.empty() && y.back().z==0) y.pop_back();
            auto emit=[&](I pos,I z) {
                if(!y.empty() && pos==y.back().y) y.back().z+=z;
                else y.push_back({pos,z});
            };
            auto j=b;
            while(j<x.size() && x[j].y<p) { emit(x[j].y,x[j].z); ++j; }
            emit(p,g);
            while(m<b || j<x.size()) {
                if(j==x.size() || (m<b && x[m].y+t.q<=x[j].y)) {
                    emit(x[m].y+t.q,x[m].z); ++m;
                } else { emit(x[j].y,x[j].z); ++j; }
            }
        }
        x.swap(y);
        info.cells=std::max<std::uint64_t>(info.cells,x.size());
        cuts.push_back(p); ans.prefix.push_back(value);
    }
    ans.take=recover(t.q,t.a,cuts);
    return ans;
}

Solution invoke(const Data& t,const S& name,Info& info) {
    if(name=="rank" || name=="direct" || name=="plain") {
        Counts stats;
        auto ans=solve(t.q,t.a,name=="rank",&stats,name!="plain");
        info.cells=stats.node_slots;
        info.extra=stats.row_slots;
        return ans;
    }
    if(name=="short") {
        ensure(t.H>=0);
        shortclock::Solver s(t.q,t.H);
        Solution sol; sol.prefix.reserve(t.a.size()); s.reserve(t.a.size());
        for(auto e:t.a) sol.prefix.push_back(s.add(e.r,e.d,e.w));
        sol.take=s.plan();
        info.cells=s.counters().births; info.extra=s.counters().max_blocks;
        return sol;
    }
    if(name=="list") return sweep(t,info);
    return old(t,name,info);
}

std::uint64_t qualify(const Data& t,const Solution& s,bool cert) {
    ensure(s.take.size()==t.a.size() && s.prefix.size()==s.take.size());
    std::uint64_t hash=1469598103934665603ULL;
    I e=t.a.empty()?0:t.a[0].r, revenue=0;
    for(std::size_t i=0;i<t.a.size();++i) {
        int b=s.take[i]; auto row=t.a[i];
        ensure(b==0 || b==1);
        e=std::max(e,row.r)+t.q*b;
        revenue+=b*row.w;
        ensure(e<=row.d);
        hash=(hash^std::uint64_t(s.prefix[i]))*1099511628211ULL;
        hash=(hash^std::uint64_t(b))*1099511628211ULL;
    }
    ensure(revenue==s.value());
    if(cert) {
        ensure(s.cover.size()<=2*t.a.size());
        std::vector<I> dif(t.a.size()+1);
        I total=0,level=0;
        for(auto [a,c,z]:s.cover) {
            ensure(0<=a && a<=c && c<int(t.a.size()) && z>0);
            dif[a]+=z; dif[c+1]-=z;
            total+=z*std::min<I>(c-a+1,(t.a[c].d-t.a[a].r)/t.q);
        }
        ensure(total==s.value());
        for(std::size_t i=0;i<t.a.size();++i) {
            level+=dif[i]; ensure(level>=t.a[i].w);
        }
    } else ensure(s.cover.empty());
    return hash;
}
static std::uint64_t peak() {
    struct rusage u{};
    ensure(getrusage(RUSAGE_SELF,&u)==0);
#ifdef __APPLE__
    return u.ru_maxrss;
#elif defined(__linux__)
    return 1024ULL*u.ru_maxrss;
#else
    return 0;
#endif
}
static bool certified(const S& name) { return name=="direct" || name=="rank"; }
void cross() {
    std::mt19937_64 rnd(122731);
    int total=0;
    for(int k=0;k<5000;++k) {
        Data t;
        int n=1+rnd()%60; t.q=1+rnd()%20; t.C=t.q+rnd()%50;
        I r=-17;
        std::vector<I> add,w;
        for(int j=0;j<n;++j) {
            r+=rnd()%(k%2?3:60);
            t.a.push_back({r,r+t.C,I(rnd()%(k%3==0?3:100))});
            add.push_back(t.add(j)); w.push_back(t.a.back().w);
        }
        Info info;
        auto ref=invoke(t,"dense",info);
        for(S name:{"avl","sparse","adaptive","budget","list","rank","plain","direct"}) {
            Info own;
            auto x=invoke(t,name,own);
            ensure(x.take==ref.take && x.prefix==ref.prefix);
            qualify(t,x,certified(name));
            ++total;
        }
        auto check=[&](const auto& obj) {
            ensure(obj.value==ref.value());
            ensure(std::equal(ref.take.begin(),ref.take.end(),obj.take.begin(),obj.take.end()));
            ++total;
        };
        check(quota::optimum(t.C,t.q,add,w));
        check(quota::adaptive(t.C,t.q,add,w,true,2));
        check(quota::budgeted(t.C,t.q,add,w,true,1));
    }
    std::cout<<"PASS qualification n_instances=5000 agreements="<<total<<'\n';
}
int main(int argc,char** argv) try {
    if(argc==2 && S(argv[1])=="--check") { cross(); return 0; }
    if(argc!=5) throw std::invalid_argument("usage: bench family n seed method");
    int n=std::stoi(argv[2]); unsigned seed=std::stoul(argv[3]);
    if(n<1 || n>1000000) throw std::invalid_argument("n");
    S family=argv[1],name=argv[4];
    auto t=recipe(family,n,seed);
    Info stats;
    auto base=peak();
    auto start=std::chrono::steady_clock::now();
    auto x=invoke(t,name,stats);
    auto stop=std::chrono::steady_clock::now();
    auto bytes=peak();
    auto digest=qualify(t,x,certified(name));
    std::cout<<family<<','<<n<<','<<seed<<','<<t.q<<','<<t.C<<','<<t.H<<','
             <<name<<','<<std::fixed<<std::setprecision(9)
             <<std::chrono::duration<double>(stop-start).count()<<','<<base<<','<<bytes<<','
             <<x.value()<<','<<digest<<','<<x.cover.size()<<','<<stats.cells<<','
             <<stats.extra<<','<<stats.switched<<'\n';
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
