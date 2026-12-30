// Independent small DP, packed-block integrity and large cross-comparison.
#define CHECK_STRUCTURE
#include "frontier.hpp"
#include "short.hpp"
#ifdef NDEBUG
#error This program requires assertions
#endif
#include <iostream>
#include <random>
#include <string>
using namespace admission;
using V=std::vector<Event>;
static std::uint64_t cases=0,cells=0,steps=0,scans=0,joins=0,births=0;
static int width=0;
void check(I q,I H,const V& a,bool small=true) {
    ++cases;
    shortclock::Solver s(q,H);
    std::vector<I> values;
    std::vector<std::pair<I,I>> dp;
    if(!a.empty()) dp.emplace_back(a[0].r,0);
    for(auto [r,d,w]:a) {
        ++steps;
        auto v=s.add(r,d,w); values.push_back(v);
        if(small) {
            auto jumps=s.points();
            I base=std::max(r,d-H);
            std::vector<std::pair<I,I>> next;
            for(I x=base;x<=d;++x) {
                I z=-INF;
                for(auto [y,c]:dp) {
                    if(y<=x) z=std::max(z,c);
                    if(x>=r+q && y<=x-q) z=std::max(z,c+w);
                }
                I actual=v;
                for(auto [y,m]:jumps) if(x<y) actual-=m;
                assert(actual==z);
                next.emplace_back(x,z);
                ++cells;
            }
            dp.swap(next);
        }
    }
    auto plan=s.plan();
    auto ref=solve(q,a,false);
    assert(values==ref.prefix && plan==ref.take);
    s.points();
    auto c=s.counters();
    assert(c.max_blocks<=2*(H/(q-H)+1)+1);
    width=std::max(width,c.max_blocks);
    scans+=c.scans; joins+=c.joins; births+=c.births;
    assert(c.births<=a.size());
    if(!small) {
        std::cout<<"stress n="<<a.size()<<" q="<<q<<" H="<<H<<" max_blocks="<<c.max_blocks
                 <<" scans="<<c.scans<<" births="<<c.births<<" joins="<<c.joins
                 <<" height="<<c.max_height<<" pushes="<<c.nodes_touched<<'\n';
    }
}
void enumerate(I q,I H,V& a,int n) {
    if(int(a.size())==n) { check(q,H,a); return; }
    I prev=a.empty()?-4:std::max(a.back().r,a.back().d-H);
    for(I i=0;i<=(a.empty()?0:1);++i)
        for(I length=0;length<=q+1;++length)
            for(I w:{0,2,3}) {
                a.push_back({prev+i,prev+i+length,w});
                enumerate(q,H,a,n);
                a.pop_back();
            }
}
int main(int argc,char** argv) {
    bool full=argc>=2 && std::string(argv[1])=="--full";
    V a;
    for(I q=1;q<=4;++q) for(I H=0;H<q;++H) enumerate(q,H,a,full?4:3);
    std::mt19937_64 gen(6837891);
    for(int it=0;it<(full?60000:2000);++it) {
        I q=1+gen()%25,H=gen()%q,n=1+gen()%60,r=-I(gen()%19);
        a.clear();
        for(int i=0;i<n;++i) {
            I d=r+(it%2?I(gen()%(4*q)):q+H-I(gen()%(H+3)));
            d=std::max(r,d);
            I w=I(gen()%49)-2;
            a.push_back({r,d,w});
            r=std::max(r,d-H)+I(gen()%(it%3?2:11));
        }
        check(q,H,a);
    }
    int n=full?100000:5000;
    for(int kind=0;kind<=5;++kind) {
        I q=1'000'000'007,H=kind==0?q/2:q-1;
        I r=0;
        a.clear();
        for(int i=0;i<n;++i) {
            I demand=(kind<=1?1:(kind==2?100:kind==3?I(1+gen()%40000):I(1+gen()%6)));
            if(i>=n/2 && kind>=3) demand=I(gen()%q);
            I d=r+q+H-demand;
            I w=kind==5?I(gen()%1000000):1+i;
            if(kind==4 && i==n/2) { d=r+H-n/2; w=0; }
            if(i==n-1 && kind==0) { d=r+10; w=1; }
            a.push_back({r,d,w});
            r=std::max(r,d-H);
        }
        check(q,H,a,false);
    }
    std::cout<<"PASS cases="<<cases<<" steps="<<steps<<" endpoint_cells="<<cells
        <<" births="<<births<<" scans="<<scans<<" joins="<<joins<<" max_blocks="<<width<<'\n';
}
