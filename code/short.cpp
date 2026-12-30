#include "short.hpp"
#include "io.hpp"
#include <iostream>
#include <string>

using namespace admission;

void display(const std::vector<I>& x) {
    for(I v:x) std::cout<<v<<' ';
    std::cout<<'\n';
}
void run() {
    std::string mode;
    if(!(std::cin>>mode) || (mode!="lots" && mode!="clock"))
        throw std::invalid_argument("expected lots or clock");
    I n=number(std::cin,0,LIMIT_N), q=number(std::cin,1), H=number(std::cin,0);
    bool lots=mode=="lots";
    shortclock::Solver s(q,H);
    I r=lots?0:-INF, E=0, cap=0, fee=0, bound=-INF;
    std::vector<I> prefix,demand;
    for(I i=0;i<n;++i) {
        I a=number(std::cin), b=number(std::cin), w=number(std::cin);
        if(lots) {
            if(a<0 || b<0 || b>H || w<0) throw std::invalid_argument("invalid period");
            r=std::max(r,E-cap);
            cap=b; E+=q-a;
            demand.push_back(a); fee+=w;
        } else {
            if(a<bound) throw std::invalid_argument("overlap or order violation");
            r=a; E=b;
            bound=std::max(a,b-H);
        }
        if(I(prefix.size())==i && r<=E) {
            I value=s.add(r,E,w);
            prefix.push_back(lots?fee-value:value);
        }
    }
    auto bits=s.plan();
    std::vector<I> plan(bits.begin(),bits.end());
    if(lots) {
        I after=0;
        for(int j=static_cast<int>(bits.size());j-->0;) {
            I before=std::max<I>(0,after+demand[j]-(1-bits[j])*q);
            plan[j]=after+demand[j]-before;
            after=before;
        }
        if(after!=0) throw std::logic_error("production infeasible");
    }
    std::cout<<prefix.size()<<'\n'; display(prefix); display(plan);
}

int main(int argc,char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool batch=argc==2 && std::string(argv[1])=="--batch";
    if(!batch && argc!=1) throw std::invalid_argument("usage: short [--batch]");
    do {
        run();
        std::cin>>std::ws;
    } while(batch && !std::cin.eof());
    if(!std::cin.eof()) throw std::invalid_argument("trailing input");
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
