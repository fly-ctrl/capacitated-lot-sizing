#include "narrow.hpp"
#include "intervals.hpp"
#include "io.hpp"
#include <iostream>

using namespace mixedww;

void instance(bool narrow,bool intervals) {
    auto field=[](I hi) { return admission::number(std::cin,0,hi); };
    I n=field(NMAX),q=field(UNIT);
    if(q==0) throw std::invalid_argument("positive batch size required");
    std::vector<Period> data(n);
    for(auto& row:data)
        row={field(SCALE),field(SCALE),field(UNIT),field(UNIT),field(UNIT),field(UNIT)};
    auto s=intervals ? intervalww::solve(q,data) : narrow ? narrowww::solve(q,data) : mixedww::solve(q,data);
    std::cout<<s.prefix.size()<<'\n';
    for(W c:s.prefix) std::cout<<show(c)<<' ';
    std::cout<<'\n';
    for(I v:s.production) std::cout<<v<<' ';
    std::cout<<'\n';
}

int main(int argc,char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool batch=false,narrow=false,intervals=false;
    for(int i=1;i<argc;++i) {
        if(std::string(argv[i])=="--batch") batch=true;
        else if(std::string(argv[i])=="--narrow") narrow=true;
        else if(std::string(argv[i])=="--intervals") intervals=true;
        else throw std::invalid_argument("usage: ww [--narrow|--intervals] [--batch]");
    }
    if(narrow && intervals) throw std::invalid_argument("conflicting methods");
    do {
        instance(narrow,intervals);
        std::cin>>std::ws;
    } while(batch && !std::cin.eof());
    if(!std::cin.eof()) throw std::invalid_argument("trailing input");
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
