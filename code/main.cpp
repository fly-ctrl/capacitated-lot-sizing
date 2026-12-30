#include "io.hpp"
#include <iostream>
int main(int argc,char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool batch=false, ranked=true;
    for(int j=1;j<argc;++j) {
        std::string arg=argv[j];
        if(arg=="--batch") batch=true;
        else if(arg=="--direct") ranked=false;
        else throw std::invalid_argument("usage: frontier [--direct] [--batch]");
    }
    do {
        auto in=admission::read(std::cin);
        auto out=admission::solve(in.q,in.events,ranked);
        admission::write(std::cout,out);
        std::cin>>std::ws;
    } while(batch && !std::cin.eof());
    if(!std::cin.eof()) throw std::invalid_argument("trailing input");
    return 0;
} catch(const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 1;
}
