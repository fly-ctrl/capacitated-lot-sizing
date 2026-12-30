#pragma once
#include "frontier.hpp"
#include <istream>
#include <cctype>
#include <ostream>
#include <string>

namespace admission {
struct Input {
    I q;
    std::vector<Event> events;
};
inline I number(std::istream& in, I lo=-LIMIT_X, I hi=LIMIT_X) {
    I z;
    if(!(in>>z) || z<lo || z>hi) throw std::invalid_argument("integer missing or outside bounds");
    int c=in.rdbuf()->sgetc();
    if(c!=std::char_traits<char>::eof() && !std::isspace(static_cast<unsigned char>(c)))
        throw std::invalid_argument("separate integer fields with whitespace");
    return z;
}
inline Input read(std::istream& in) {
    std::string mode;
    if(!(in>>mode) || (mode!="stock" && mode!="clock" && mode!="jobs"))
        throw std::invalid_argument("expected stock, clock or jobs");
    I n=number(in,0,LIMIT_N);
    Input out{number(in,1),{}};
    I E=mode=="stock"?number(in,0):0;
    I prev=mode=="stock"?0:-INF, last=-INF;
    out.events.reserve(n);
    for(I i=0;i<n;++i) {
        I a=number(in), b=number(in), w=number(in);
        if(mode=="stock") {
            if(a<0) throw std::invalid_argument("negative capacity");
            E+=b;
            a=std::max(prev,E-a);
            b=E;
        }
        if(prev>a || (mode=="jobs" && (last>b || a>b)))
            throw std::invalid_argument("order or window violation");
        if(I(out.events.size())==i && a<=b) out.events.push_back({a,b,w});
        prev=a; last=b;
    }
    return out;
}
inline void write(std::ostream& out,const Solution& ans) {
    out<<ans.prefix.size()<<' '<<ans.value()<<' '<<ans.cover.size()<<'\n';
    for(I x:ans.prefix) out<<x<<' ';
    out<<'\n';
    for(int bit:ans.take) out<<bit<<' ';
    out<<'\n';
    for(auto x:ans.cover) out<<x.a<<' '<<x.c<<' '<<x.z<<'\n';
}
} // namespace admission
