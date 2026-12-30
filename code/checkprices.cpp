// Nonuniform marginal batch prices. The exhaustive comparator uses the
// original physical costs with no relaxation or difference formulas.
#define CHECK_STRUCTURE
#include "narrow.hpp"
#include <iostream>
#include <random>

using namespace mixedww;
using Model=std::vector<Period>;
using Fees=std::vector<std::vector<I>>;
static std::uint64_t cases=0,cells=0,steps=0,calls=0,wraps=0,convexCases=0,cutw=0;

Result exact(I q,const Model& in,const Fees& cost,bool narrow) {
    validate(q,in);
    narrowww::Narrow fast(q,q-1);
    std::vector<W> v{0};
    std::vector<W> prefix;
    for(std::size_t i=0;i<in.size();i++) {
        auto [d,H,f,p,h,m]=in[i];
        I z=std::min(H,I(v.size())-1+q*m-d);
        if(narrow) {
            int count=0;
            bool ok=fast.priced(in[i],[&](I j) {
                ++count; ++calls;
                return cost[i].at(j);
            });
            assert(ok==(z>=0) && count<=3);
            fast.check();
        }
        if(z<0) break;
        ++steps;
        if(z+d%q>q) ++wraps;
        constexpr W inf=W(1)<<125;
        std::vector<W> w(z+1,inf);
        for(I b=0;b<I(v.size());++b) {
            for(I g=0;g<=q*m;++g) {
                I end=b+g-d;
                if(end<0 || end>H) continue;
                auto c=v[b]+W(g)*p+W(h)*end+cost[i].at((g+q-1)/q);
                w[end]=std::min(w[end],c);
            }
        }
        for(I e=0;e<=z;++e) {
            ++cells;
            assert(w[e]<inf);
            if(narrow) assert(fast.at(e)==w[e]);
        }
        prefix.push_back(w.front());
        w.swap(v);
    }
    if(!narrow) return {prefix,{}};
    cutw+=fast.counts().nonintegral;
    auto ans=fast.finish();
    assert(ans.prefix==prefix && ans.production.size()==prefix.size());
    return ans;
}
void verify(I q,const Model& in,const Fees& fee,const Result& z) {
    I inv=0;
    W total=0;
    for(std::size_t i=0;i<z.production.size();++i) {
        auto [d,H,f,p,h,m]=in[i];
        I g=z.production[i];
        inv+=g-d;
        total+=W(g)*p+W(h)*inv+fee[i][(g+q-1)/q];
        assert(inv>=0 && inv<=H && g>=0 && g<=m*q);
    }
    assert(inv==0 && total==(z.prefix.empty()?0:z.prefix.back()));
}

Result convex(I q,const Model& in,const Fees& fee) {
    Model expanded;
    std::vector<std::size_t> stops;
    for(std::size_t i=0;i<in.size();++i) {
        auto [d,H,f,p,h,m]=in[i];
        const auto& C=fee[i];
        if(!m) expanded.push_back(in[i]);
        for(I j=1;j<=m;) {
            I u=C[j]-C[j-1];
            if(j>1 && u<C[j-1]-C[j-2]) throw std::invalid_argument("nonconvex");
            I k=j;
            while(k<m && C[k+1]-C[k]==u) ++k;
            bool last=k==m;
            expanded.push_back({last?d:0,last?H:SCALE,u,p,last?h:0,k+1-j});
            j=k+1;
        }
        stops.push_back(expanded.size());
    }
    auto answer=mixedww::solve(q,expanded);
    Result r;
    std::size_t pos=0;
    for(auto end:stops) {
        if(end>answer.prefix.size()) break;
        r.prefix.push_back(answer.prefix[end-1]);
        I g=0;
        while(pos<end) g+=answer.production[pos++];
        r.production.push_back(g);
    }
    return r;
}

void challenge(std::mt19937_64& rng,int mode) {
    auto choose=[&](I cap){return I(rng()%cap);};
    I q=1+choose(19),n=1+choose(17),z=0;
    Model in;
    Fees fee;
    for(int i=0;i<n;i++) {
        I m=choose(9),H=choose((mode==3?5:1)*q);
        I d=choose(z+q*m+1+(choose(20)==1?q:0));
        I p=choose(13),h=13-p;
        in.push_back({d,H,0,p,h,m});
        z=std::max<I>(0,std::min(H,z+q*m-d));
        std::vector<I> c{0};
        I u=choose(7);
        for(int j=0;j<m;j++) {
            if(mode==1) c.push_back((j+1)*u+20);
            else if(mode==2 || mode==3) { u+=choose(4); c.push_back(c.back()+u); }
            else c.push_back(c.back()+choose(57));
        }
        fee.push_back(c);
    }
    auto a=exact(q,in,fee,mode!=3);
    if(mode!=3) verify(q,in,fee,a);
    if(mode==2 || mode==3) {
        auto r=convex(q,in,fee);
        assert(r.prefix==a.prefix);
        verify(q,in,fee,r);
        ++convexCases;
    }
    ++cases;
}

int main(int argc,char** argv) {
    bool full=argc==2 && std::string(argv[1])=="--full";
    std::mt19937_64 rng(5546375);
    for(int i=0;i<(full?120000:2500);i++) challenge(rng,i%4);
    std::cout<<"OK priced "<<cases<<" convex "<<convexCases<<" cells "<<cells
        <<" periods "<<steps<<" chargeProbes "<<calls<<" wraps "<<wraps<<" fractional "<<cutw<<'\n';
}
