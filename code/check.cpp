// Full-cell oracle, expression-independent proof checking, differential tests.
#define CHECK_STRUCTURE
#include "frontier.hpp"
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <iostream>
#include <map>
#include <random>
#include <string>
using namespace admission;
using V=std::vector<Event>;
using Table=std::map<I,I>;

static std::uint64_t cases=0,cells=0,updates=0,atoms=0,covers=0,expansions=0;
static I best(const Table& f,I t) {
    I v=-INF;
    for(auto [s,w]:f) if(s<=t) v=std::max(v,w);
    return v;
}
static void checkWitness(I q,const V& a,const Solution& s) {
    assert(s.prefix.size()==a.size() && s.take.size()==a.size());
    assert(s.cover.size()<=2*a.size());
    I v=0, t=a.empty()?0:a.front().r;
    for(std::size_t i=0;i<a.size();++i) {
        assert(s.take[i]==0 || s.take[i]==1);
        v+=a[i].w*s.take[i];
        t=std::max(t,a[i].r)+q*s.take[i];
        assert(t<=a[i].d);
    }
    assert(v==s.value());
    std::vector<I> prices(a.size());
    I cost=0;
    for(auto [l,r,z]:s.cover) {
        assert(0<=l && l<=r && r<int(a.size()) && z>0);
        cost+=z*std::min<I>(r-l+1,(a[r].d-a[l].r)/q);
        for(int i=l;i<=r;++i) prices[i]+=z;
    }
    assert(cost==v);
    for(std::size_t i=0;i<a.size();++i) assert(prices[i]>=a[i].w);
    ++covers;
}

static void compare(I q,const V& a) {
    ++cases;
    Frontier run(q);
    std::vector<I> values;
    Table f;
    if(!a.empty()) f[a[0].r]=0;
    for(auto [r,d,w]:a) {
        ++updates;
        I v=run.append({r,d,w});
        auto list=run.audit();
        atoms+=list.size();
        Table g;
        for(auto [s,p]:f) for(int x=0;x<=1;++x) {
            I u=std::max(s,r)+x*q;
            if(u<=d) {
                auto [it,added]=g.emplace(u,p+x*w);
                if(!added) it->second=std::max(it->second,p+x*w);
            }
        }
        assert(!g.empty());
        values.push_back(best(g,d));
        assert(v==values.back());
        for(I j=r;j<=d;++j) {
            ++cells;
            I val=v;
            for(auto [y,z]:list) if(y>j) val-=((y-j+q-1)/q)*z;
            assert(val==best(g,j));
            bool buy=j>=r+q && best(f,j-q)+w>best(f,j);
            assert((j>=run.lastCut())==buy);
        }
        f.swap(g);
    }
    auto direct=run.finish();
    assert(direct.prefix==values);
    checkWitness(q,a,direct);
    auto stats=run.counts();
    expansions+=stats.whole_folds;
    assert(stats.node_slots<=2*a.size() && stats.row_slots<=a.size());
    assert(stats.meld_calls<=650*a.size());
    auto ranked=solve(q,a);
    assert(ranked.prefix==values && ranked.take==direct.take);
    checkWitness(q,a,ranked);
    auto plain=solve(q,a,false,nullptr,false);
    assert(plain.prefix==values && plain.take==direct.take && plain.cover.empty());
}

static void enumerate(I q,V& a,int n) {
    if(int(a.size())==n) { compare(q,a); return; }
    I prev=a.empty()?-3:a.back().r;
    for(I h=0;h<=(a.empty()?0:2);++h)
        for(I width=0;width<=3;++width)
            for(I w:{0,1,3}) {
                a.push_back({prev+h,prev+h+width,w});
                enumerate(q,a,n);
                a.pop_back();
            }
}

static void stress(int n,int kind) {
    I q=kind==0?1:1000003;
    V a;
    Frontier run(q);
    std::mt19937_64 gen(88183+kind);
    for(int i=0;i<n;++i) {
        I r=kind==0?0:(kind==1?i:(kind==2?i/3:i*q/13));
        I d=r+n*q;
        if(kind==2 && i%777==0) d=r;
        if(kind==3) d=r+q*23+q/2;
        I w=(kind==0 || kind==1)?i+1:I(1+gen()%100000);
        a.push_back({r,d,w});
        run.append(a.back());
        if((i&(i+1))==0 || i==n-1) run.audit();
    }
    auto direct=run.finish();
    auto s=run.counts();
    assert(s.node_slots<=2*a.size() && s.row_slots<=a.size());
    auto ranked=solve(q,a);
    assert(ranked.prefix==direct.prefix && ranked.take==direct.take);
    auto plain=solve(q,a,false,nullptr,false);
    assert(plain.prefix==direct.prefix && plain.take==direct.take);
    if(kind<=1) assert(direct.value()==I(n)*(n+1)/2);
    if(n<=4000) checkWitness(q,a,direct);
    std::cout<<"stress "<<kind<<" n "<<n<<" slots "<<s.node_slots<<" rows "<<s.row_slots
             <<" full-row folds "<<s.whole_folds<<" trie overlaps "<<s.meld_calls
             <<" final "<<direct.value()<<'\n';
}

int main(int argc,char** argv) {
    bool full=argc==2 && std::string(argv[1])=="--full";
    V a;
    compare(1,a);
    for(I q=1;q<=3;++q) enumerate(q,a,full?4:3);
    std::cout<<"exhaustive "<<cases<<" (includes empty)\n"<<std::flush;
    std::mt19937_64 gen(10072718);
    for(int t=0;t<(full?120000:5000);++t) {
        I q=gen()%13+1, n=gen()%32+1;
        I r=-20,d=-20;
        a.clear();
        for(int i=0;i<n;++i) {
            r+=gen()%(t%3==0?2:10);
            d=(t%2==0?r:std::max(r,d))+gen()%(t%2==0?41:7);
            a.push_back({r,d,I(gen()%(t%5?100:4))-1});
        }
        compare(q,a);
    }
    std::cout<<"cases "<<cases<<" updates "<<updates<<" cells with cut "<<cells
             <<" live labels checked "<<atoms<<" full-row folds "<<expansions
             <<" certificates "<<covers<<'\n'<<std::flush;
    for(int kind=0;kind<4;++kind) stress(full?100000:3000,kind);
    std::cout<<"PASS\n";
}
