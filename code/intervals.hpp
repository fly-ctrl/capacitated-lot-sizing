#pragma once
// Independent interval DP for the bounded-integer contract of ww.hpp.
// Its ordered structure is a Fenwick tree on pre-sorted (price, period)
// pairs. It uses no stock grid, measure, Bellman cutoff or unit expansion.
#include "ww.hpp"
#include <numeric>

namespace intervalww {
using mixedww::I;
using mixedww::W;
using mixedww::Period;
using mixedww::Result;
struct Counts {
    std::uint64_t starts=0, extensions=0, removedRuns=0;
};
namespace detail {
struct Entry { I count=0; W cost=0; };
struct Item { int start=-1; I tail=0, first=0; };
struct Prices {
    std::vector<W> c;
    std::vector<int> period,rank;
    explicit Prices(std::vector<W> prices):c(std::move(prices)),period(c.size()),rank(c.size()) {
        std::iota(period.begin(),period.end(),0);
        std::sort(period.begin(),period.end(),[&](int i,int j) {
            return c[i]<c[j] || (c[i]==c[j] && i<j);
        });
        for(int a=0;a<int(c.size());++a) rank[period[a]]=a;
    }
};
class Options {
    const Prices& order;
    Counts& cnt;
    int n,version=0;
    std::vector<Entry> tree;
    std::vector<int> stamp;
    std::vector<I> copies;
    I available=0,mandatory=0;
    W fixed=0;
    // One update on a run, addressed by a zero-based price rank.
    void change(int a,I delta) {
        W amount=delta*order.c[order.period[a]];
        available+=delta;
        for(int j=a+1;j<=n;j+=j&-j) {
            if(stamp[j]!=version) {
                tree[j]={}; stamp[j]=version;
            }
            tree[j].count+=delta; tree[j].cost+=amount;
            assert(tree[j].count>=0);
        }
    }
    I cheaper(int rank) const {
        I k=0;
        for(int j=rank;j>0;j-=j&-j)
            if(stamp[j]==version) k+=tree[j].count;
        return k;
    }
    // Find the kth cheapest active copy (one-based k). Compute the
    // prefix price in the same descent, including any partially used run.
    int select(I k,W* bill=nullptr) const {
        assert(k>=1 && k<=available);
        int a=0;
        W cost=0;
        for(int bit=int(std::bit_floor(unsigned(n)));bit;bit>>=1) {
            int j=a+bit;
            if(j<=n && (stamp[j]!=version || tree[j].count<k)) {
                if(stamp[j]==version) {
                    k-=tree[j].count;
                    cost+=tree[j].cost;
                }
                a=j;
            }
        }
        assert(a<n && copies[a]>=k);
        if(bill) *bill=cost+k*order.c[order.period[a]];
        return a;
    }
    void trim(I qty,bool cheap,std::vector<I>* plan,I q) {
        while(qty) {
            int a=select(cheap?1:available);
            int period=order.period[a];
            I used=std::min(qty,copies[a]);
            assert(used>0);
            if(cheap) {
                mandatory+=used;
                fixed+=used*order.c[period];
                if(plan) (*plan)[period]+=used*q;
            }
            copies[a]-=used;
            cnt.removedRuns+=!copies[a];
            qty-=used;
            change(a,-used);
        }
    }
public:
    Options(const Prices& key,Counts& log):order(key),cnt(log),n(int(key.period.size())),
        tree(n+1),stamp(n+1),copies(n) {}
    void clear() {
        ++version;
        available=mandatory=0; fixed=0;
    }
    bool extend(int i,I m,I low,I high,I q,std::vector<I>* plan) {
        ++cnt.extensions;
        if(m) {
            int a=order.rank[i];
            copies[a]=m;
            change(a,m);
        }
        low=std::max(low,mandatory);
        high=std::min(high,mandatory+available);
        if(low>high) return false;
        trim(low-mandatory,true,plan,q);
        trim(mandatory+available-high,false,nullptr,q);
        return true;
    }
    bool evaluate(int i,I low,I high,I& k,W& bill) const {
        low=std::max(low,mandatory);
        high=std::min(high,mandatory+available);
        if(low>high) return false;
        // Only periods strictly after i occur in this suffix. Their
        // ranks exceed rank[i] in a tie, as required by strict inequality.
        k=std::clamp(mandatory+cheaper(order.rank[i]),low,high);
        W optional=0;
        if(k>mandatory) select(k-mandatory,&optional);
        bill=fixed+optional;
        return true;
    }
    void complete(I k,std::vector<I>& plan,I q) {
        if(k<mandatory || k>mandatory+available)
            throw std::logic_error("invalid full-batch count in trace");
        trim(k-mandatory,true,&plan,q);
    }
};
} // namespace detail

inline Result solve(I q,const std::vector<Period>& input,Counts* counter=nullptr) {
    mixedww::validate(q,input);
    std::vector<I> R{0},U{0},v;
    std::vector<W> constant{0},full;
    I L=0;
    for(auto [d,H,f,p,h,m]:input) {
        I r=R.back()+d,u=std::min(r+H,U.back()+q*m);
        if(r>u) break;
        R.push_back(r); U.push_back(u);
        constant.push_back(constant.back()+W(d)*L);
        v.push_back(p-L); L+=h;
        full.push_back(f+W(q)*v.back());
    }
    int n=int(v.size());
    Counts stats;
    detail::Prices prices(std::move(full));
    detail::Options opts(prices,stats);
    std::vector<W> best(n+1);
    std::vector<detail::Item> back(n+1);
    Result result;
    result.prefix.reserve(n); result.production.resize(n);
    auto ceil=[q](I x)->I { return x/q+(x%q>0); }; // C++ truncates toward zero
    auto extend=[&](int i,int t,std::vector<I>* out) {
        return opts.extend(i,input[i].m,ceil(R[t]-U[i]),(R[t]-R[i])/q,q,out);
    };
    for(int t=1;t<=n;++t) {
        opts.clear();
        for(int i=t-1;i>=0;--i) {
            ++stats.starts;
            I demand=R[t]-R[i],need=ceil(demand),k;
            W tail;
            if(opts.evaluate(i,need-input[i].m,demand/q,k,tail)) {
                I x=demand-q*k;
                W b=best[i]+W(need-k)*input[i].f+W(v[i])*x+tail;
                if(back[t].start<0 || b<best[t]) {
                    best[t]=b;
                    back[t]={i,k,x};
                }
            }
            if(i && !extend(i,t,nullptr)) break;
        }
        if(back[t].start<0) throw std::logic_error("reachable prefix has no segment");
        result.prefix.push_back(best[t]+constant[t]);
    }
    for(int t=n;t>0;) {
        auto [s,k,first]=back[t];
        opts.clear();
        for(int i=t-1;i>s;--i)
            if(!extend(i,t,&result.production)) throw std::logic_error("infeasible trace");
        opts.complete(k,result.production,q);
        result.production[s]=first;
        t=s;
    }
    if(counter) *counter=stats;
    return result;
}
} // namespace intervalww
