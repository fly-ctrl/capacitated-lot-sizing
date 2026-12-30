#pragma once
// Offline, equal indivisible charge, arbitrary nonnegative replenishment.
// C++17, no external dependencies. Inputs, capacity and total reward must
// each be less than 2^60. Keep assertions enabled when checking inputs.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

namespace quota {
using Num=std::int64_t;
constexpr Num limit=Num{1}<<60;
namespace detail {
// Immutable sequence. Leaves are singleton positive values or maximal
// zero runs. Internal joins are allowed to share subtrees, including
// overlapping copies from the same older version.
struct Node;
using Seq=std::shared_ptr<const Node>;
struct Node {
    Seq l,r;
    Num n,total,prefix,suffix;
    int height;
    Node(Num length,Num x):n(length),total(x),prefix(x?0:n),suffix(prefix),height(1){
        assert(n>=1&&x>=0&&(!x||length==1));
    }
    Node(Seq a,Seq b):l(a),r(b),n(a->n+b->n),total(a->total+b->total),
        prefix(a->prefix),suffix(b->suffix),height(1+std::max(a->height,b->height)){
        assert(-1<=a->height-b->height&&a->height-b->height<=1);
        assert(!(a->suffix&&b->prefix));
    }
};
inline Num size(const Seq& x){return x?x->n:0;}
inline Num sum(const Seq& x){return x?x->total:0;}
inline int height(const Seq& x){return x?x->height:0;}
inline Seq zeros(Num n){assert(n>=0);return n?std::make_shared<Node>(n,0):nullptr;}
inline Seq single(Num x){return std::make_shared<Node>(1,x);}
inline Seq inner(Seq a,Seq b){return std::make_shared<Node>(a,b);}
inline Seq rotate(Seq a,Seq b){
    int delta=height(a)-height(b);
    if(delta==2){
        if(height(a->l)>=height(a->r))return inner(a->l,inner(a->r,b));
        auto x=a->r;return inner(inner(a->l,x->l),inner(x->r,b));
    }
    if(delta==-2){
        if(height(b->r)>=height(b->l))return inner(inner(a,b->l),b->r);
        auto x=b->l;return inner(inner(a,x->l),inner(x->r,b->r));
    }
    return inner(a,b);
}
inline Seq link(const Seq& a,const Seq& b){
    if(!a)return b;
    if(!b)return a;
    if(a->height>b->height+1)return rotate(a->l,link(a->r,b));
    if(b->height>a->height+1)return rotate(link(a,b->l),b->r);
    return inner(a,b);
}
inline std::pair<Seq,Seq> cut(const Seq& x,Num n){
    assert(n>=0&&n<=size(x));
    if(n==0)return {nullptr,x};
    if(n==x->n)return {x,nullptr};
    if(x->height==1)return {zeros(n),zeros(x->n-n)};
    if(n<=x->l->n){
        auto [a,b]=cut(x->l,n);return {a,link(b,x->r)};
    }
    auto [a,b]=cut(x->r,n-x->l->n);return {link(x->l,a),b};
}
inline Seq join(const Seq& a,const Seq& b){
    if(!a||!b||!a->suffix||!b->prefix)return link(a,b);
    auto l=cut(a,a->n-a->suffix).first;
    auto r=cut(b,b->prefix).second;
    return link(link(l,zeros(a->suffix+b->prefix)),r);
}
inline Num prefix(const Seq& x,Num n){
    assert(n>=0&&n<=size(x));
    if(!n||!x->total)return 0;
    if(n==x->n)return x->total;
    if(n<=x->l->n)return prefix(x->l,n);
    return sum(x->l)+prefix(x->r,n-x->l->n);
}
struct Hit{Num ordinal,amount,delta;};
inline Hit locate(const Seq& x,Num weight){
    assert(weight>0);
    if(weight>sum(x))return {0,0,weight-sum(x)};
    const Node* p=x.get();Num offset=0;
    while(p->height>1){
        if(sum(p->r)>=weight){offset+=p->l->n;p=p->r.get();}
        else{weight-=sum(p->r);p=p->l.get();}
    }
    assert(p->n==1&&p->total>=weight);
    return {offset+1,p->total,weight};
}
}
class Curve {
    Num cap,unit,total=0;
    detail::Seq D,G;
public:
    Curve(Num capacity,Num cost):cap(capacity),unit(cost){
        assert(0<unit&&unit<=cap&&cap<limit);
        D=detail::zeros(cap);G=detail::zeros(cap-unit);
    }
    Num value()const{return total;}
    Num at(Num debt)const{
        assert(0<=debt&&debt<=cap);
        return total-detail::sum(D)+detail::prefix(D,debt);
    }
    void credit(Num s){
        using namespace detail;
        assert(s>=0);
        if(!s||!sum(D))return;
        if(s>=cap){D=zeros(cap);G=zeros(cap-unit);return;}
        auto keep=cut(D,s).second;
        D=join(keep,zeros(s));
        if(s<cap-unit){
            G=join(cut(G,s).second,cut(cut(D,cap-unit).first,cap-unit-s).second);
        }else{
            G=cut(D,cap-unit).first;
        }
        assert(size(G)==cap-unit&&size(D)==cap);
    }
    // Return the least allowed final debt for which buying beats
    // skipping strictly. cap+1 denotes skip throughout.
    Num bid(Num v){
        using namespace detail;
        assert(v>=0&&v<limit);
        Num old=sum(D)-prefix(D,cap-unit);
        if(v<=old)return cap+1;
        total+=v-old;assert(total<limit);
        auto [t,x,delta]=locate(G,v-old);
        Num p=t+unit;
        auto [pre,tail]=cut(D,p-1);
        auto bump=single(prefix(tail,1)+delta);
        auto copied=cut(cut(D,cap-unit).first,t).second;
        D=join(join(pre,bump),copied);
        auto [a,b]=cut(G,t);
        if(t)a=join(cut(a,t-1).first,single(x-delta));
        G=cut(join(join(a,zeros(unit-1)),join(single(delta),b)),cap-unit).first;
        assert(size(D)==cap&&size(G)==cap-unit&&sum(D)<=total);
        return p;
    }
    Num step(Num add,Num reward){credit(add);return bid(reward);}
};
struct Schedule{Num value;std::vector<std::uint8_t> take;};
inline Schedule optimum(Num cap,Num cost,const std::vector<Num>& add,const std::vector<Num>& pay){
    assert(add.size()==pay.size());
    Curve f(cap,cost);std::vector<Num> p;
    for(std::size_t i=0;i<add.size();i++)p.push_back(f.step(add[i],pay[i]));
    Schedule a{f.value(),std::vector<std::uint8_t>(add.size())};
    Num j=cap;
    for(auto i=add.size();i-->0;){
        if(j>=p[i]){j-=cost;a.take[i]=1;}
        j+=std::min(cap-j,add[i]);
    }
    return a;
}
}
