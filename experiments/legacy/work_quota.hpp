#pragma once
// Same integer and assertion contract as quota_curve.hpp. Both input
// vectors remain available; this is an offline value/traceback routine.
#include "sparse_quota.hpp"
namespace quota {
struct WorkReceipt {
    Num value=0;
    // Index at which we reprocess a prefix in the tree, or n if unused.
    std::size_t switch_at=0;
    std::vector<std::uint8_t> take;
};
inline WorkReceipt budgeted(Num cap,Num unit,const std::vector<Num>& add,
                        const std::vector<Num>& pay,bool trace=true,std::size_t bound=512){
    assert(add.size()==pay.size());
    std::size_t n=pay.size(),j=0;
    WorkReceipt result;result.switch_at=n;
    std::uint64_t bits=0,slack=0;
    for(auto x=n;x;x>>=1)bits++;
    assert(n<=100000000&&bound<=1000000);
    std::vector<Num> choice(trace?n:0);
    {
        Sparse fast(cap,unit);
        for(;j<n;j++){
            Num p=fast.step(add[j],pay[j]);
            if(trace)choice[j]=p;
            slack+=bits*bound;
            if(fast.width()>slack){result.switch_at=j;break;}
            slack-=fast.width();
        }
        result.value=fast.value();
    }
    if(j<n){
        Curve safe(cap,unit);
        for(std::size_t t=0;t<n;t++){
            Num p=safe.step(add[t],pay[t]);
            if(trace){
                if(t<=j)assert(choice[t]==p);
                choice[t]=p;
            }
            if(t==j)assert(safe.value()==result.value);
        }
        result.value=safe.value();
    }
    if(trace){
        Num debt=cap;
        result.take.resize(n);
        for(auto t=n;t-->0;){
            if(debt>=choice[t]){result.take[t]=1;debt-=unit;}
            debt+=std::min(add[t],cap-debt);
        }
    }
    return result;
}
}
