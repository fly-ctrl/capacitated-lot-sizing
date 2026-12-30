#pragma once
// Alternative implementation of uniform-charge optimization. Stores only
// positive adjacent differences, sorted by budget coordinate.
#include "quota_curve.hpp"
namespace quota {
class Sparse {
    struct Entry{Num j,z;};
    std::vector<Entry> row,temp;
    Num C,q,total=0,off=0;
    std::size_t first=0;
public:
    Sparse(Num cap,Num charge):C(cap),q(charge){assert(0<q&&q<=C&&C<limit);}
    Num value()const{return total;}
    std::size_t width()const{return row.size()-first;}
    Num at(Num j)const{
        assert(j>=0&&j<=C);
        Num v=total;
        for(auto r=row.size();r>first&&row[r-1].j>off+j;r--)v-=row[r-1].z;
        return v;
    }
    Num step(Num add,Num pay){
        assert(add>=0&&pay>=0&&pay<limit);
        off+=std::min(C,add);
        while(first<row.size()&&row[first].j<=off)first++;
        if(first==row.size()){first=0;row.clear();off=0;}
        if(off>=limit){
            for(auto i=first;i<row.size();i++)row[i].j-=off;
            off=0;
        }
        if(!pay)return C+1;
        Num last=0;
        std::size_t r=row.size();
        while(r>first&&row[r-1].j>off+C-q){
            last+=row[--r].z;
            if(last>=pay)return C+1;
        }
        total+=pay-last;assert(total<limit);
        // The rightmost q-window reaching pay must begin at a positive
        // entry. Moving its right endpoint one step gives the first bid.
        Num p=off+q,amount=last;
        std::size_t l=r,end=row.size();
        while(l>first){
            Num j=row[l-1].j;
            while(end>l&&row[end-1].j>j+q)amount-=row[--end].z;
            Num at_end=end>l&&row[end-1].j==j+q?row[end-1].z:0;
            if(amount-at_end+row[l-1].z>=pay){p=j+q;break;}
            amount+=row[--l].z;
        }
        while(end>l&&row[end-1].j>p)amount-=row[--end].z;
        assert(amount<pay&&off+q<=p&&p<=off+C);
        Num bump=pay-amount;
        std::size_t keep=end;
        if(keep>l&&row[keep-1].j==p)bump+=row[--keep].z;
        temp.clear();temp.insert(temp.end(),row.begin()+first,row.begin()+keep);
        temp.push_back({p,bump});
        for(std::size_t j=l;j<r;j++)temp.push_back({row[j].j+q,row[j].z});
        row.swap(temp);first=0;
        return p-off;
    }
};
}
