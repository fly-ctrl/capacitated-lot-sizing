// Compile only against generated.hpp, an instrumented temporary copy.
// Extra bookkeeping changes byte sizes, so only node counts are reported.
#include "generated.hpp"
#include "../code/frontier.hpp"
#include <bit>
#include <iomanip>
#include <iostream>
using namespace quota;
using namespace quota::detail;
using U=std::uint64_t;
static U seen;

void walk(const Seq& x) {
    if(!x || x->marked) return;
    ++seen; x->marked=true;
    if(!x->l) {
        x->ones=x->total>0; x->runs=x->total==0;
        return;
    }
    walk(x->l); walk(x->r);
    x->ones=x->l->ones+x->r->ones;
    x->runs=x->l->runs+x->r->runs;
    assert(x->total==x->l->total+x->r->total);
    assert(-1<=x->l->height-x->r->height && x->l->height-x->r->height<=1);
}

void measure(int n) {
    Num q=n,C=q*q-q+1;
    U made=0,high=0,live=0,d=0,both=0;
    U ones=0,runs=0;
    {
        assert(Record::live==0);
        Record::made=Record::high=seen=0;
        Curve curve(C,q);
        for(int i=0;i<n;++i) curve.step(i>0,i+1);
        assert(curve.value()==q*(q+1)/2);
        made=Record::made; high=Record::high; live=Record::live;
        walk(curve.D); d=seen;
        ones=curve.D->ones;
        runs=curve.D->runs;
        assert(ones==U(q)*(q+1)/2 && runs==U(n)-2);
        walk(curve.G); both=seen;
        assert(both==live);
    }
    assert(Record::live==0);
    admission::Frontier core(q);
    for(int i=0;i<n;++i) core.append({i,C+i,i+1});
    auto res=core.finish();
    auto cells=core.counts();
    assert(res.value()==q*(q+1)/2);
    U lower=U(n/2)*(1+(std::bit_width(U(n/4))-1)/2);
    assert(d>=lower);
    std::cout<<n<<','<<ones<<','<<runs<<','<<d<<','<<both<<','<<high<<','<<made<<','
             <<lower<<','<<cells.node_slots<<','<<cells.row_slots<<'\n'<<std::flush;
}
int main(int argc,char** argv) {
    int high=(argc==2?std::stoi(argv[1]):16);
    if(high<3 || high>17) return 1;
    std::cout<<"n,D_nonzero,D_zero_runs,live_D,live_DG,peak_DG,allocated_DG,"
             <<"proof_minimum,new_node_slots,new_row_slots\n";
    for(int p=3;p<=high;++p) measure(1<<p);
}
