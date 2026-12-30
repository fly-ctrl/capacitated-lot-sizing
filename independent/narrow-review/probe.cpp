// audit.py creates a temporary copy of narrow.hpp with fields exposed
// and counters at method entry. No algorithmic branch is changed.
#include "exposed.hpp"
#include <iostream>
#include <random>
#include <vector>

using namespace narrowww;
using Rows = std::vector<Period>;
using Count = std::uint64_t;
struct Event { Position y; Line line; };
Count snapshots=0, ties=0, negativeJumps=0, maxDen=1, maxLazy=0;
Count burst=0, maxHeight=0, maxNodes=0, maxInBlock=0, calls=0, cases=0;
Count narrowAtoms=0, maxTotal=0, maxAbsLink=0;
void absorb(Count& old, Count value) { old=std::max(old,value); }

struct Snapshot {
    I q,H,Z,delta,S;
    Position last{-1}, prevBlock{-1};
    Line running{0,0};
    std::vector<Event> events;
    Snapshot(I unit,I cap,I z,I slope):q(unit),H(cap),Z(z),delta(unit-cap),S(slope) {}

    // Read pending lazy tags as a stack, without pushing them during an append.
    void scan(Block *t,I carry=0) {
        if(!t) return;
        assert(std::abs(t->front)<=q && std::abs(t->back)<=q && std::abs(t->lazy)<=q);
        absorb(maxLazy,std::abs(t->lazy));
        assert(t->count==1+Narrow::size(t->l)+Narrow::size(t->r));
        assert(t->height==1+std::max(Narrow::h(t->l),Narrow::h(t->r)));
        assert(std::abs(Narrow::h(t->l)-Narrow::h(t->r))<=1);
        assert(t->sum==shift(Narrow::mass(t->l)+Narrow::mass(t->r),t->lazy)+t->own);
        scan(t->l,carry+t->lazy);
        Position lo=offset(t->lo(),carry), hi=offset(t->hi(),carry);
        assert(!(offset(lo,delta)<hi));
        assert(prevBlock.num<0 || offset(prevBlock,delta)<hi);
        prevBlock=lo;
        Line own{0,0};
        Cell *prev=nullptr;
        I translation=t->front+carry;
        int number=0;
        for(Cell *c=t->first;c;c=c->r) {
            assert(c->l==prev && (prev || !c->jump));
            assert(std::abs(c->jump)<=2*q);
            absorb(maxAbsLink,std::abs(c->jump));
            translation+=c->jump;
            assert(std::abs(translation)<=q);
            auto y=offset(c->y,translation);
            assert(y.num>=0 && y<Position(Z) && !(y<last));
            assert(y.den>0 && y.den<=std::max<I>(1,S));
            absorb(maxDen,y.den);
            if(y==last) ++ties;
            Line here=shift(c->base,translation);
            W atom=here.a*y.num+here.b*y.den;
            assert(atom>=0 && atom%y.den==0 && (atom==0 || y.num%y.den==0));
            assert(-S<=here.a && here.a<=S);
            if(atom) ++narrowAtoms;
            if(here.a<0) ++negativeJumps;
            running=running+here;
            // Deliberately stronger than checking only after each tie group.
            assert(0<=running.a && running.a<=S);
            events.push_back({y,here});
            own=own+here;
            last=y; prev=c;
            ++number;
        }
        absorb(maxInBlock,number);
        assert(t->first && t->last==prev && translation==t->back+carry);
        assert(own==shift(t->own,carry));
        scan(t->r,carry+t->lazy);
    }
};

void run(I q,const Rows& data,bool emit) {
    ++cases;
    validate(q,data);
    I H=0;
    for(auto r:data) H=std::max(H,r.cap);
    Narrow s(q,H);
    Count before=probeCalls;
    I prior=-1,S=0;
    for(std::size_t i=0;i<data.size();++i) {
        auto r=data[i];
        auto old=s.counts();
        bool ok=s.append(r);
        if(!ok) break;
        if(prior>=0) S+=prior-r.p;
        prior=r.p+r.h;
        auto now=s.counts();
        absorb(burst,now.pops-old.pops);
        absorb(maxHeight,Narrow::h(s.root));
        absorb(maxNodes,Narrow::size(s.root));
        assert(now.marks<=4*(i+1) && now.pops<=now.marks);
        assert(now.blockSlots<=std::size_t(6+2*H/(q-H)));
        assert(now.markSlots<=now.marks);
        assert(Narrow::size(s.root)<=1+2*H/(q-H));
        if(emit || std::has_single_bit(i+1) || i+2>=data.size()) {
            ++snapshots;
            Snapshot a(q,H,s.limit(),S);
            a.scan(s.root);
            assert(a.events.size()==now.marks-now.pops);
            assert(a.running==Narrow::mass(s.root));
            absorb(maxTotal,a.events.size());
            if(emit) {
                auto record=s.trace.back();
                std::cout<<"R "<<s.limit()<<' '<<show(s.value())<<' '<<prior<<' '
                    <<record.whole<<' '<<record.high<<' '<<record.low<<' '<<a.events.size();
                for(auto m:a.events) std::cout<<' '<<m.y.num<<' '<<m.y.den<<' '
                    <<show(m.line.a)<<' '<<show(m.line.b);
                std::cout<<'\n';
            }
        }
    }
    calls+=probeCalls-before;
    auto ans=s.finish();
    auto ref=mixedww::solve(q,data);
    assert(ans.prefix==ref.prefix && ans.production==ref.production);
    I stock=0;
    W cost=0;
    for(std::size_t i=0;i<ans.prefix.size();++i) {
        I x=ans.production[i];
        auto r=data[i];
        stock+=x-r.d;
        assert(stock>=0 && stock<=r.cap && x>=0 && x<=q*r.m);
        cost+=W(x)*r.p+W(stock)*r.h+W((x+q-1)/q)*r.f;
    }
    assert(stock==0 && (ans.prefix.empty() || cost==ans.prefix.back()));
    if(emit) std::cout<<"E "<<ans.prefix.size()<<'\n';
}

void extreme() {
    // A thin geometric band can still contain a linear number of coincident marks.
    for(I length:{32,256,2048}) {
        I q=11,H=5;
        Rows a;
        for(I i=0;i<length;i++) a.push_back({0,H,1+i*q,0,1,1});
        a.push_back({1,H,1,0,0,1});
        run(q,a,false);
        // Strict parameter growth. Each successive mark is one unit away.
        q=3*length+7; H=q-1;
        Rows b;
        for(I i=0;i<length;i++) b.push_back({1,H,2*i+1,0,0,1});
        run(q,b,false);
    }
    // A fractional threshold 1/10^9. It must survive as a rational mark.
    run(UNIT,{{0,UNIT-1,0,0,UNIT,1},{0,UNIT-1,1,0,0,1}},false);
    run(1,Rows(24,{UNIT,0,UNIT,UNIT,0,UNIT}),false);
    run(UNIT,{{SCALE,UNIT-1,UNIT,UNIT,0,SCALE/UNIT}},false);
    run(UNIT,{{UNIT,UNIT-1,0,0,1,2},{UNIT-1,UNIT-1,UNIT,0,UNIT-1,1},
              {UNIT-1,UNIT-1,1,0,0,2}},false);
    // Nontrivial wrap, zero batches, wide and narrow geometric bands.
    std::mt19937_64 rng(1503387);
    for(I gap:{1,2,5,511,999}) {
        I q=1000,H=q-gap;
        for(int j=0;j<10;++j) {
            Rows a;
            I z=0;
            for(int i=0;i<384;++i) {
                I m=i%17==0 ? 0 : 1+I(rng()%5);
                I d=I(rng()%(z+m*q+1));
                I cap=i%13==12 ? I(rng()%(H+1)) : H;
                I f=I(rng()%(12*q));
                a.push_back({d,cap,f,0,I(rng()%4),m});
                z=std::min(cap,z+m*q-d);
            }
            run(q,a,false);
        }
    }
    bool rejected=false;
    try { (void)narrowww::solve(1,{{1,1,0,0,0,1}}); }
    catch(const std::invalid_argument&) { rejected=true; }
    assert(rejected);
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    I q;
    int n;
    while(std::cin>>n>>q) {
        Rows data(n);
        for(auto& r:data)
            std::cin>>r.d>>r.cap>>r.f>>r.p>>r.h>>r.m;
        assert(std::cin);
        run(q,data,true);
    }
    extreme();
    std::cout<<"A cases "<<cases<<" snapshots "<<snapshots<<" ties "<<ties
             <<" descending_jumps "<<negativeJumps<<" positive_atoms "<<narrowAtoms
             <<" max_den "<<maxDen<<" max_lazy "<<maxLazy<<" max_link "<<maxAbsLink
             <<" max_marks "<<maxTotal<<" max_block_load "<<maxInBlock
             <<" max_blocks "<<maxNodes<<" max_height "<<maxHeight
             <<" max_retired_in_one_append "<<burst<<" method_entries "<<calls<<'\n';
}
