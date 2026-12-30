#pragma once
// Narrow-shelf algorithm. Runs with one affine profile, no meld, and
// a separate AVL of packed deques. Reuses only the numerical data
// conventions, I/O contract and free-list allocator of the general code.
#include "ww.hpp"

namespace narrowww {
using namespace mixedww;
inline Position offset(Position y,I s) { return {y.num+s*y.den,y.den}; }
inline Line shift(Line l,I s) { return {l.a,l.b-l.a*s}; }

struct Cell {
    Cell *l,*r;    // previous and next
    Position y;    // fixed birth coordinate
    Line base;
    I jump;        // change in translation since predecessor
};
struct Block {
    Block *l,*r;
    Cell *first,*last;
    I front,back;
    Line own,sum;
    I lazy;
    int height,count;
    Position lo() const { return offset(first->y,front); }
    Position hi() const { return offset(last->y,back); }
};
struct Record { I d,whole,high,low; };
struct Stats {
    std::size_t marks=0,pops=0,joins=0,moves=0,partial=0,nonintegral=0;
    std::size_t markSlots=0,blockSlots=0;
    int maxBlocks=0;
};

class Narrow {
    using T=Block*;
    T root=nullptr;
    I q,H,delta,Z=0,rate=-1;
    W bill=0;
    admission::Pool<Cell> cells;
    admission::Pool<Block> blocks;
    std::vector<Record> trace;
    std::vector<W> values;
    Stats stats;
    Budget budget;
    bool stopped=false,finished=false;

    static int h(T t) { return t?t->height:0; }
    static int size(T t) { return t?t->count:0; }
    static Line mass(T t) { return t?t->sum:Line{0,0}; }
    T one(Position y,Line z) {
        if(z.zero()) return nullptr;
        assert(y.num>=0 && y.num<W(q)*y.den && z.a*y.num+z.b*y.den>=0);
        ++stats.marks;
        Cell* p=cells.make({nullptr,nullptr,y,z,0});
        return blocks.make({nullptr,nullptr,p,p,0,0,z,z,0,1,1});
    }
    void clear(T t) {
        if(!t) return;
        clear(t->l); clear(t->r);
        for(Cell* x=t->first;x;) {
            Cell* u=x->r;
            cells.drop(x); x=u; ++stats.pops;
        }
        blocks.drop(t);
    }
    static void move(T t,I d) {
        if(t) {
            t->front+=d; t->back+=d;
            t->own=shift(t->own,d);
            t->sum=shift(t->sum,d);
            t->lazy+=d;
        }
    }
    void push(T t) {
        if(t->lazy) {
            move(t->l,t->lazy);
            move(t->r,t->lazy);
            t->lazy=0;
            ++stats.moves;
        }
    }
    static T link(T l,T t,T r) {
        assert(t->lazy==0);
        t->l=l; t->r=r;
        t->height=1+std::max(h(l),h(r));
        t->count=1+size(l)+size(r);
        t->sum=mass(l)+t->own+mass(r);
        return t;
    }
    T left(T t) {
        push(t); T b=t->r; push(b);
        link(t->l,t,b->l);
        return link(t,b,b->r);
    }
    T right(T t) {
        push(t); T a=t->l; push(a);
        link(a->r,t,t->r);
        return link(a->l,a,t);
    }
    T balance(T t) {
        int d=h(t->l)-h(t->r);
        assert(-2<=d && d<=2);
        if(d==2) {
            if(h(t->l->r)>h(t->l->l)) t->l=left(t->l);
            return right(t);
        }
        if(d==-2) {
            if(h(t->r->l)>h(t->r->r)) t->r=right(t->r);
            return left(t);
        }
        return t;
    }
    T join(T a,T t,T b) {
        if(h(a)>h(b)+1) {
            push(a);
            T c=join(a->r,t,b);
            return balance(link(a->l,a,c));
        }
        if(h(b)>h(a)+1) {
            push(b);
            T c=join(a,t,b->l);
            return balance(link(c,b,b->r));
        }
        return link(a,t,b);
    }
    T removeFirst(T t,T& z) {
        push(t);
        if(!t->l) { z=t; return t->r; }
        T a=removeFirst(t->l,z);
        return balance(link(a,t,t->r));
    }
    T removeLast(T t,T& z) {
        push(t);
        if(!t->r) { z=t; return t->l; }
        T b=removeLast(t->r,z);
        return balance(link(t->l,t,b));
    }
    T pack(T a,T b) {
        if(!a || !b) return a?a:b;
        T x,y;
        a=removeLast(a,x); b=removeFirst(b,y);
        assert(!(y->lo()<x->hi()));
        if(!(offset(x->lo(),delta)<y->hi())) {
            ++stats.joins;
            x->last->r=y->first; y->first->l=x->last;
            y->first->jump=y->front-x->back;
            x->last=y->last; x->back=y->back;
            x->own=x->own+y->own;
            blocks.drop(y);
            return join(a,x,b);
        }
        return join(join(a,x,nullptr),y,b);
    }
    // Blocks are compared by their left endpoints. The last one on
    // the left may retain a suffix on the other side.
    std::pair<T,T> split(T t,I a) {
        if(!t) return {};
        push(t);
        if(t->lo()<Position(a)) {
            auto [x,y]=split(t->r,a);
            return {join(t->l,t,x),y};
        }
        auto [x,y]=split(t->l,a);
        return {x,join(y,t,t->r)};
    }
    Line divide(I alpha,I beta,T& lo,T& hi) {
        (void)beta;
        std::tie(lo,hi)=split(root,alpha);
        root=nullptr;
        Line s=mass(lo);
        if(!lo) return s;
        T t;
        lo=removeLast(lo,t);
        if(t->hi()<Position(alpha)) {
            lo=join(lo,t,nullptr);
            return s;
        }
        // The retained suffix starts at or beyond alpha. Everything
        // removed here lies in the discarded gap, even at equality.
        while(t->lo()<Position(alpha)) {
            assert(!(t->lo()<Position(beta)));
            Cell* x=t->first;
            t->own=t->own+(-shift(x->base,t->front));
            t->first=x->r;
            t->front+=t->first->jump;
            t->first->l=nullptr; t->first->jump=0;
            cells.drop(x); ++stats.pops;
        }
        s=s+(-t->own);
        hi=pack(link(nullptr,t,nullptr),hi);
        return s;
    }
    Position last(T a) {
        while(a->r) { push(a); a=a->r; }
        return a->hi();
    }
    T pop(T a) {
        T t;
        a=removeLast(a,t);
        Cell* z=t->last;
        ++stats.pops;
        if(!z->l) { cells.drop(z); blocks.drop(t); return a; }
        t->own=t->own+(-shift(z->base,t->back));
        t->last=z->l; t->last->r=nullptr;
        t->back-=z->jump;
        cells.drop(z);
        return pack(a,link(nullptr,t,nullptr));
    }
    // Piece [l,r] with row floor fixed. Return the last affordable
    // integer residual and its value at l (relative to the old base).
    std::pair<I,W> piece(T& a,I l,I r,Line s,I f,bool capped) {
        assert(l<=r && (capped || r<=Z));
        W start=s.eval(l);
        if(l>Z || (capped && start>f)) {
            clear(a); a=nullptr;
            return {-1,f};
        }
        if(l==r) { clear(a); a=nullptr; return {r,start}; }
        I e=std::min(Z,r);
        while(a && !(last(a)<Position(e))) a=pop(a);
        if(l<e && s.a) a=pack(one(l,{s.a,-s.a*l}),a);
        if(!capped) return {r,start};
        W limit=f-start;
        Position t(e);
        if(mass(a).eval(e)>limit) {
            while(a && mass(a).above(last(a),limit)) {
                t=last(a);
                a=pop(a);
            }
            Line z=mass(a);
            if(z.above(t,limit)) {
                assert(z.a>0 && z.a<=UNIT && limit>=z.b && limit-z.b<=q*z.a);
                ++stats.partial;
                if((limit-z.b)%z.a) ++stats.nonintegral;
                t=Position(I(limit-z.b),I(z.a));
            }
        } else if(e==r) return {r,start};
        Line z=mass(a);
        assert(!(t<Position(l)) && t<Position(r));
        a=pack(a,one(t,{-z.a,limit-z.b}));
        assert(mass(a).a==0 && mass(a).b==limit);
        return {t.floor(),start};
    }
#ifdef CHECK_STRUCTURE
    void audit(T t,T& prev,Line& acc,Position& y,std::size_t& used) {
        if(!t) return;
        push(t);
        assert(t->sum==mass(t->l)+t->own+mass(t->r));
        assert(t->height==1+std::max(h(t->l),h(t->r)));
        assert(t->count==size(t->l)+size(t->r)+1);
        assert(std::abs(h(t->l)-h(t->r))<=1);
        audit(t->l,prev,acc,y,used);
        assert(!(offset(t->lo(),delta)<t->hi()));
        assert(!prev || offset(prev->lo(),delta)<t->hi());
        assert(t->first && t->last);
        I u=t->front;
        Line z={0,0};
        Cell* p=nullptr;
        for(Cell* c=t->first;c;c=c->r) {
            assert(p==c->l && (p || !c->jump));
            u+=c->jump;
            auto key=offset(c->y,u);
            assert(key.num>=0 && key.den>=1 && key.den<=UNIT && key<Position(Z) && !(key<y));
            if(y<key) assert(acc.a>=0 && acc.a<=UNIT);
            Line f=shift(c->base,u);
            W atom=f.a*key.num+f.b*key.den;
            assert(atom>=0 && (!atom || key.num%key.den==0));
            z=z+f; acc=acc+f; p=c; y=key; ++used;
            // This packed order preserves the bound even between ties.
            assert(acc.a>=0 && acc.a<=UNIT);
        }
        assert(z==t->own && p==t->last && u==t->back);
        prev=t;
        audit(t->r,prev,acc,y,used);
    }
    void gather(T t,I x,Line& v) {
        if(!t) return;
        push(t);
        gather(t->l,x,v);
        I u=t->front;
        for(Cell* c=t->first;c;c=c->r) {
            u+=c->jump;
            if(offset(c->y,u)<Position(x)) v=v+shift(c->base,u);
        }
        gather(t->r,x,v);
    }
#endif
public:
    explicit Narrow(I unit,I bound):q(unit_size(unit)),H(bound),delta(0) {
        if(H<0 || H>=q) throw std::invalid_argument("need 0<=H<q");
        delta=q-H;
    }
    Narrow(const Narrow&)=delete;
    Narrow& operator=(const Narrow&)=delete;
    void reserve(std::size_t n) { trace.reserve(n); values.reserve(n); }
    // Row fields must meet mixedww::validate. The optional charge
    // oracle replaces row.f. It must be nondecreasing integral, start
    // at zero, and have increments at most UNIT on 0..m.
    template<class Charge>
    bool priced(Period row,Charge cost) {
        if(stopped || finished) throw std::logic_error("stream closed");
        Budget checked=budget.checked(q,rate,trace.size(),row);
        auto [d,cap,f,p,h,m]=row;
        (void)f;
        if(cap>H) throw std::invalid_argument("larger than declared bound");
        I next=std::min(cap,Z+q*m-d);
        if(next<0) { stopped=true; return false; }
        I k=d/q,alpha=d-k*q,r=std::min(q,alpha+next);
        I beta=std::max<I>(0,alpha+next-q);
        // Validate sampled totals before subtracting. The caller still
        // guarantees a deterministic, nondecreasing tariff on [0,m].
        auto sample=[&](I j) -> W {
            auto value=cost(j);
            static_assert(std::numeric_limits<decltype(value)>::is_integer &&
                          std::numeric_limits<decltype(value)>::digits<=127);
            W total=value;
            if(total<0 || total>W(j)*UNIT) throw std::invalid_argument("charge total");
            return total;
        };
        W base=sample(k);
        W first=k<m?sample(k+1)-base:0;
        W second=k+1<m?sample(k+2)-base-first:0;
        if(first<0 || second<0 || first>UNIT || second>UNIT)
            throw std::invalid_argument("charge increments");
        budget=checked;
        if(rate>=0 && Z>0) root=pack(one(0,{rate-p,0}),root);
        T lo,hi;
        Line left=divide(alpha,beta,lo,hi);
        auto [acut,height]=piece(hi,alpha,r,left,I(first),k<m);
        I bcut=piece(lo,0,beta,{0,0},I(second),k+1<m).first;
        trace.push_back({d,k,acut,bcut});
        move(hi,-alpha);
        move(lo,q-alpha);
        root=pack(hi,lo);
        bill+=W(d)*p+base+height;
        values.push_back(bill);
        Z=next;
        rate=p+h;
        stats.maxBlocks=std::max(stats.maxBlocks,size(root));
        return true;
    }
    bool append(Period row) {
        return priced(row,[f=row.f](I j) -> W { return W(f)*j; });
    }
    I limit() const { return Z; }
    W value() const { return bill; }
    Result finish() {
        if(finished) throw std::logic_error("already finalized");
        finished=true;
        std::vector<I> result(trace.size());
        I b=0;
        for(int j=int(trace.size());j-->0;) {
            auto [d,k,a,c]=trace[j];
            I x=d+b,r=x-k*q;
            bool wrap=r>q;
            I t=wrap?r-q:r;
            b=t<=(wrap?c:a)?t:0;
            result[j]=x-b;
        }
        if(b) throw std::logic_error("nonzero initial stock");
        return {std::move(values),std::move(result)};
    }
    Stats counts() const {
        Stats s=stats;
        s.markSlots=cells.cells.size(); s.blockSlots=blocks.cells.size();
        return s;
    }
#ifdef CHECK_STRUCTURE
    W at(I b) {
        assert(rate>=0 && b>=0 && b<=Z);
        Line v={0,0};
        gather(root,b,v);
        return bill+v.eval(b)+W(rate)*b;
    }
    void check() {
        T p=nullptr;
        Line z={0,0}; Position y(-1);
        std::size_t used=0;
        audit(root,p,z,y,used);
        assert(z.a>=0 && z.a<=UNIT && z==mass(root));
        assert(size(root)<=2+2*H/delta);
        assert(used+stats.pops==stats.marks && stats.marks<=trace.size()*4);
    }
#endif
};

inline Result solve(I q,const std::vector<Period>& inputs,Stats* stats=nullptr) {
    validate(q,inputs);
    I H=0;
    for(auto s:inputs) H=std::max(H,s.cap);
    Narrow a(q,H);
    a.reserve(inputs.size());
    for(auto row:inputs) if(!a.append(row)) break;
    if(stats) *stats=a.counts();
    return a.finish();
}
} // namespace narrowww
