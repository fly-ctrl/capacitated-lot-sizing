#pragma once
// Exact non-speculative lot sizing, fixed batch size. Signed density
// jumps coexist with positive atoms. Arithmetic bounds in validate().
#include "frontier.hpp"
#include <string>

namespace mixedww {
using I=std::int64_t;
using W=__int128_t;
using Key=__uint128_t;
constexpr I UNIT=1'000'000'000, SCALE=1'000'000'000'000'000, NMAX=1'000'000;
inline std::string show(W x) {
    // Negating the minimum signed value is undefined. Remainders have
    // magnitude at most 9 even when x is that minimum.
    bool negative=x<0;
    std::string s;
    do {
        int digit=int(x%10);
        s.push_back(char('0'+(negative?-digit:digit)));
        x/=10;
    } while(x);
    if(negative) s.push_back('-');
    std::reverse(s.begin(),s.end());
    return s;
}
struct Period { I d,cap,f,p,h,m; };
inline I unit_size(I q) {
    if(q<=0 || q>UNIT) throw std::invalid_argument("q outside machine range");
    return q;
}
// Used for whole tables (including any infeasible suffix) and to check
// each streamed period before mutating a profile or computing q*m in I.
struct Budget {
    I supply=0,tilt=0;
    Budget checked(I q,I rate,std::size_t n,Period row) const {
        if(n>=NMAX) throw std::length_error("too many periods");
        auto [d,H,f,p,h,m]=row;
        if(d<0 || H<0 || f<0 || p<0 || h<0 || m<0 || d>SCALE || H>SCALE ||
           f>UNIT || p>UNIT || h>UNIT || m>UNIT)
            throw std::invalid_argument("period range");
        if(rate>=0 && rate<p) throw std::invalid_argument("speculative unit costs");
        I added=rate<0?0:rate-p;
        if(added>UNIT-tilt || W(q)*m>SCALE-supply)
            throw std::invalid_argument("cumulative tilt or capacity too large");
        return {supply+q*m,tilt+added};
    }
};
inline void validate(I q,const std::vector<Period>& inputs) {
    unit_size(q);
    if(inputs.size()>NMAX) throw std::invalid_argument("n");
    Budget budget;
    I rate=-1;
    for(std::size_t i=0;i<inputs.size();++i) {
        budget=budget.checked(q,rate,i,inputs[i]);
        rate=inputs[i].p+inputs[i].h;
    }
}
struct Track { I d,pivot,m; };
struct Result { std::vector<W> prefix; std::vector<I> production; };
struct Counts {
    std::uint64_t marks=0,melds=0,partial=0,nonintegral=0,folds=0,cuts=0;
    std::size_t nodes=0,rows=0;
    I max_den=1;
};
struct Position {
    I num,den;
    Position(I a=0,I b=1):num(a),den(b) {}
    Key code() const {
        assert(num>=0 && den>0 && den<=UNIT);
        return (Key(num)<<60)/Key(den);
    }
    I floor() const { return num/den; }
    bool operator<(const Position& z) const { return W(num)*z.den<W(z.num)*den; }
    bool operator==(const Position& z) const { return W(num)*z.den==W(z.num)*den; }
};
// At t, a*t+b is the atom, a is the jump of the density.
struct Line {
    W a,b;
    Line operator+(Line z) const { return {a+z.a,b+z.b}; }
    Line operator-() const { return {-a,-b}; }
    bool zero() const { return !a && !b; }
    bool above(Position x,W v) const { return a*x.num+(b-v)*x.den>0; }
    W eval(I x) const { return a*x+b; }
    bool operator==(const Line&) const = default;
};
struct Node { Node *l,*r; Line sum; Position hi; int bit; };
struct Row { Row *l,*r; Node *cell; I k,lazy; W mass; int height; };
using T=Node*;
using R=Row*;

class Mixed {
    admission::Pool<Node> nodes;
    admission::Pool<Row> rows;
    R root=nullptr;
    I q,pos=0,end=0,rate=-1;
    W bill=0;
    std::vector<Track> trace;
    std::vector<W> values;
    Counts stats;
    Budget budget;
    bool stopped=false,finished=false;
    static Line sum(T t) { return t?t->sum:Line{0,0}; }
    static W weight(R t) { return t?t->mass:0; }
    static int bit(Key x) {
        auto high=std::uint64_t(x>>64);
        if(high) return 63+int(std::bit_width(high));
        return int(std::bit_width(std::uint64_t(x)))-1;
    }
    T event(Position y,Line s) {
        if(s.zero()) return nullptr;
        assert(y.num>=0 && y.num<=W(q)*y.den);
        ++stats.marks;
        return nodes.make({nullptr,nullptr,s,y,-1});
    }
    T join(T t,T x,T y) {
        if(!x || !y) { nodes.drop(t); return x?x:y; }
        assert(x->hi<y->hi && t->bit>x->bit && t->bit>y->bit);
        *t={x,y,x->sum+y->sum,y->hi,t->bit};
        return t;
    }
    T meld(T x,T y) {
        if(!x || !y) return x?x:y;
        ++stats.melds;
        if(x->bit<y->bit) std::swap(x,y);
        Key a=x->hi.code(),b=y->hi.code();
        int d=bit(a^b);
        if(d>x->bit) {
            if(b<a) std::swap(x,y);
            return nodes.make({x,y,x->sum+y->sum,y->hi,d});
        }
        if(x->bit<0) {
            assert(x->hi==y->hi);
            x->sum=x->sum+y->sum;
            nodes.drop(y);
            if(x->sum.zero()) { nodes.drop(x); return nullptr; }
            return x;
        }
        if(x->bit==y->bit) {
            T l=meld(x->l,y->l),r=meld(x->r,y->r);
            nodes.drop(y);
            return join(x,l,r);
        }
        if((b>>x->bit)&1) return join(x,x->l,meld(x->r,y));
        return join(x,meld(x->l,y),x->r);
    }
    void discard(T t) {
        if(!t) return;
        if(t->bit>=0) { discard(t->l); discard(t->r); }
        nodes.drop(t);
    }
    std::pair<T,T> split(T t,Position y) {
        if(!t || t->hi<y) return {t,nullptr};
        if(t->bit<0) return {nullptr,t};
        if(t->l->hi<y) {
            auto [a,b]=split(t->r,y);
            return {join(t,t->l,a),b};
        }
        auto [a,b]=split(t->l,y);
        return {a,join(t,b,t->r)};
    }
    // Close the left piece's density at t and restart it on the right.
    // Split its atom, if any, so that left mass is exactly z.
    std::pair<T,T> seal(T x,T y,Position t,W z) {
        Line l=sum(x);
        Line cap={-l.a,z-l.b};
        x=meld(x,event(t,cap)); y=meld(y,event(t,-cap));
        assert(sum(x).a==0 && sum(x).b==z && sum(y).a==0 && sum(y).b>=0);
        assert((!x || sum(x).b>0) && (!y || sum(y).b>0));
        return {x,y};
    }
    std::pair<T,T> coordinate(T t,I y) {
        if(y<=0) return {nullptr,t};
        if(y>=q) return {t,nullptr};
        auto [l,r]=split(t,y);
        return seal(l,r,y,sum(l).eval(y));
    }
    // First mark whose inclusive mass exceeds z. If the excess is
    // already present before that mark, interpolate on the preceding span.
    Position crossing(T t,W z) {
        assert(z>=0 && z<t->sum.b);
        Line s={0,0};
        while(t->bit>=0) {
            Line a=s+t->l->sum;
            if(a.above(t->l->hi,z)) t=t->l;
            else { s=a; t=t->r; }
        }
        assert((s+t->sum).above(t->hi,z));
        if(!s.above(t->hi,z)) return t->hi;
        ++stats.partial;
        assert(0<s.a && s.a<=UNIT && 0<=z-s.b && z-s.b<W(q)*s.a);
        stats.max_den=std::max(stats.max_den,I(s.a));
        if((z-s.b)%s.a) ++stats.nonintegral;
        return {I(z-s.b),I(s.a)};
    }

    static int height(R t) { return t?t->height:0; }
    // AVL of nonempty period rows. Translation only changes row indices.
    static void inc(R u,I delta) {
        if(u) { u->k+=delta; u->lazy+=delta; }
    }
    static void push(R u) {
        if(u->lazy) {
            inc(u->l,u->lazy); inc(u->r,u->lazy);
            u->lazy=0;
        }
    }
    static R pull(R u) {
        u->height=1+std::max(height(u->l),height(u->r));
        u->mass=weight(u->l)+u->cell->sum.b+weight(u->r);
        return u;
    }
    static R rotateLeft(R x) {
        push(x);
        R y=x->r; push(y);
        x->r=y->l; y->l=pull(x);
        return pull(y);
    }
    static R rotateRight(R x) {
        push(x);
        R y=x->l; push(y);
        x->l=y->r; y->r=pull(x);
        return pull(y);
    }
    static R fix(R x) {
        int h=height(x->l)-height(x->r);
        if(h==2) {
            if(height(x->l->l)<height(x->l->r)) x->l=rotateLeft(x->l);
            return rotateRight(x);
        }
        if(h==-2) {
            if(height(x->r->r)<height(x->r->l)) x->r=rotateRight(x->r);
            return rotateLeft(x);
        }
        return pull(x);
    }
    R add(R u,I k,T x) {
        if(!x) return u;
        assert(x->sum.a==0 && x->sum.b>0);
        if(!u) return rows.make({nullptr,nullptr,x,k,0,x->sum.b,1});
        push(u);
        if(k==u->k) u->cell=meld(u->cell,x);
        else if(k<u->k) u->l=add(u->l,k,x);
        else u->r=add(u->r,k,x);
        return fix(u);
    }
    static R first(R u) {
        while(u) { push(u); if(!u->l) return u; u=u->l; }
        return nullptr;
    }
    static R last(R u) {
        while(u) { push(u); if(!u->r) return u; u=u->r; }
        return nullptr;
    }
    R erase(R u,I k) {
        assert(u);
        push(u);
        if(k==u->k) {
            if(!u->l || !u->r) {
                R child=u->l?u->l:u->r;
                rows.drop(u); return child;
            }
            R next=first(u->r);
            u->k=next->k; u->cell=next->cell;
            u->r=erase(u->r,u->k);
        } else if(k<u->k) u->l=erase(u->l,k);
        else u->r=erase(u->r,k);
        return fix(u);
    }
    T take(R u) {
        T x=u->cell;
        root=erase(root,u->k);
        return x;
    }
    static void advanceAbove(R u,I k,I m) {
        if(!u) return;
        push(u);
        if(u->k>k) {
            u->k+=m;
            inc(u->r,m);
            advanceAbove(u->l,k,m);
        } else advanceAbove(u->r,k,m);
    }

    void density(I a) {
        if(!a) return;
        I x=pos;
        const I y=std::min(end,pos+q);
        while(x<y) {
            I k=x/q,stop=std::min(y,(k+1)*q),l=x-k*q,r=stop-k*q;
            T t=meld(event(l,{a,-W(a)*l}),event(r,{-a,W(a)*r}));
            root=add(root,k,t);
            x=stop;
        }
    }
    // Return the floor of the relative cutoff. All terminal quantities
    // during recovery are integral on this interface.
    I offer(I f,I m) {
        if(!m) return end-pos;
        W w=f;
        if(w>=weight(root)) {
            T x=event(end%q,{0,w-weight(root)});
            root=add(root,end/q,x);
            return end-pos;
        }
        ++stats.cuts;
        R u=root;
        while(true) {
            push(u);
            if(w<weight(u->l)) { u=u->l; continue; }
            w-=weight(u->l);
            if(w<u->cell->sum.b) break;
            w-=u->cell->sum.b;
            u=u->r;
        }
        I k=u->k;
        T row=take(u);
        Position t=crossing(row,w);
        auto [a,b]=split(row,t);
        auto [l,r]=seal(a,b,t,w);
        advanceAbove(root,k,m);
        root=add(root,k,l);
        root=add(root,k+m,r);
        return k*q+t.floor()-pos;
    }
    void demand(I d) {
        pos+=d;
        I b=pos/q,z=pos%q;
        T same=nullptr,far=nullptr;
        while(root) {
            R u=first(root);
            I j=u->k;
            if(j>b) break;
            auto [a,c]=coordinate(take(u),z);
            if(j<b) ++stats.folds;
            bill+=W(b-j+1)*sum(a).b+W(b-j)*sum(c).b;
            far=meld(far,a); same=meld(same,c);
            if(j==b) break;
        }
        root=add(root,b,same);
        root=add(root,b+1,far);
    }
    void truncate() {
        I b=end/q,z=end%q;
        while(root) {
            R u=last(root);
            if(u->k<b) break;
            if(u->k>b) { discard(take(u)); continue; }
            auto [a,c]=coordinate(take(u),z);
            discard(c);
            root=add(root,b,a);
            break;
        }
    }
#ifdef CHECK_STRUCTURE
    void audit(T t,Line& running,Position& prior,I k) const {
        assert(t);
        if(t->bit>=0) {
            assert(t->l && t->r && t->bit>t->l->bit && t->bit>t->r->bit);
            assert(bit(t->l->hi.code()^t->r->hi.code())==t->bit);
            assert(t->sum==t->l->sum+t->r->sum && t->r->hi==t->hi);
            audit(t->l,running,prior,k);
            audit(t->r,running,prior,k);
            return;
        }
        Position mark=t->hi;
        assert(prior<mark && mark.num>=0 && mark.den>0 && mark.den<=UNIT);
        W atomNum=t->sum.a*mark.num+t->sum.b*mark.den;
        assert(atomNum>=0 && atomNum%mark.den==0);
        assert(!atomNum || (mark.num%mark.den==0 && mark.floor()<q));
        W coord=W(k)*q*mark.den+mark.num;
        assert(W(pos)*mark.den<=coord && coord<=W(end)*mark.den);
        if(atomNum) assert(coord<W(end)*mark.den);
        running=running+t->sum;
        assert(0<=running.a && running.a<=UNIT);
        assert(!t->sum.zero() && !t->l && !t->r);
        prior=mark;
    }
    void audit(R t,I& k) {
        if(!t) return;
        push(t); audit(t->l,k);
        assert(t->k>k);
        k=t->k;
        Line running{0,0}; Position p(-1);
        audit(t->cell,running,p,k);
        assert(running.a==0 && running.b>0);
        assert(t->height==std::max(height(t->l),height(t->r))+1);
        assert(std::abs(height(t->l)-height(t->r))<=1);
        assert(weight(t)==running.b+weight(t->l)+weight(t->r));
        audit(t->r,k);
    }
    W evaluate(R t,I x) {
        if(!t) return 0;
        push(t);
        I b=x/q,z=x%q;
        if(t->k>b) return evaluate(t->l,x);
        T a=t->cell;
        Line l{0,0};
        while(a) {
            if(a->hi<Position(z)) { l=l+a->sum; break; }
            if(a->bit<0) break;
            if(a->l->hi<Position(z)) {
                l=l+a->l->sum; a=a->r;
            } else a=a->l;
        }
        return (b-t->k)*t->cell->sum.b+l.eval(z)+evaluate(t->l,x)+evaluate(t->r,x);
    }
#endif
public:
    explicit Mixed(I unit):q(unit_size(unit)) {}
    Mixed(const Mixed&)=delete;
    Mixed& operator=(const Mixed&)=delete;
    void reserve(std::size_t n) { trace.reserve(n); values.reserve(n); }
    bool append(Period row) {
        if(stopped || finished) throw std::logic_error("stream closed");
        Budget next=budget.checked(q,rate,trace.size(),row);
        auto [d,H,f,p,h,m]=row;
        I available=end-pos+m*q-d;
        if(available<0) { stopped=true; return false; }
        budget=next;
        if(rate>=0) density(rate-p);
        I pivot=offer(f,m);
        assert(pivot>=0 && pivot<=end-pos);
        trace.push_back({d,pivot,m});
        demand(d);
        bill+=W(p)*d;
        end=pos+std::min(H,available);
        truncate();
        rate=p+h;
        values.push_back(bill);
        return true;
    }
    I limit() const { return end-pos; }
    W value() const { return bill; }
    Result finish() {
        if(finished) throw std::logic_error("already finalized");
        finished=true;
        std::vector<I> production(trace.size());
        I b=0;
        for(int i=int(trace.size());i-->0;) {
            auto [d,t,m]=trace[i];
            I x=d+b;
            I j=x<=t?0:std::min(m,(x-t+q-1)/q);
            production[i]=std::min(x,j*q);
            b=x-production[i];
        }
        if(b!=0) throw std::logic_error("nonzero initial stock");
        return {std::move(values),std::move(production)};
    }
    Counts counts() const {
        Counts out=stats;
        out.nodes=nodes.cells.size();
        out.rows=rows.cells.size();
        return out;
    }
#ifdef CHECK_STRUCTURE
    W at(I b) {
        assert(rate>=0 && 0<=b && b<=limit());
        return bill+evaluate(root,pos+b)+W(rate)*b;
    }
    void check() {
        I k=-1;
        audit(root,k);
        assert(stats.folds<=trace.size()*6);
        assert(stats.marks<=trace.size()*32);
        assert(nodes.cells.size()<=2*stats.marks);
    }
#endif
};

inline Result solve(I q,const std::vector<Period>& inputs,Counts* stats=nullptr) {
    validate(q,inputs);
    Mixed s(q);
    s.reserve(inputs.size());
    for(auto e:inputs) if(!s.append(e)) break;
    if(stats) *stats=s.counts();
    return s.finish();
}
} // namespace mixedww
