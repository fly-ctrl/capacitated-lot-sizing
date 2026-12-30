#pragma once
// A different algorithm for adjacent overlap H < q. No integer division,
// coordinate universe, per-key comparison tree or arbitrary meld.
#include "frontier.hpp"  // shared integer input bounds
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <deque>
#include <limits>
#include <stdexcept>
#include <vector>

namespace shortclock {
using I = std::int64_t;
constexpr I INF = std::numeric_limits<I>::max();

struct Cell { Cell *prev, *next; I gap, z; };
struct Block {
    Block *l, *r;
    Cell *first, *last;
    I lo, hi, own, sum, lazy;
    int height, count;
};
struct Trace { I d, p; };
struct Stats {
    std::size_t births=0, joins=0, scans=0, nodes_touched=0;
    int max_blocks=0, max_height=0;
};

class Solver {
    using T=Block*;
    T root=nullptr;
    I q,H,delta,base=-INF,V=0;
    std::deque<Cell> cells;
    std::deque<Block> nodes;
    std::vector<Trace> trace;
    Stats stats;

    static int h(T x) { return x?x->height:0; }
    static int size(T x) { return x?x->count:0; }
    static I mass(T x) { return x?x->sum:0; }

    T single(I y,I z) {
        assert(z>0);
        cells.push_back({nullptr,nullptr,0,z});
        Cell* p=&cells.back();
        nodes.push_back({nullptr,nullptr,p,p,y,y,z,z,0,1,1});
        ++stats.births;
        return &nodes.back();
    }
    static void move(T t,I add) {
        if(t) { t->lo+=add; t->hi+=add; t->lazy+=add; }
    }
    void push(T t) {
        ++stats.nodes_touched;
        if(t->lazy!=0) {
            move(t->l,t->lazy);
            move(t->r,t->lazy);
            t->lazy=0;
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
        assert(x->hi<y->lo);
        if(y->hi-x->lo<=delta) {
            ++stats.joins;
            x->last->next=y->first;
            y->first->prev=x->last;
            y->first->gap=y->lo-x->hi;
            x->last=y->last; x->hi=y->hi; x->own+=y->own;
            return join(a,x,b);
        }
        return join(join(a,x,nullptr),y,b);
    }

    // Split only at block boundaries, by the left endpoint.
    std::pair<T,T> split(T t,I s) {
        if(!t) return {nullptr,nullptr};
        push(t);
        if(t->lo<=s) {
            auto [a,b]=split(t->r,s);
            return {join(t->l,t,a),b};
        }
        auto [a,b]=split(t->l,s);
        return {a,join(b,t,t->r)};
    }
    void dropLeft(T t) {
        ++stats.scans;
        t->own-=t->first->z;
        t->first=t->first->next;
        t->lo+=t->first->gap;
        t->first->gap=0;
        t->first->prev=nullptr;
    }
    // Keep only y<=s. Charge the reversed scan to discarded points.
    T trimHi(T a,I s) {
        if(!a) return nullptr;
        T t; a=removeLast(a,t);
        assert(t->lo<=s);
        while(t->hi>s) {
            ++stats.scans;
            t->own-=t->last->z;
            t->hi-=t->last->gap;
            t->last=t->last->prev;
            t->last->next=nullptr;
        }
        return pack(a,link(nullptr,t,nullptr));
    }
    // Keep only y>s. All blocks to the left of the straddler die.
    T above(T t,I s) {
        auto [a,b]=split(t,s);
        if(!a) return b;
        T last; removeLast(a,last);
        if(last->hi<=s) return b;
        while(last->lo<=s) dropLeft(last);
        return pack(link(nullptr,last,nullptr),b);
    }
    // Retain exactly the last g units of positive mass. Leave the new
    // first block temporarily unpacked, fixing that one junction once.
    T suffix(T t,I g) {
        assert(0<g && g<=mass(t));
        if(g==mass(t)) return t;
        push(t);
        I z=mass(t->r);
        if(g<=z) return suffix(t->r,g);
        if(g>z+t->own) return join(suffix(t->l,g-z-t->own),t,t->r);
        I skip=t->own-(g-z);
        while(skip>=t->first->z) {
            skip-=t->first->z;
            dropLeft(t);
        }
        t->first->z-=skip;
        t->own-=skip;
        return join(nullptr,t,t->r);
    }
    T selected(T t,I g,I r) {
        if(g>mass(t)) return pack(single(r,g-mass(t)),t);
        t=suffix(t,g);
        T a; t=removeFirst(t,a);
        return pack(link(nullptr,a,nullptr),t);
    }
    I first(T t) {
        while(t->l) { push(t); t=t->l; }
        return t->lo;
    }
#ifdef CHECK_STRUCTURE
    void audit(T t,T& prev,std::vector<std::pair<I,I>>& out) {
        if(!t) return;
        push(t);
        assert(t->sum==mass(t->l)+t->own+mass(t->r));
        assert(t->height==std::max(h(t->l),h(t->r))+1);
        assert(t->count==size(t->l)+size(t->r)+1);
        assert(h(t->l)<=h(t->r)+1 && h(t->r)<=h(t->l)+1);
        audit(t->l,prev,out);
        assert(t->lo<=t->hi && t->hi-t->lo<=delta);
        assert(!prev || (prev->hi<t->lo && t->hi-prev->lo>delta));
        assert(t->lo>base && t->hi<=trace.back().d);
        Cell* pred=nullptr;
        I y=t->lo,z=0;
        for(Cell* c=t->first;c;c=c->next) {
            assert(c->prev==pred && (pred?c->gap>0:c->gap==0));
            assert(c->z>0);
            y+=c->gap; z+=c->z; pred=c;
            out.emplace_back(y,c->z);
        }
        assert(z==t->own && y==t->hi && pred==t->last);
        prev=t;
        audit(t->r,prev,out);
    }
#endif
public:
    Solver(I charge,I overlap):q(charge),H(overlap),delta(0) {
        if(H<0 || q<=H || q>admission::LIMIT_X) throw std::invalid_argument("expected 0<=H<q<=10^12");
        delta=q-H;
    }
    Solver(const Solver&)=delete;
    Solver& operator=(const Solver&)=delete;
    void reserve(std::size_t n) { trace.reserve(n); }
    I add(I r,I d,I w) {
        admission::check_event(r,d,w);
        if(trace.size()>=admission::LIMIT_N) throw std::length_error("too many events");
        if(r<base || d<r) throw std::invalid_argument("invalid window or overlap");
        base=std::max(r,d-H);
        I pivot=INF;
        T t=above(root,r);
        if(d<r+q) {
            I before=mass(t);
            t=trimHi(split(t,d).first,d);
            V-=before-mass(t);
            root=above(t,base);
        } else {
            I s=d-q, before=mass(t);
            auto [a,b]=split(t,s);
            // If the last block in a straddled s, its upper part lies at
            // or below s+delta=base, and can only contribute to the toll.
            a=trimHi(a,s);
            b=above(b,base);
            I g=w-(before-mass(a));
            root=b;
            if(g>0) {
                V+=g;
                T moved=selected(a,g,r);
                move(moved,q);
                pivot=first(moved);
                root=pack(b,above(moved,base));
            }
        }
        trace.push_back({d,pivot});
        stats.max_blocks=std::max(stats.max_blocks,size(root));
        stats.max_height=std::max(stats.max_height,h(root));
        return V;
    }
    std::vector<int> plan() const {
        std::vector<int> ans(trace.size());
        I e=INF;
        for(int i=static_cast<int>(trace.size());i-->0;) {
            e=std::min(e,trace[i].d);
            if(e>=trace[i].p) { ans[i]=1; e-=q; }
        }
        return ans;
    }
    const Stats& counters() const { return stats; }
#ifdef CHECK_STRUCTURE
    std::vector<std::pair<I,I>> points() {
        T prev=nullptr;
        std::vector<std::pair<I,I>> out;
        audit(root,prev,out);
        assert(stats.scans+out.size()<=stats.births);
        assert(stats.joins+static_cast<std::size_t>(size(root))<=stats.births);
        return out;
    }
#endif
};
} // namespace shortclock
