#pragma once
// Equal-charge optimization with signed deposits and changing capacity.
// C++20. No recursion proportional to the number of jobs. Inputs must
// satisfy the bounds in io.hpp. See README for the two key encodings.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <deque>
#include <limits>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace admission {
using I = std::int64_t;
using Key = std::uint64_t;
constexpr I INF = std::numeric_limits<I>::max();
constexpr int LIMIT_N = 2'000'000;
constexpr I LIMIT_X = 1'000'000'000'000LL;

// Includes the initial balance as well as LIMIT_N signed deposits.
constexpr I LIMIT_TIME=I(LIMIT_N+1)*LIMIT_X;
struct Event { I r, d, w; };
inline void check_event(I r,I d,I w) {
    if(r < -LIMIT_TIME || d > LIMIT_TIME || d < r || w < -LIMIT_X || w > LIMIT_X)
        throw std::invalid_argument("clock or weight outside machine range");
}
struct Term { int a, c; I z; };
using Bits = std::vector<int>;
struct Solution {
    std::vector<I> prefix;
    Bits take;
    std::vector<Term> cover;
    I value() const { return prefix.empty() ? 0 : prefix.back(); }
};

inline std::pair<I,I> divmod(I x, I q) {
    if(q<=0) throw std::invalid_argument("bad divisor");
    I k=x/q, y=x%q;
    if(y<0) { --k; y+=q; }
    return {k,y};
}

// A free list with stable addresses. No per-merge allocation history.
template<class T> struct Pool {
    Pool()=default;
    Pool(const Pool&)=delete;
    Pool& operator=(const Pool&)=delete;
    std::deque<T> cells;
    T* spare = nullptr;
    T* make(const T& value) {
        if(!spare) {
            cells.push_back(value);
            return &cells.back();
        }
        T* t=spare; spare=t->l;
        *t=value;
        return t;
    }
    void drop(T* x) { x->l=spare; spare=x; }
};

struct Node {
    Node *l, *r;
    Key key;                // leftmost key
    I mass;
    int a;                  // origin of the leftmost key
    int cap;                // pending last cap, also used at leaves
    int bit;                // branching bit, -1 at leaves
};
struct Row {
    Row *l, *r;
    Node* cell;
    I k, lazy, mass;
    int height;
};

struct Counts {
    std::uint64_t meld_calls=0, retirements=0, whole_folds=0, partial_splits=0;
    std::size_t node_slots=0, row_slots=0;
};

inline Bits recover(I q, const std::vector<Event>& events,
                    const std::vector<I>& cut, I end=INF) {
    if(q<=0 || q>LIMIT_X || cut.size()>LIMIT_N || events.size()!=cut.size())
        throw std::invalid_argument("bad traceback shape");
    Bits bits(cut.size());
    for(int i=static_cast<int>(bits.size()); i-->0;) {
        end=std::min(end,events[i].d);
        if(end>=cut[i]) {
            if(end<std::numeric_limits<I>::min()+q) throw std::invalid_argument("bad traceback end");
            bits[i]=1; end-=q;
        }
    }
    return bits;
}

class Frontier {
    using N=Node*;
    using R=Row*;
    Pool<Node> nodes;
    Pool<Row> tree;
    R root=nullptr;
    I q, total=0;
    int step=-1;
    std::vector<I> rem;
    std::vector<Key> code;
    std::vector<Event> data;
    std::vector<I> cuts;
    Solution answer;
    Counts stats;
    int idBits;
    bool finished=false;
    bool certify;

    N leaf(int a,int cap,I mass) {
        assert(mass>0 && a>=0 && a<=step);
        Key key=certify ? (code[a]<<idBits)|static_cast<Key>(step) : code[a];
        return nodes.make({nullptr,nullptr,key,mass,a,cap,-1});
    }
    static I weight(N x) { return x ? x->mass : 0; }
    static I weight(R u) { return u ? u->mass : 0; }
    static int height(R u) { return u ? u->height : 0; }
    static void push(N x) {
        if(x->bit>=0 && x->cap>=0) {
            x->l->cap=x->r->cap=x->cap;
            x->cap=-1;
        }
    }
    // Reuse the old fork, suppressing unary paths.
    N branch(N x, N l, N r) {
        if(!l || !r) { nodes.drop(x); return l?l:r; }
        assert(l->key<r->key && x->bit>l->bit && x->bit>r->bit);
        *x={l,r,l->key,l->mass+r->mass,l->a,-1,x->bit};
        return x;
    }
    // Certificates keep disjoint IDs. The plan-only version coalesces
    // coincident positions and discards their differing provenance.
    // Each nonempty pair consumes a shared virtual trie prefix.
    N meld(N a,N b) {
        if(!a || !b) return a?a:b;
        ++stats.meld_calls;
        if(a->bit<0 && b->bit<0 && a->key==b->key) {
            assert(!certify);
            a->mass+=b->mass; a->cap=-1;
            nodes.drop(b);
            return a;
        }
        assert(!certify || a->key!=b->key);
        if(a->bit<b->bit) std::swap(a,b);
        const int bit=static_cast<int>(std::bit_width(a->key^b->key))-1;
        if(bit>a->bit) {
            if(a->key>b->key) std::swap(a,b);
            return nodes.make({a,b,a->key,a->mass+b->mass,a->a,-1,bit});
        }
        push(a);
        if(a->bit==b->bit) {
            push(b);
            N l=meld(a->l,b->l);
            N r=meld(a->r,b->r);
            nodes.drop(b);
            return branch(a,l,r);
        }
        if((b->key>>a->bit)&1) return branch(a,a->l,meld(a->r,b));
        return branch(a,meld(a->l,b),a->r);
    }
    std::pair<N,N> splitResidue(N x,I z) {
        if(!x || rem[x->a]>z) return {nullptr,x};
        if(x->bit<0) return {x,nullptr};
        push(x);
        if(rem[x->r->a]>z) {
            auto [a,b]=splitResidue(x->l,z);
            return {a,branch(x,b,x->r)};
        }
        auto [a,b]=splitResidue(x->r,z);
        return {branch(x,x->l,a),b};
    }
    // Exactly v mass will move. A cut inside a leaf creates a fresh ID.
    // Do not splice the new ID into its old rank when other keys coincide.
    std::pair<N,N> splitWeight(N x,I v,N& fresh) {
        assert(x && 0<v && v<=x->mass);
        if(v==x->mass) return {nullptr,x};
        if(x->bit<0) {
            ++stats.partial_splits;
            fresh=leaf(x->a,x->cap,v);
            x->mass-=v;
            return {x,nullptr};
        }
        push(x);
        if(v<=x->r->mass) {
            auto [a,b]=splitWeight(x->r,v,fresh);
            return {branch(x,x->l,a),b};
        }
        auto [a,b]=splitWeight(x->l,v-x->r->mass,fresh);
        return {a,branch(x,b,x->r)};
    }
    void retire(N x) {
        if(!x) return;
        if(x->bit<0) {
            ++stats.retirements;
            if(certify && x->cap>=0) answer.cover.push_back({x->a,x->cap,x->mass});
        } else {
            push(x);
            retire(x->l); retire(x->r);
        }
        nodes.drop(x);
    }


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
        u->mass=weight(u->l)+u->cell->mass+weight(u->r);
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
    R add(R u,I k,N x) {
        if(!x) return u;
        if(!u) return tree.make({nullptr,nullptr,x,k,0,x->mass,1});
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
                tree.drop(u); return child;
            }
            R next=first(u->r);
            u->k=next->k; u->cell=next->cell;
            u->r=erase(u->r,u->k);
        } else if(k<u->k) u->l=erase(u->l,k);
        else u->r=erase(u->r,k);
        return fix(u);
    }
    N take(R u) {
        N x=u->cell;
        root=erase(root,u->k);
        return x;
    }
    static void advanceAbove(R u,I k) {
        if(!u) return;
        push(u);
        if(u->k>k) {
            ++u->k;
            inc(u->r,1);
            advanceAbove(u->l,k);
        } else advanceAbove(u->r,k);
    }
    void expire(I k,I z) {
        while(root) {
            R u=first(root);
            if(u->k>k || (u->k==k && rem[u->cell->a]>z)) return;
            if(u->k<k) { retire(take(u)); continue; }
            auto [dead,keep]=splitResidue(take(u),z);
            retire(dead);
            root=add(root,k,keep);
            return;
        }
    }
    I promote(I price,I rk,I rz) {
        if(price<=0) return INF;
        total+=price;
        if(price>weight(root)) {
            N x=leaf(step,-1,price-weight(root));
            inc(root,1);
            root=add(root,rk+1,x);
            return (rk+1)*q+rz;
        }
        R u=root;
        while(true) {
            push(u);
            I right=weight(u->r);
            if(price<=right) { u=u->r; continue; }
            price-=right;
            if(price<=u->cell->mass) break;
            price-=u->cell->mass;
            u=u->l;
        }
        I k=u->k;
        N fresh=nullptr;
        auto [left,right]=splitWeight(take(u),price,fresh);
        right=meld(right,fresh);
        const I p=(k+1)*q+rem[right->a];
        advanceAbove(root,k);
        root=add(root,k,left);
        root=add(root,k+1,right);
        return p;
    }
    void fold(I k,I z) {
        N low=nullptr, high=nullptr;
        while(root) {
            R u=last(root);
            I j=u->k;
            if(j<k) break;
            auto [a,b]=splitResidue(take(u),z);
            // In row k, points at or below z are untouched.
            if(j==k) {
                root=add(root,k,a);
                a=nullptr;
            } else ++stats.whole_folds;
            if(a) {
                total-=(j-k)*a->mass;
                a->cap=step;
                low=meld(low,a);
            }
            if(b) {
                total-=(j-k+1)*b->mass;
                b->cap=step;
                high=meld(high,b);
            }
            if(j==k) break;
        }
        root=add(root,k,low);
        root=add(root,k-1,high);
    }
    void close(R u) {
        if(!u) return;
        close(u->l); close(u->r); retire(u->cell);
        tree.drop(u);
    }

#ifdef CHECK_STRUCTURE
    Key auditCell(N x,I j,std::vector<std::pair<I,I>>& out) {
        assert(x && x->mass>0 && x->a>=0 && x->a<=step);
        if(x->bit<0) {
            assert(!x->l && !x->r && (x->cap<0 || (x->a<=x->cap && x->cap<=step)));
            assert((certify?x->key>>idBits:x->key)==code[x->a]);
            I y=j*q+rem[x->a];
            assert(data.back().r<y && y<=data.back().d);
            assert(y>=data[x->a].r && (y-data[x->a].r)%q==0);
            if(x->cap>=0) assert(y>=data[x->cap].d-q+1);
            out.emplace_back(y,x->mass);
            return x->key;
        }
        assert(x->l && x->r && x->bit>x->l->bit && x->bit>x->r->bit);
        assert(x->a==x->l->a && x->key==x->l->key && x->mass==x->l->mass+x->r->mass);
        assert(int(std::bit_width(x->l->key^x->r->key))==1+x->bit);
        push(x);
        Key l=auditCell(x->l,j,out);
        assert(l<x->r->key);
        return auditCell(x->r,j,out);
    }
    void auditTree(R u,I& prev,std::vector<std::pair<I,I>>& out) {
        if(!u) return;
        push(u);
        auditTree(u->l,prev,out);
        assert(u->k>prev);
        prev=u->k;
        assert(u->height==1+std::max(height(u->l),height(u->r)));
        assert(height(u->l)<=1+height(u->r) && height(u->r)<=1+height(u->l));
        assert(u->mass==u->cell->mass+weight(u->l)+weight(u->r));
        auditCell(u->cell,u->k,out);
        auditTree(u->r,prev,out);
    }
#endif

public:
    explicit Frontier(I unit,int id_bits=21,bool emit=true) : q(unit), idBits(id_bits), certify(emit) {
        if(q<=0 || q>LIMIT_X || idBits<1 || idBits>21)
            throw std::invalid_argument("charge or ID bits");
    }
    Frontier(const Frontier&)=delete;
    Frontier& operator=(const Frontier&)=delete;
    void reserve(std::size_t n) {
        data.reserve(n); rem.reserve(n); code.reserve(n); cuts.reserve(n);
        answer.prefix.reserve(n);
    }
    I append(Event e) { return appendRanked(e,-1); }
private:
    // Only solve() supplies ranks, so user input cannot forge a sort order.
    friend Solution solve(I,const std::vector<Event>&,bool,Counts*,bool);
    I appendRanked(Event e,I rank) {
        check_event(e.r,e.d,e.w);
        if(finished || (!data.empty() && data.back().r>e.r))
            throw std::invalid_argument("bad clock or finalized state");
        if(step+1>=LIMIT_N || step+1>=(1<<idBits)) throw std::length_error("too many events");
        ++step;
        auto [rk,rz]=divmod(e.r,q);
        auto [dk,dz]=divmod(e.d,q);
        data.push_back(e);
        rem.push_back(rz);
        code.push_back(Key(rank<0 ? rz : rank));
        expire(rk,rz);
        cuts.push_back(promote(e.w,rk,rz));
        fold(dk,dz);
        expire(rk,rz);
        answer.prefix.push_back(total);
        assert(total>=0);
        return total;
    }
public:
    I lastCut() const {
        if(cuts.empty()) throw std::logic_error("no event");
        return cuts.back();
    }
#ifdef CHECK_STRUCTURE
    std::vector<std::pair<I,I>> audit() {
        I p=-INF;
        std::vector<std::pair<I,I>> terms;
        auditTree(root,p,terms);
        assert(stats.retirements+terms.size()<=data.size());
        assert(stats.whole_folds<=3*data.size());
        return terms;
    }
#endif
    Solution finish() {
        if(finished) throw std::logic_error("already finalized");
        finished=true;
        close(root);
        root=nullptr;
        answer.take=recover(q,data,cuts);
        if(!certify) return std::move(answer);
        std::vector<I> delta(data.size()+1);
        for(auto x:answer.cover) {
            delta[x.a]+=x.z;
            delta[x.c+1]-=x.z;
        }
        I level=0;
        for(int i=0;i<=step;++i) {
            level+=delta[i];
            if(level<data[i].w) answer.cover.push_back({i,i,data[i].w-level});
        }
        assert(answer.cover.size()<=2*data.size());
        return std::move(answer);
    }
    Counts counts() const {
        auto s=stats;
        s.node_slots=nodes.cells.size();
        s.row_slots=tree.cells.size();
        return s;
    }
};

inline Solution solve(I q,const std::vector<Event>& events,
                      bool ranked=true,Counts* counts=nullptr,bool certify=true) {
    if(events.size()>LIMIT_N || q<=0 || q>LIMIT_X) throw std::invalid_argument("input size");
    int bits=ranked?std::max(1,int(std::bit_width(events.size()))):21;
    Frontier run(q,bits,certify);
    run.reserve(events.size());
    if(ranked) {
        std::vector<I> grid;
        grid.reserve(events.size());
        for(auto e:events) grid.push_back(divmod(e.r,q).second);
        std::sort(grid.begin(),grid.end());
        grid.erase(std::unique(grid.begin(),grid.end()),grid.end());
        for(auto e:events) {
            I r=divmod(e.r,q).second;
            run.appendRanked(e,std::lower_bound(grid.begin(),grid.end(),r)-grid.begin());
        }
    } else {
        for(auto e:events) run.append(e);
    }
    auto ans=run.finish();
    if(counts) *counts=run.counts();
    return ans;
}
} // namespace admission
