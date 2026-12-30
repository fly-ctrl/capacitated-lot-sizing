#pragma once
// One batch per period. Every quantity and price is an integer in the
// caller's units. No stock grid, threshold positions or affine measures.
#include <algorithm>
#include <cstdint>
#include <iterator>
#include <limits>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

namespace wwmarg {
using Int = __int128_t;
using Index = int;

// Keep the symmetric signed range so magnitudes can always be negated.
inline Int exact(Int v, bool overflow) {
    if (overflow || v == std::numeric_limits<Int>::min())
        throw std::overflow_error("signed 127-bit magnitude exceeded");
    return v;
}
inline Int add(Int x, Int y) {
    Int v;
    bool over = __builtin_add_overflow(x, y, &v);
    return exact(v, over);
}
inline Int sub(Int x, Int y) {
    Int v;
    bool over = __builtin_sub_overflow(x, y, &v);
    return exact(v, over);
}
inline Int mul(Int x, Int y) {
    Int v;
    bool over = __builtin_mul_overflow(x, y, &v);
    return exact(v, over);
}

struct Period { Int d, cap, f, p, h; };
struct Result { std::vector<Int> prefix, production; };

// A convex suffix row on k = lo,...,hi. A minimum k-set consists of
// forced periods and the cheapest k-lo optional periods, with ties by ID.
class Row {
    using Entry = std::pair<Int, Index>;
    std::vector<Index> forced;
    std::set<Entry> optional;
    Int demand_ = 0, high_cost_ = 0;
public:
    Index lo() const { return static_cast<Index>(forced.size()); }
    Index hi() const { return lo() + static_cast<Index>(optional.size()); }
    Int demand() const { return demand_; }
    Int upper_price() const { return high_cost_; }
    Int next_price() const {
        if (optional.empty()) throw std::logic_error("missing second last count");
        return sub(high_cost_, optional.rbegin()->first);
    }

    // Prepend a full-or-zero period. The old suffix has already enforced
    // its own entering-stock bound. Only the new entering cap remains.
    // A false return terminates the scan. The row is then discarded.
    bool prepend(Index i, Int d, Int full_cost, Int before_cap, Int q) {
        demand_ = add(demand_, d);
        high_cost_ = add(high_cost_, full_cost);
        optional.emplace(full_cost, i);
        while (mul(hi(), q) > demand_) {
            if (optional.empty()) return false;
            auto last = std::prev(optional.end());
            high_cost_ = sub(high_cost_, last->first);
            optional.erase(last);
        }
        while (sub(demand_, mul(lo(), q)) > before_cap) {
            if (optional.empty()) return false;
            auto first = optional.begin();
            forced.push_back(first->second);
            optional.erase(first);
        }
        return true;
    }

    void recover(Index count, Int q, std::vector<Int>& production) const {
        if (count < lo() || count > hi()) throw std::logic_error("invalid count");
        for (Index i : forced) production.at(i) = q;
        Index rem = count - lo();
        for (const auto& slot : optional) {
            if (rem == 0) break;
            production.at(slot.second) = q;
            --rem;
        }
    }
};

// Independent of adjusted prices, re-evaluate the final plan in original units.
inline void verify(Int q, const std::vector<Period>& data, const Result& ans) {
    if (ans.prefix.size() != ans.production.size() || ans.prefix.size() > data.size())
        throw std::logic_error("length mismatch");
    Int stock = 0, cost = 0;
    for (std::size_t i = 0; i < ans.production.size(); ++i) {
        auto [d, cap, f, p, h] = data.at(i);
        Int made = ans.production.at(i);
        stock = sub(add(stock, made), d);
        if (made < 0 || made > q || stock < 0 || stock > cap)
            throw std::logic_error("infeasible production");
        cost = add(cost, add(made == 0 ? 0 : f, add(mul(p, made), mul(h, stock))));
    }
    if (stock || cost != (ans.prefix.empty() ? 0 : ans.prefix.back()))
        throw std::logic_error("terminal stock or objective mismatch");
}

inline Result solve(Int q, const std::vector<Period>& data) {
    if (q <= 0 || data.size() >= std::size_t(std::numeric_limits<Index>::max()))
        throw std::invalid_argument("invalid capacity or number of periods");
    const Index n = static_cast<Index>(data.size());
    std::vector<Int> price(n), charge(n);
    Int prior_h = 0;
    for (Index i = 0; i < n; ++i) {
        auto [d, cap, f, p, h] = data[i];
        if (d < 0 || cap < 0 || f < 0)
            throw std::invalid_argument("negative demand, stock cap or setup");
        price[i] = sub(p, prior_h);
        if (i && price[i] > price[i-1])
            throw std::invalid_argument("speculative unit prices");
        charge[i] = add(f, mul(q, price[i]));
        prior_h = add(prior_h, h);
    }

    struct Choice { Index start, count; Int first; };
    std::vector<Choice> choice;
    std::vector<Int> best{0};  // adjusted costs of feasible empty-ending prefixes
    Result ans;
    Int constant = 0;
    for (Index t = 1; t <= n; ++t) {
        Row row;
        bool ok = false;
        Int low = 0;
        Choice pick{};
        for (Index s = t-1; s >= 0; --s) {
            // [s+1,t) has only zero or full production and ends empty.
            Int need = add(data[s].d, row.demand());
            Int x = sub(need, mul(q, row.hi()));
            if (x < 0) throw std::logic_error("negative first production");
            auto try_first = [&](Index k, Int amount, Int tail) {
                Int here = amount == 0 ? 0 : add(data[s].f, mul(amount, price[s]));
                Int candidate = add(best.at(s), add(here, tail));
                if (!ok || candidate < low) {
                    ok = true;
                    low = candidate;
                    pick = {s, k, amount};
                }
            };
            if (x <= q) try_first(row.hi(), x, row.upper_price());
            if (x == 0 && row.lo() < row.hi())
                try_first(row.hi()-1, q, row.next_price());
            // An excessive first amount alone is not a reason to stop.
            if (s == 0 || !row.prepend(s, data[s].d, charge[s], data[s-1].cap, q))
                break;
        }
        if (!ok) break;
        best.push_back(low);
        choice.push_back(pick);
        auto& last = data[t-1];
        constant = add(constant, mul(last.d, sub(last.p, price[t-1])));
        ans.prefix.push_back(add(low, constant));
    }

    // Recompute only disjoint winning segments. No quadratic predecessor table.
    ans.production.resize(choice.size(), 0);
    for (Index t = static_cast<Index>(choice.size()); t > 0; ) {
        const auto [s, count, first] = choice.at(t-1);
        Row row;
        for (Index i = t-1; i > s; --i) {
            if (!row.prepend(i, data[i].d, charge[i], data[i-1].cap, q))
                throw std::logic_error("failed to retrace interval");
        }
        row.recover(count, q, ans.production);
        ans.production.at(s) = first;
        t = s;
    }
    verify(q, data, ans);
    return ans;
}
} // namespace wwmarg
