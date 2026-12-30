// Exhaustive full-or-zero suffix enumeration, independent of the recurrence.
#include "margins.hpp"
#include <iostream>
#include <map>
#include <random>

using namespace wwmarg;

namespace {
std::uint64_t rows = 0, masks = 0, counts = 0, gaps = 0;
void ensure(bool ok) {
    if (!ok) throw std::logic_error("row mismatch");
}

// s is the first period of this suffix. The entering stock is fixed by
// conservation. Simulate forward on unadjusted quantities.
void check_suffix(Index s, Index n, Int q, const std::vector<Period>& input,
                  const std::vector<Int>& costs, const Row& row, bool valid) {
    ++rows;
    Int demand = 0;
    for (Index i = s; i < n; ++i) demand += input[i].d;
    auto evaluate = [&](const std::vector<Int>& production, Index& k, Int& value) {
        value = 0;
        k = 0;
        for (Index i = s; i < n; ++i) {
            if (production[i]) {
                ensure(production[i] == q);
                value += costs[i];
                ++k;
            }
        }
        Int stock = demand-q*k;
        if (stock < 0 || stock > (s ? input[s-1].cap : 0)) return false;
        for (Index i = s; i < n; ++i) {
            stock += production[i]-input[i].d;
            if (stock < 0 || stock > input[i].cap) return false;
        }
        return stock == 0;
    };
    std::map<Index, Int> opt;
    std::vector<Int> production(n);
    for (Index mask = 0; mask < (1 << (n-s)); ++mask) {
        ++masks;
        for (Index i = s; i < n; ++i)
            production[i] = (mask >> (i-s)) & 1 ? q : 0;
        Index k;
        Int value;
        if (evaluate(production, k, value) && (!opt.count(k) || value < opt[k]))
            opt[k] = value;
    }
    ensure(valid == !opt.empty());
    if (!valid) return;
    ensure(row.demand() == demand);
    ensure(row.lo() == opt.begin()->first && row.hi() == opt.rbegin()->first);
    ensure(row.upper_price() == opt.at(row.hi()));
    if (row.hi() > row.lo()) ensure(row.next_price() == opt.at(row.hi()-1));
    std::vector<Int> previous(n);
    for (Index k = row.lo(); k <= row.hi(); ++k) {
        ++counts;
        production.assign(n, 0);
        row.recover(k, q, production);
        Index size;
        Int value;
        ensure(evaluate(production, size, value) && k == size && value == opt.at(k));
        for (Index i = 0; i < n; ++i) ensure(previous[i] <= production[i]);
        previous = production;
        if (k > row.lo() && k < row.hi()) {
            ensure(opt.at(k-1) + opt.at(k+1) >= 2*opt.at(k));
            ++gaps;
        }
    }
}
} // namespace

int main() {
    std::mt19937 rng(1503351);
    constexpr int trials = 2400;
    for (Index rep = 0; rep < trials; ++rep) {
        Index n = 1 + rng()%9;
        Int q = 1 + rng()%5;
        std::vector<Period> input;
        std::vector<Int> costs;
        for (Index i = 0; i < n; ++i) {
            Int d = rep%3 == 0 ? rng()%(3*q) : rng()%(q+1);
            Int cap = rep%3 == 2 ? q*n : rng()%(3*q);
            input.push_back({d, cap, 0, 0, 0});
            costs.push_back(Int(rng()%9)-5);
        }
        Row row;
        bool ok = true;
        for (Index i = n-1; i >= 0; --i) {
            if (ok) ok = row.prepend(i, input[i].d, costs[i], i ? input[i-1].cap : 0, q);
            check_suffix(i, n, q, input, costs, row, ok);
        }
    }
    std::cout << "suffix trials " << trials << " rows " << rows << " masks " << masks
              << " recovered counts " << counts << " convex triples " << gaps << '\n';
}
