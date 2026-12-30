// Build: c++ -std=c++20 -O2 margins.cpp -o margins
// Input: n q, then n rows of demand cap setup unit holding.
// Output: length, all empty-ending prefix costs, one production vector.
#include "margins.hpp"
#include <iostream>
#include <string>
#include <string_view>

namespace {
using namespace wwmarg;

Int integer(std::string_view s) {
    bool neg = !s.empty() && s.front() == '-';
    if (neg || (!s.empty() && s.front() == '+')) s.remove_prefix(1);
    if (s.empty()) throw std::invalid_argument("missing digits");
    Int v = 0;
    for (char c : s) {
        if (c < '0' || c > '9') throw std::invalid_argument("expected integer or a/b");
        v = add(mul(v, 10), c-'0');
    }
    return neg ? -v : v;
}

Int gcd(Int a, Int b) {
    if (a < 0) a = -a;
    while (b) {
        Int z = a % b;
        a = b;
        b = z;
    }
    return a;
}

std::string token() {
    std::string s;
    if (!(std::cin >> s)) throw std::invalid_argument("missing token");
    return s;
}

struct Rat {
    Int num, den;
    explicit Rat(Int& scale) {
        std::string s = token();
        auto slash = s.find('/');
        num = integer(std::string_view(s).substr(0, slash));
        den = slash == s.npos ? 1 : integer(std::string_view(s).substr(slash+1));
        if (den <= 0) throw std::invalid_argument("nonpositive denominator");
        Int g = gcd(num, den);
        num /= g;
        den /= g;
        scale = mul(scale/gcd(scale, den), den);
    }
    Int scaled(Int scale) const { return mul(num, scale/den); }
};

std::string decimal(Int x) {
    if (x < 0) return "-" + decimal(-x);
    std::string s;
    do {
        s.push_back(char('0'+x%10));
        x /= 10;
    } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

void display(const std::vector<Int>& values, Int scale) {
    bool first = true;
    for (Int x : values) {
        if (!first) std::cout << ' ';
        Int g = gcd(x, scale);
        std::cout << decimal(x/g);
        if (scale != g) std::cout << '/' << decimal(scale/g);
        first = false;
    }
    std::cout << '\n';
}

void run() {
    std::string s = token();
    Int n = integer(s == "ww" ? token() : s);
    if (n < 0 || n >= std::numeric_limits<Index>::max())
        throw std::invalid_argument("invalid number of periods");
    Int quantities = 1, prices = 1;
    Rat q(quantities);
    struct Input { Rat d, cap, f, p, h; };
    std::vector<Input> raw;
    for (Index i = 0; i < n; ++i)
        raw.push_back({Rat(quantities), Rat(quantities), Rat(prices), Rat(prices), Rat(prices)});
    Int money = mul(quantities, prices);
    std::vector<Period> data;
    for (const auto& [d, cap, f, p, h] : raw)
        data.push_back({d.scaled(quantities), cap.scaled(quantities), f.scaled(money),
                        p.scaled(prices), h.scaled(prices)});
    auto ans = solve(q.scaled(quantities), data);
    std::cout << ans.prefix.size() << '\n';
    display(ans.prefix, money);
    display(ans.production, quantities);
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    bool batch = argc == 2 && std::string_view(argv[1]) == "--batch";
    if (!batch && argc != 1) throw std::invalid_argument("usage: margins [--batch]");
    do {
        run();
        std::cin >> std::ws;
    } while (batch && !std::cin.eof());
    if (!std::cin.eof()) throw std::invalid_argument("trailing input");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
