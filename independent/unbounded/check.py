"""Exact, independent tests of the unbounded WW terminal-value reduction.

Only the Python standard library is required. Optional --ww compares against
the separately built C++ production implementation, using an inactive bound.
"""
from argparse import ArgumentParser
from collections import Counter, deque
from itertools import permutations, product
from random import Random
from subprocess import run
import json

if not __debug__:
    raise RuntimeError("Enable Python assertions")

counts = Counter()
queries = []
expected = []


class Instance:
    # Quantities use Q ticks per unit. Unit charges use P ticks per unit.
    # Total charges, including setup fees, are in units of 1/(P*Q).
    def __init__(self, labels, offsets, pad, e=2):
        m = self.m = len(labels)
        n = self.n = 4*m + pad
        K = 8*m*(m+1)
        Q = self.Q = e*K
        P = self.P = 8*n*K
        sig = self.sig = 2*m*e
        self.pad = pad
        self.H = H = P + P//K
        self.rho = P//(8*n*K)
        self.gap = Q*P//K
        x = self.x = [4*j*sig + d for j, d in zip(labels, offsets)]
        y = self.y = [4*j*sig + e for j in range(1, m+1)]
        assert len(x) == m and sig % 4 == 0
        assert e == Q//K and self.rho == 1
        assert all(-sig <= d <= e for d in offsets)
        assert all(3*sig <= t <= Q-4*sig+e for t in x)
        W = [m*H*(Q-t) - self.gap*(m-j-1) for j, t in enumerate(y)] + [0]
        self.r = [a-b for a, b in zip(W, W[1:])]
        self.r0 = m*Q*P-W[0]
        assert min(self.r + [self.r0]) > 0
        u = self.u = [v for t in x+y for v in (t, 0)]
        a = [v for t in ([Q*P]*m + [-w for w in self.r]) for v in (t, 0)]
        a[-1] = -self.r0
        assert sum(a) == 0
        self.D = [Q-sig//4]*pad + [sig]
        self.f = [Q*P]*(pad+1)
        self.h = [0]*pad + [H, 0]*m + [0]*(2*m)
        self.b = [(i+1)%2 for i in range(len(u)-1)]
        running = 0
        for i, stop in enumerate(self.b):
            running += a[i]
            self.D.append(Q*(1-stop)+u[i]-u[i+1])
            self.f.append(running)
        assert len(self.D) == len(self.h) == len(self.f) == n
        assert min(self.f) > 0 and min(self.D) > 0 and max(self.D) < Q
        base = self.D[:pad] + [sig+x[0]] + [Q*(1-b) for b in self.b]
        self.B, _, st = self.price(base)
        assert st == [0]*pad + u
        self.upper = [j for j, d in zip(labels, offsets) if d == e]
        self.center = not any(offsets)
        if -sig in offsets:
            assert abs(sum(x)-Q*m//2) >= sig//4
            counts["lower_face_sum_rejections"] += 1
        if self.center:
            assert 2*sum(x) == Q*m
            for s in [0] + [Q-t for t in y]:
                assert self.bound(s) == self.bound(s-2*Q) == self.bound(s+Q) == 0

    def price(self, plan):
        assert len(plan) == self.n
        bill, inv, stock = 0, 0, []
        for d, f, h, amount in zip(self.D, self.f, self.h, plan):
            assert 0 <= amount <= self.Q
            inv += amount-d
            assert inv >= 0
            bill += (f if amount else 0)+amount*self.P+h*inv
            stock.append(inv)
        assert inv == 0
        return bill, bill+self.rho*sum(stock), stock

    def bound(self, t):
        Q, P, H = self.Q, self.P, self.H
        cost = -self.r0*(t//Q)
        for x, y, r in zip(self.x, self.y, self.r):
            part, rest = divmod(t+x, Q)
            cost += Q*P*part + min(H*rest, Q*P) - H*x - r*((t+y)//Q)
        return cost

    def solve_pattern(self, mask):
        plan = [0]*self.n
        needed = 0
        for i in range(self.n-1, -1, -1):
            needed += self.D[i]
            if (mask >> i) & 1:
                plan[i] = min(self.Q, needed)
                needed -= plan[i]
        return None if needed else plan

    def exhaust(self):
        best = None
        for mask in range(1 << self.n):
            plan = self.solve_pattern(mask)
            if plan is None:
                continue
            counts["feasible_patterns"] += 1
            regular, strict, _ = self.price(plan)
            assert all(plan[:self.pad+1])
            z = [0]
            for b, v in zip(self.b, plan[self.pad+1:]):
                z.append(z[-1]+(not v)-b)
            t = max([z[-1]*self.Q] + [v*self.Q-y for v, y in
                                       zip(z[2*self.m::2], self.y)])
            cert = self.bound(t)
            assert regular - self.B >= cert
            if self.center:
                assert cert >= 0
            if best is None or strict < best:
                best = strict
        counts["all_patterns"] += 1 << self.n
        return best

    def witness(self, j):
        d = [int(v >= self.y[j-1]) for v in self.u]
        assert sum(d[:2*self.m]) == self.m-j+1
        stops = [b + d[i+1] - d[i] for i, b in enumerate(self.b)]
        assert set(stops) <= {0, 1}
        mask = (1 << (self.pad+1))-1
        mask += sum((1-v) << (self.pad+1+i) for i, v in enumerate(stops))
        # We prescribe zero carry out of padding rather than relying on it.
        plan = self.solve_pattern(mask)
        assert plan is not None and plan[:self.pad] == self.D[:self.pad]
        bill, strict, stocks = self.price(plan)
        assert max(stocks) <= self.Q
        suffix = -self.Q
        for i in range(len(d)-1, -1, -1):
            shift = d[i]*self.Q-self.u[i]
            suffix = max(suffix, shift)
            assert stocks[i+self.pad] == suffix-shift
        assert bill == self.B-self.gap
        assert 8*(self.B-strict) >= 7*self.gap
        counts["checked_improving_plans"] += 1

    def inventory_dp(self):
        # Integer stock table. A monotone deque computes the minimum over
        # previous stocks associated with strictly positive production.
        # The zero-production candidate is always considered separately.
        P, Q = self.P, self.Q
        prev = [0]
        remain = sum(self.D)
        for d, f, h in zip(self.D, self.f, self.h):
            remain -= d
            top = min(remain, len(prev)-1+Q-d)
            new = []
            window = deque()
            lo = 0
            for s in range(top+1):
                end = d+s
                while lo < min(len(prev), end):
                    v = prev[lo]-lo*P
                    while window and window[-1][1] >= v:
                        window.pop()
                    window.append((lo, v))
                    lo += 1
                while window and window[0][0] < end-Q:
                    window.popleft()
                v = f+end*P+window[0][1]
                if end < len(prev) and prev[end] < v:
                    v = prev[end]
                new.append(v+(h+self.rho)*s)
            prev = new
            counts["stock_dp_cells"] += len(prev)
        assert len(prev) == 1
        counts["stock_dp_cases"] += 1
        return prev[0]

    def queue(self, optimum):
        assert max(self.f) <= 10**9
        data = [f"{self.n} {self.Q}"]
        for d, f, h in zip(self.D, self.f, self.h):
            # n*Q dominates even the cumulative production of all slots.
            data.append(f"{d} {self.n*self.Q} {f} {self.P} {h+self.rho} 1")
        queries.append("\n".join(data))
        expected.append((self, optimum))


def check(a, cpp=None, all_masks=False, dp=True):
    counts["cases"] += 1
    counts["centers" if a.center else "upper_faces"] += 1
    assert a.center or a.upper
    for j in a.upper:
        a.witness(j)
    if not dp:
        return
    optimum = a.inventory_dp()
    if a.center:
        assert optimum >= a.B
    else:
        assert 8*(a.B-optimum) >= 7*a.gap
    if all_masks:
        assert optimum == a.exhaust()
        counts["enumerated_instances"] += 1
    if cpp:
        a.queue(optimum)


def compare(cpp):
    output = run([cpp, "--batch"], input="\n".join(queries)+"\n",
                 capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(output) == 3*len(expected)
    for i, (a, exact) in enumerate(expected):
        assert int(output[3*i]) == a.n
        values = list(map(int, output[3*i+1].split()))
        plan = list(map(int, output[3*i+2].split()))
        assert len(values) == a.n and values[-1] == exact
        assert a.price(plan)[1] == exact
        counts["cpp_terminal_and_plan"] += 1


def main():
    ap = ArgumentParser()
    ap.add_argument("--ww", help="Optional path to the compiled project ww solver")
    cmd = ap.parse_args()
    cpp = cmd.ww
    rng = Random(1654)
    for m in range(1, 6):
        for labels in permutations(range(1, m+1)):
            check(Instance(labels, [0]*m, 0), cpp, m <= 3)
            if m <= 3:
                for ds in product((-4*m, 0, 2), repeat=m):
                    if 2 in ds:
                        check(Instance(labels, ds, 0), cpp, True)
            else:
                ds = [rng.randint(-4*m, 2) for _ in labels]
                ds[rng.randrange(m)] = 2
                check(Instance(labels, ds, 0), cpp)
    for m in range(1, 7):
        for pad in range(1, 4):
            labels = list(range(1, m+1))
            rng.shuffle(labels)
            check(Instance(labels, [0]*m, pad), cpp, m <= 2)
            ds = [rng.randint(-4*m, 2) for _ in labels]
            ds[rng.randrange(m)] = 2
            check(Instance(labels, ds, pad), cpp, m <= 2)
    for m in (2, 3, 9, 17, 31, 100):
        for _ in range(160):
            labels = list(range(1, m+1))
            rng.shuffle(labels)
            e = 2*rng.randint(1, 1000)
            ds = [rng.randint(-2*m*e, e) for _ in labels]
            ds[rng.randrange(m)] = e
            check(Instance(labels, ds, rng.randrange(4), e), dp=False)
    if cpp:
        compare(cpp)
    print(json.dumps(counts, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

