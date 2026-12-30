#!/usr/bin/env python3
"""Adaptive fixed-width, nonnegative supply solver, no known horizon.

Returns every true prefix during add(). The final plan and weighted interval
cover index the original input. The general inner algorithm is stream.py.
No assumptions on the implementation of its dual beyond optimality.
"""
from stream import Stream


def select(values, rank):
    """BFPRT selection on distinct composite keys. rank is zero-based."""
    if len(values) <= 20:
        return sorted(values)[rank]
    medians = []
    for i in range(0, len(values), 5):
        block = sorted(values[i:i + 5])
        medians.append(block[len(block) // 2])
    cut = select(medians, len(medians) // 2)
    low = [x for x in values if x < cut]
    if rank < len(low):
        return select(low, rank)
    if rank == len(low):
        return cut
    return select([x for x in values if x > cut], rank - len(low) - 1)


def lift(prices, kept, forced, h, bits, terms):
    """Lift an optimal uncompressed plan and dual from the current stage."""
    H = 2 * h
    assert H < len(kept) <= 3 * h
    chosen = [1] * len(prices)
    for i, flag in zip(kept, bits, strict=True):
        chosen[i] = flag
    longs = [(kept[i], kept[j], m) for i, j, m in terms if j - i + 1 > H]
    L = sum(m for _, _, m in longs)
    threshold = min(prices[i] for i in forced)
    if L > threshold:
        assert all(a == 0 and c == len(prices) - 1 for a, c, _ in longs)
        assert len(kept) == 3 * h
        longs = [(0, len(prices) - 1, threshold)] if threshold > 0 else []
    delta = [0] * (len(prices) + 1)
    for a, c, m in longs:
        delta[a] += m
        delta[c + 1] -= m
    level = 0
    for i, w in enumerate(prices):
        level += delta[i]
        if w > level:
            longs.append((i, i, w - level))
    return chosen, longs


class Adaptive:
    def __init__(self, C, q):
        if C < 0 or q <= 0:
            raise ValueError("Nonnegative capacity and positive cost required")
        self.C, self.q = C, q
        self.times, self.prices = [], []
        self.spent, self.value = 0, 0
        self.B = self.h = self.solver = None
        self.forced, self.kept = [], []
        self.extra = 0
        self.starts, self.processed = 0, 0
        self.done = False

    def _feed(self, i):
        self.kept.append(i)
        r = self.times[i]
        self.processed += 1
        return self.extra + self.solver.add(r, r + self.reduced_C, self.prices[i])

    def _restart(self, h):
        self.starts += 1
        B = self.B
        self.kept, self.forced = [], []
        self.reduced_C = self.C
        self.extra = 0
        keep = [True] * len(self.prices)
        if B > 2 * h:
            self.h = h
            cut = select([(self.prices[i], i) for i in range(h, B)], h - 1)
            for i in range(h, B):
                if (self.prices[i], i) > cut:
                    keep[i] = False
                    self.forced.append(i)
                    self.extra += self.prices[i]
                    self.reduced_C -= self.q
            assert len(self.forced) == B - 2 * h
        else:
            self.h = None  # From now on use the complete stream.
        self.solver = Stream(self.q)
        for i in range(len(self.prices)):
            if keep[i]:
                self.value = self._feed(i)
        return self.value

    def add(self, supply, price):
        if self.done or supply < 0 or price < 0:
            raise ValueError("Only nonnegative supplies and gains are supported here")
        self.times.append((self.times[-1] if self.times else 0) + supply)
        self.prices.append(price)
        n = len(self.prices)
        if self.C < self.q:
            return 0
        if self.B is None:
            self.spent += self.q
            if self.spent <= self.C:
                self.value += price
                return self.value
            self.B = n - 1
            width, power = 0, 1
            while power <= self.B:
                width += 1
                power += power
            base, remainder = 0, self.B
            while remainder >= width:
                base += 1
                remainder -= width
            return self._restart(max(1, base))
        if self.h is not None and n > self.B + self.h:
            return self._restart(2 * self.h)
        self.value = self._feed(n - 1)
        return self.value

    def finish(self):
        if self.done:
            raise ValueError("Already finalized")
        self.done = True
        if self.solver is None:
            all_fit = int(self.C >= self.q)
            return ([all_fit] * len(self.prices),
                    [(i, i, w) for i, w in enumerate(self.prices) if w > 0])
        bits, terms = self.solver.finish()
        if not self.forced:
            return bits, terms
        return lift(self.prices, self.kept, self.forced, self.h, bits, terms)


if __name__ == "__main__":
    a = Adaptive(24, 2)
    data = [(0, i % 4 + 1) for i in range(15)]
    print([a.add(*row) for row in data])
    print(a.finish())

