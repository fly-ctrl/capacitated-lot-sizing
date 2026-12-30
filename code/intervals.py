#!/usr/bin/env python3
"""Independent regeneration-interval solver for multi-batch WW lot sizing.

Rows (D, H, f, p, h, m) have the meaning of code/ww.cpp. This module shares
no cutoff, measure, grid table or optimizer with the fast solver. It uses
a counted AVL tree of full-batch marginal costs. Counts are never expanded.
Field-operation cost O(n^2 log(2+n) + sum of grid-location charges) and
O(n) records. Use exact integers or fractions. See review/regeneration.md.
"""
from fractions import Fraction as F


def locate(x, q, anchor):
    """Floor quotient and remainder, starting from a previous grid line."""
    a, _ = anchor
    x -= a*q
    sign = -1 if x < 0 else 1
    x *= sign
    stride = 1
    while stride*q <= x:
        stride *= 2
    # Exact halving of a power of two. No quotient of arbitrary input data.
    while stride > 1:
        stride //= 2
        if x >= stride*q:
            x -= stride*q
            a += sign*stride
    if sign < 0 and x:
        return a-1, q-x
    return a, x


def down(t, s):
    return t[0]-s[0] - int(t[1] < s[1])


def up(t, s):
    return t[0]-s[0] + int(t[1] > s[1])


def height(t):
    return t.height if t else 0


def count(t):
    return t.total if t else 0


def amount(t):
    return t.bill if t else 0


class Run:
    __slots__ = 'key', 'n', 'l', 'r', 'total', 'bill', 'height'

    def __init__(self, key, n):
        self.key, self.n, self.l, self.r = key, n, None, None
        self.update()

    def update(self):
        self.height = 1 + max(height(self.l), height(self.r))
        self.total = count(self.l) + self.n + count(self.r)
        self.bill = amount(self.l) + self.n*self.key[0] + amount(self.r)
        return self


def left(t):
    v = t.r
    t.r = v.l
    v.l = t.update()
    return v.update()


def right(t):
    v = t.l
    t.l = v.r
    v.r = t.update()
    return v.update()


def fix(t):
    if height(t.l) > height(t.r)+1:
        if height(t.l.r) > height(t.l.l):
            t.l = left(t.l)
        return right(t)
    if height(t.r) > height(t.l)+1:
        if height(t.r.l) > height(t.r.r):
            t.r = right(t.r)
        return left(t)
    return t.update()


def insert(t, key, n):
    if not t:
        return Run(key, n)
    if key < t.key:
        t.l = insert(t.l, key, n)
    else:
        t.r = insert(t.r, key, n)
    return fix(t)


def peel(t, n, cheap):
    """Take at most n copies from just one extreme run."""
    if cheap and t.l:
        t.l, key, taken = peel(t.l, n, cheap)
    elif not cheap and t.r:
        t.r, key, taken = peel(t.r, n, cheap)
    else:
        taken, key = min(n, t.n), t.key
        t.n -= taken
        if not t.n:
            return (t.r if cheap else t.l), key, taken
    return fix(t), key, taken


def cheaper(t, rate):
    k = 0
    while t:
        if t.key[0] < rate:
            k += count(t.l) + t.n
            t = t.r
        else:
            t = t.l
    return k


def buy(t, n, destinations=None):
    """Cost of cheapest n copies. Only recovery expands the list of runs."""
    if not n:
        return 0
    assert 0 < n <= count(t)
    if n <= count(t.l):
        return buy(t.l, n, destinations)
    base = amount(t.l) if destinations is None else buy(t.l, count(t.l), destinations)
    take = min(t.n, n-count(t.l))
    if destinations is not None:
        destinations[t.key[1]] += take
    return base + take*t.key[0] + buy(t.r, n-count(t.l)-take, destinations)


class Suffix:
    def __init__(self, destinations=None):
        self.tree = None
        self.mandatory = self.fixed = 0
        self.out = destinations

    def prepend(self, key, capacity, low, high):
        if capacity:
            self.tree = insert(self.tree, key, capacity)
        low = max(low, self.mandatory)
        high = min(high, self.mandatory+count(self.tree))
        if high < low:
            return False
        while self.mandatory < low:
            self.tree, (price, i), qty = peel(self.tree, low-self.mandatory, True)
            self.mandatory += qty
            self.fixed += qty*price
            if self.out is not None:
                self.out[i] += qty
        while self.mandatory+count(self.tree) > high:
            excess = self.mandatory+count(self.tree)-high
            self.tree, _, _ = peel(self.tree, excess, False)
        return True

    def best(self, low, high, rate):
        low = max(low, self.mandatory)
        high = min(high, self.mandatory+count(self.tree))
        if low > high:
            return None
        k = max(low, min(high, self.mandatory+cheaper(self.tree, rate)))
        return k, self.fixed + buy(self.tree, k-self.mandatory)


def solve(q, rows):
    """Return empty-ending prefix costs and one plan for the feasible horizon."""
    q = F(q)
    if q <= 0:
        raise ValueError('positive batch size required')
    # R[t] and U[t] refer to the end of the first t periods, R[0]=U[0]=0.
    R, U, rgrid, ugrid = [0], [0], [(0, 0)], [(0, 0)]
    constant, unit, full, cap, fee = [0], [], [], [], []
    hold = 0
    failed = False
    for D, H, f, p, h, m in rows:
        D, H, f, p, h = map(F, (D, H, f, p, h))
        if min(D, H, f, m) < 0 or not isinstance(m, int):
            raise ValueError('invalid period quantities')
        if unit and p-hold > unit[-1]:
            raise ValueError('speculative costs')
        unit.append(p-hold)
        constant.append(constant[-1]+D*hold)
        hold += h
        if failed:
            continue
        x = R[-1]+D
        y = min(x+H, U[-1]+m*q)
        if x > y:
            failed = True
            continue
        R.append(x)
        U.append(y)
        rgrid.append(locate(x, q, rgrid[-1]))
        ugrid.append(locate(y, q, ugrid[-1]))
        cap.append(m)
        fee.append(f)
        full.append(f+q*unit[-1])
    n = len(cap)
    best, back = [0], [None]

    def extend(suf, i, t):
        # Period i is now full batches only. Incoming stock must be reachable.
        return suf.prepend((full[i], i), cap[i], up(rgrid[t], ugrid[i]),
                           down(rgrid[t], rgrid[i]))

    for t in range(1, n+1):
        winner = None
        suf = Suffix()
        for i in range(t-1, -1, -1):
            need = up(rgrid[t], rgrid[i])
            possible = suf.best(need-cap[i], down(rgrid[t], rgrid[i]), full[i])
            if possible is not None:
                k, tail = possible
                x = R[t]-R[i]-k*q
                bill = best[i] + (need-k)*fee[i] + unit[i]*x + tail
                if winner is None or bill < winner[0]:
                    winner = bill, i, k, x
            # A failed segment start does not imply a failed extension.
            if i and not extend(suf, i, t):
                break
        if winner is None:
            raise ArithmeticError('reachable prefix lacked a partition')
        best.append(winner[0])
        back.append(winner[1:])
    plan = [0]*n
    t = n
    while t:
        s, k, first = back[t]
        suf = Suffix(plan)
        for i in range(t-1, s, -1):
            if not extend(suf, i, t):
                raise ArithmeticError('trace is infeasible')
        buy(suf.tree, k-suf.mandatory, plan)
        for i in range(s+1, t):
            plan[i] *= q
        plan[s], t = first, s
    return [best[i]+constant[i] for i in range(1, n+1)], plan


if __name__ == '__main__':
    import sys
    from planww import parse, output
    sys.stdout.write(output(solve(*parse(sys.stdin.read()))))
