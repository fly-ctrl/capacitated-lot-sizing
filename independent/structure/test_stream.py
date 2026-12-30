#!/usr/bin/env python3
"""Structural checks for the no-division streaming implementation."""
from collections import Counter
from fractions import Fraction as F
from functools import total_ordering
from itertools import product
from random import Random
import json

from crosscheck import cash
from stream import Stream, blocks, occupation, reservoir

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

rng = Random(74809)
stats = Counter()


@total_ordering
class Surd:
    """a+b*sqrt(2). Inputs expose addition, subtraction and order only."""

    def __init__(self, a, b=0):
        self.a = a
        self.b = b

    def __hash__(self):
        return hash(self.a) if self.b == 0 else hash((self.a, self.b))

    def __add__(self, x):
        if type(x) is not Surd:
            x = Surd(x)
        return Surd(self.a + x.a, self.b + x.b)

    __radd__ = __add__

    def __neg__(self):
        return Surd(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __eq__(self, x):
        y = self - x
        return (y.a, y.b) == (0, 0)

    def __lt__(self, x):
        y = self - x
        a, b = y.a, y.b
        if not b:
            return a < 0
        if b < 0:
            return a <= 0 or a * a < 2 * b * b
        return a < 0 and a * a > 2 * b * b


def times(x, n):
    acc = 0
    for _ in range(n):
        acc += x
    return acc


def certificate(jobs, q, bits, tickets, value):
    """Check optimality with only interval sums and comparisons."""
    assert len(tickets) <= 2 * len(jobs)
    cover = [0] * (len(jobs) + 1)
    accepted = [0]
    profit = 0
    clock = jobs[0][0] if jobs else 0
    for x, (r, d, w, _) in zip(bits, jobs, strict=True):
        assert x in (0, 1)
        accepted.append(accepted[-1] + x)
        clock = max(clock, r) + (q if x else 0)
        assert clock <= d
        if x:
            profit += w
    assert profit == value
    payment = [0]
    for _ in jobs:
        payment.append(payment[-1] + q)
    for a, c, mass in tickets:
        assert 0 <= a <= c < len(jobs) and mass > 0
        cover[a] += mass
        cover[c + 1] -= mass
        k = accepted[c + 1] - accepted[a]
        span = jobs[c][1] - jobs[a][0]
        assert payment[k] <= span
        assert k == c + 1 - a or span < payment[k + 1]
    curr = 0
    for i, x in enumerate(bits):
        curr += cover[i]
        assert curr >= jobs[i][2]
        if x:
            assert curr == jobs[i][2]
    stats["certified_instances"] += 1


def list_step(old, q, r, d, w, serial, i):
    """Plain individual shifts, no folding quotient and no row data structure."""
    new = []
    for x, uid, m, a, c in sorted(old, reverse=True):
        if x > r:
            if w >= m:
                new.append((x + q, uid, m, a, c))
                w -= m
            elif w > 0:
                serial += 1
                new.append((x + q, serial, w, a, c))
                new.append((x, uid, m - w, a, c))
                w = 0
            else:
                new.append((x, uid, m, a, c))
    if w > 0:
        serial += 1
        new.append((r + q, serial, w, i, i - 1))
    active = []
    for x, uid, m, a, c in new:
        while x > d:
            x -= q
            c = i
        if x > r:
            active.append((x, uid, m, a, c))
    return active, serial


def check_state(s, reference, serial):
    """Check virtual ancestry, copy lists, compression, metadata, AVL and labels."""
    universe, copies, seen, atoms = set(), set(), set(), []

    def scan(u, p):
        assert u.parent is p and u not in universe
        universe.add(u)
        t, last = u.first, None
        while t is not None:
            assert t.prev is last and t.u is u and t not in copies
            copies.add(t)
            last, t = t, t.next
        if u.l is None:
            assert u.r is None and u.n == 1
            return u.hi
        lo = scan(u.l, u)
        assert u.l.hi < scan(u.r, u)
        assert u.hi == u.r.hi and u.n == u.l.n + u.r.n
        assert 5 * max(u.l.n, u.r.n) <= 4 * u.n
        return lo

    if s.u.root is not None:
        scan(s.u.root, None)
        assert s.u.root.n == serial
    assert s.u.serial == serial
    assert len(universe) == max(0, 2 * serial - 1)

    def inner(start, t, parent, stamp):
        assert t.up is parent and t not in seen
        seen.add(t)
        if stamp is None:
            stamp = t.c
        if t.l is None:
            assert t.u.l is None and t.lo == t.hi == t.u.hi
            rem, uid = t.lo
            assert 0 <= rem < s.q
            atoms.append((start + rem, uid, t.mass, t.a, stamp))
            return
        assert t.l.hi <= t.u.l.hi < t.r.lo
        assert t.lo == t.l.lo and t.hi == t.r.hi
        assert t.mass == t.l.mass + t.r.mass
        inner(start, t.l, t, stamp)
        inner(start, t.r, t, stamp)

    def outer(t):
        if t is None:
            return 0, 0
        t.push()
        hl, ml = outer(t.l)
        starts.append(t.start)
        inner(t.start, t.root, t, None)
        hr, mr = outer(t.r)
        assert t.height == 1 + max(hl, hr) and abs(hl - hr) <= 1
        assert t.mass == ml + mr + t.root.mass
        return t.height, t.mass

    starts = []
    outer(s.tree)
    assert copies == seen
    assert len(seen) == 2 * len(atoms) - len(starts)
    assert sorted(atoms) == sorted(reference)
    for a, b in zip(starts[:-1], starts[1:]):
        assert a < b
        while a < b:
            a += s.q
        assert a == b
    stats["audited_prefixes"] += 1
    stats["audited_cells"] += len(seen)
    stats["virtual_occupancy_sum"] += sum(len(occupation(c)) for _, c in blocks(s.tree))


def tally(s):
    u = s.u
    assert s.folds <= 5 * len(s.jobs)
    assert u.serial <= len(s.jobs)
    assert u.repairs <= u.volume
    assert u.volume <= 30 * u.serial * (1 + u.serial.bit_length())
    for field in ("singles", "doubles", "repairs", "volume", "melds", "intersections"):
        stats[field] += getattr(u, field)
    stats["fold_rows"] += s.folds
    stats["events"] += len(s.jobs)
    bits, terms = s.finish()
    certificate(s.jobs, s.q, bits, terms, s.value)

    def walk(u):
        if u is not None:
            assert u.first is None
            walk(u.l)
            walk(u.r)
    walk(u.root)


def full(I, q, ev):
    s = Stream(q, audit=True)
    d, r = I, 0
    labels, serial = [], 0
    for i, ((cap, supply, w), table) in enumerate(zip(ev, cash(I, q, ev))):
        d += supply
        r = max(r, d - cap)
        if d < r:
            assert not table
            break
        assert s.add(r, d, w) == max(table.values())
        labels, serial = list_step(labels, q, r, d, w, serial, i)
        check_state(s, labels, serial)
        bits = s.recover()
        bal = I
        for (cap, supply, w), x in zip(ev, bits):
            bal = min(bal + supply, cap) - (q if x else 0)
            assert bal >= 0
    tally(s)


def tiny():
    full(0, 3, [])
    opts = [(0, -1, 2), (3, 0, 1), (2, 1, 0), (4, 1, 3), (6, 2, 2), (7, -3, 1)]
    for ev in product(opts, repeat=5):
        full(4, 2, ev)
        stats["exhaustive_5"] += 1
    assert reservoir(3, 2, [(3, 0, 1), (2, -4, 2), (10, 5, 3)]) == ([1, None, None], None, None)


def random_cases():
    for i in range(600):
        q = F(rng.randint(1, 21), rng.randint(1, 9))
        I = rng.randint(0, 60)
        ev, cap = [], I
        for j in range(rng.randint(5, 36)):
            if i % 3:
                cap = rng.choice((2 * q, 10 * q, F(rng.randint(1, 70), 3)))
            supply = F(rng.randint(-3, 12), 5)
            w = F(rng.randint(0, 80), rng.randint(1, 8))
            ev.append((cap, supply, w))
        full(I, q, ev)
        stats["rational_cases"] += 1
    for i in range(150):
        I = Surd(15, 2)
        q = Surd(rng.randint(2, 9), -1)
        cap = Surd(17, 1)
        ev = []
        for j in range(14):
            supply = Surd(rng.randint(-3, 5), rng.randint(-1, 2))
            w = Surd(rng.randint(1, 10), rng.randint(0, 4))
            ev.append((cap, supply, w))
        full(I, q, ev)
        stats["quadratic_surd_cases"] += 1


def patterns():
    for n in (30, 64, 120):
        q = 10007
        for mode in range(5):
            I = (2 if mode == 0 else n) * q
            cap = I
            ev = []
            for j in range(n):
                h = [1, q - 1, 3, rng.randint(0, 21), rng.randint(0, q)][mode]
                w = [j, j + 1, j % 3 + 5, 3 * j + 2, rng.randint(0, 5000)][mode]
                if j and j % 23 == 0:
                    h = -9 * q if mode else -q
                if mode == 4 and j % 17 == 0:
                    h = 10**75 + j
                ev.append((cap, h, w))
            full(I, q, ev)
            stats["medium_adversarial_cases"] += 1


def large():
    n, q = 12500, 4 * 12500 + 3
    for mode in range(5):
        s = Stream(q)
        r = 0
        for i in range(n):
            if mode == 0:
                r += 1
                d, w = r + 2 * q, i + 1
            elif mode == 1:
                r += q - 1
                d, w = r + 2 * q, i + 1
            elif mode == 2:
                r += 1
                d, w = r + (q if i == n - 1 else n * q), i + 1
            elif mode == 3:
                r += rng.randrange(q + 1)
                d, w = r + rng.randrange(5 * q, 150 * q), rng.randrange(10000)
            else:
                r += 3 * q - (i % 3) if i % 101 == 0 else i % 3
                d, w = r + 5 * q + i % 11, 20 * i + (i % 17)
            s.add(r, d, w)
        tally(s)
        stats["large_cases"] += 1


if __name__ == "__main__":
    tiny()
    random_cases()
    patterns()
    large()
    print(json.dumps(dict(sorted(stats.items())), indent=2))

