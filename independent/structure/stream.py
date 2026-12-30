#!/usr/bin/env python3
"""Streaming equal-charge solver for exact ordered scalars.

This comparative implementation deliberately avoids quotient, bit labels, and
prereading. Inner dictionaries are compressed induced subtrees of a common
insertion-only binary weight-balanced tree. Outer AVL keys are physical row
origins and support lazy row translations. Nothing is imported from the main
solver. Python objects and storage management carry normal host overheads.

Usage:
    s = Stream(2)
    for r,d,w in [(0,4,6), (1,8,9), (1,3,2)]:
        print(s.add(r,d,w))
    bits, terms = s.finish()

Times r must be nondecreasing and r <= d. For a stock instance use reservoir().
Integers or fractions.Fraction support exact arithmetic. Input gains must be
nonnegative. Indices in terms and bits are zero-based.
"""


class Spine:
    """An internal or leaf vertex of the global ordered universe."""

    __slots__ = "l", "r", "hi", "n", "first", "parent"

    def __init__(self, key):
        self.l = self.r = self.first = self.parent = None
        self.hi, self.n = key, 1

    def set(self, l, r):
        self.l, self.r, self.hi, self.n = l, r, r.hi, l.n + r.n
        l.parent = r.parent = self
        return self


def detach_parents(v):
    """Retain downward edges for a final inspection, remove cycles."""
    if v is not None:
        assert v.first is None
        v.parent = None
        detach_parents(v.l)
        detach_parents(v.r)


class Cell:
    """A compressed dictionary vertex with an incoming owner and copy list."""

    __slots__ = ("u", "l", "r", "lo", "hi", "mass", "a", "c", "up",
                 "prev", "next")

    def __init__(self, u, m, a, c):
        self.u = u
        self.mass, self.a, self.c = m, a, c
        self.lo = self.hi = u.hi
        self.l = self.r = self.up = None
        self.prev = None
        self.next = u.first
        if self.next is not None:
            self.next.prev = self
        u.first = self

    def unlink(self):
        if self.prev is None:
            self.u.first = self.next
        else:
            self.prev.next = self.next
        if self.next is not None:
            self.next.prev = self.prev
        self.up = self.prev = self.next = None

    def parts(self):
        """Dismantle one compressed fork, pushing the latest cap index."""
        assert self.l is not None
        if self.c is not None:
            self.l.c = self.r.c = self.c
        self.l.up = self.r.up = None
        self.unlink()
        return self.l, self.r


def link(u, l, r):
    """Compress a unary vertex without allocating a copy."""
    if l is None or r is None:
        return l if l is not None else r
    assert l.hi <= u.l.hi < r.lo
    t = Cell(u, l.mass + r.mass, None, None)
    t.lo, t.hi, t.l, t.r = l.lo, r.hi, l, r
    l.up = r.up = t
    return t


def occupation(t):
    """Only for debugging, explicitly materialize the virtual node set."""
    if t is None:
        return set()
    work, out = [t], set()
    while work:
        a = work.pop()
        if a.l is not None:
            work.extend((a.l, a.r))
            continue
        v = a.u
        while v is not None and v not in out:
            out.add(v)
            v = v.parent
    return out


class Universe:
    def __init__(self, audit=False):
        self.root = None
        self.singles = self.doubles = self.repairs = self.serial = 0
        self.volume = self.intersections = self.melds = 0
        self.audit = audit

    def _rebuild(self, u, old, new):
        """Only copies of the two/three changed internal vertices are touched."""
        touched = []
        for v in old:
            t = v.first
            while t is not None:
                if not isinstance(t.up, Cell) or t.up.u not in old:
                    touched.append(t)
                t = t.next

        def project(t, v):
            if v not in old:
                return t
            if t is None:
                left = right = None
            elif t.u is v:
                left, right = t.parts()
            elif t.hi <= v.l.hi:
                left, right = t, None
            else:
                assert t.lo > v.l.hi
                left, right = None, t
            pieces[v.l] = project(left, v.l)
            pieces[v.r] = project(right, v.r)

        def assemble(v):
            return link(v, assemble(v.l), assemble(v.r)) if v in new else pieces[v]

        for t in touched:
            pieces = {}
            owner = t.up
            project(t, u)
            root = assemble(new[0])
            root.up = owner
            if isinstance(owner, Cell):
                if owner.l is t:
                    owner.l = root
                else:
                    assert owner.r is t
                    owner.r = root
            else:
                assert owner.root is t
                owner.root = root
            self.repairs += 1
        assert all(v.first is None for v in old)
        self.volume += u.n
        # The old internal vertices no longer serve any dictionary.
        for v in old:
            v.parent = None
        project = assemble = None  # release the recursive closures
        return new[0]

    def _balance(self, u):
        l, r = u.l, u.r

        def pair(x, y):
            assert 13 * max(x.n, y.n) <= 10 * (x.n + y.n)
            return Spine(None).set(x, y)

        if l.n > 4 * r.n:
            assert l.n == 4 * r.n + 1
            a, b = l.l, l.r
            if 2 * b.n <= 5 * r.n:
                self.singles += 1
                y = pair(b, r)
                return self._rebuild(u, (u, l), (pair(a, y), y))
            self.doubles += 1
            x, y = pair(a, b.l), pair(b.r, r)
            return self._rebuild(u, (u, l, b), (pair(x, y), x, y))
        if r.n > 4 * l.n:
            assert r.n == 4 * l.n + 1
            b, a = r.l, r.r
            if 2 * b.n <= 5 * l.n:
                self.singles += 1
                x = pair(l, b)
                return self._rebuild(u, (u, r), (pair(x, a), x))
            self.doubles += 1
            x, y = pair(l, b.l), pair(b.r, a)
            return self._rebuild(u, (u, r, b), (pair(x, y), x, y))
        return u

    def _insert(self, u, leaf):
        if u is None:
            return leaf
        if u.l is None:
            return (Spine(None).set(leaf, u) if leaf.hi < u.hi
                    else Spine(None).set(u, leaf))
        if leaf.hi <= u.l.hi:
            return self._balance(u.set(self._insert(u.l, leaf), u.r))
        return self._balance(u.set(u.l, self._insert(u.r, leaf)))

    def make(self, residue, m, a, c):
        self.serial += 1
        u = Spine((residue, self.serial))
        self.root = self._insert(self.root, u)
        self.root.parent = None
        return Cell(u, m, a, c)

    def _merge(self, u, a, b):
        if a is None or b is None:
            return a if a is not None else b
        assert u.l is not None
        self.intersections += 1

        def descend(t):
            if t.u is u:
                return t.parts()
            if t.hi <= u.l.hi:
                return t, None
            assert t.lo > u.l.hi
            return None, t

        al, ar = descend(a)
        bl, br = descend(b)
        return link(u, self._merge(u.l, al, bl), self._merge(u.r, ar, br))

    def merge(self, a, b):
        if self.audit:
            va, vb = occupation(a), occupation(b)
            work = self.intersections
        self.melds += 1
        z = self._merge(self.root, a, b)
        if self.audit:
            assert occupation(z) == va | vb
            assert self.intersections - work == len(va & vb)
        return z


def separate(t, z):
    """Split a cell at a non-unique residue, including equality on the left."""
    if t.lo[0] > z:
        return None, t
    if t.hi[0] <= z:
        return t, None
    l, r = t.parts()
    if r.lo[0] > z:
        a, b = separate(l, z)
        return a, link(t.u, b, r)
    a, b = separate(r, z)
    return link(t.u, l, a), b


def peel(t, mass):
    """Take exactly mass on the right. Return any separated share uninstalled."""
    if mass == t.mass:
        return None, t, None
    if mass == 0:
        return t, None, None
    assert 0 < mass < t.mass
    if t.l is None:
        t.mass -= mass
        return t, None, (t.lo[0], mass, t.a, t.c)
    l, r = t.parts()
    if mass <= r.mass:
        a, b, piece = peel(r, mass)
        return link(t.u, l, a), b, piece
    a, b, piece = peel(l, mass - r.mass)
    return a, link(t.u, b, r), piece


def height(t):
    return 0 if t is None else t.height


def weight(t):
    return 0 if t is None else t.mass


class Row:
    """AVL vertex. start and lazy are real coordinates, not integer labels."""

    __slots__ = ("start", "root", "l", "r", "lazy", "height", "mass")

    def __init__(self, start, t):
        self.start, self.root = start, t
        t.up = self
        self.l = self.r = None
        self.lazy, self.height, self.mass = 0, 1, t.mass

    def push(self):
        if self.lazy != 0:
            translate(self.l, self.lazy)
            translate(self.r, self.lazy)
            self.lazy = 0

    def pack(self, l, r):
        self.l, self.r = l, r
        self.height = 1 + max(height(l), height(r))
        self.mass = weight(l) + weight(r) + self.root.mass
        return self


def translate(t, delta):
    if t is not None:
        t.start += delta
        t.lazy += delta


def left(x):
    x.push()
    y = x.r
    y.push()
    return y.pack(x.pack(x.l, y.l), y.r)


def right(x):
    x.push()
    y = x.l
    y.push()
    return y.pack(y.l, x.pack(y.r, x.r))


def balance(t):
    d = height(t.l) - height(t.r)
    assert abs(d) <= 2
    if d == 2:
        if height(t.l.l) < height(t.l.r):
            t.l = left(t.l)
        return right(t)
    if d == -2:
        if height(t.r.r) < height(t.r.l):
            t.r = right(t.r)
        return left(t)
    return t


def join(l, v, r):
    """All origins in l precede v, all origins in r follow v."""
    if height(l) > height(r) + 1:
        l.push()
        return balance(l.pack(l.l, join(l.r, v, r)))
    if height(r) > height(l) + 1:
        r.push()
        return balance(r.pack(join(l, v, r.l), r.r))
    return v.pack(l, r)


def popmax(t):
    t.push()
    if t.r is None:
        return t.l, t
    a, b = popmax(t.r)
    return balance(t.pack(t.l, a)), b


def concat(l, r):
    if l is None or r is None:
        return l if l is not None else r
    a, v = popmax(l)
    return join(a, v, r)


def add_cell(u, t, start, root):
    if root is None:
        return t
    if t is None:
        return Row(start, root)
    t.push()
    if start < t.start:
        t.l = add_cell(u, t.l, start, root)
    elif start > t.start:
        t.r = add_cell(u, t.r, start, root)
    else:
        t.root = u.merge(t.root, root)
        t.root.up = t
    return balance(t.pack(t.l, t.r))


def cut(t, x):
    if t is None:
        return None, None
    t.push()
    if x < t.start + t.root.lo[0]:
        a, b = cut(t.l, x)
        return a, join(b, t, t.r)
    if x >= t.start + t.root.hi[0]:
        a, b = cut(t.r, x)
        return join(t.l, t, a), b
    l, r = separate(t.root, x - t.start)
    return join(t.l, Row(t.start, l), None), join(None, Row(t.start, r), t.r)


def peel_rows(t, amount):
    if amount == 0:
        return t, None, None
    if amount == t.mass:
        return None, t, None
    assert 0 < amount < t.mass
    t.push()
    from_right = weight(t.r)
    if amount <= from_right:
        a, b, piece = peel_rows(t.r, amount)
        return join(t.l, t, a), b, piece
    from_top = amount - from_right
    if from_top >= t.root.mass:
        a, b, piece = peel_rows(t.l, from_top - t.root.mass)
        return a, join(b, t, t.r), piece
    l, r, split = peel(t.root, from_top)
    if l is not None:
        a = join(t.l, Row(t.start, l), None)
    else:
        a = t.l
    if r is not None:
        b = join(None, Row(t.start, r), t.r)
    else:
        b = t.r
    piece = (t.start, split) if split is not None else None
    return a, b, piece


def first(t):
    while t.l is not None:
        t.push()
        t = t.l
    return t


def release(c, tickets):
    if c.l is None:
        if c.c >= c.a:
            tickets.append((c.a, c.c, c.mass))
        c.unlink()
    else:
        l, r = c.parts()
        release(l, tickets)
        release(r, tickets)


def retire(tree, tickets):
    if tree is not None:
        retire(tree.l, tickets)
        retire(tree.r, tickets)
        release(tree.root, tickets)
        tree.root = None


def blocks(t):
    if t is None:
        return
    t.push()
    yield from blocks(t.l)
    yield t.start, t.root
    yield from blocks(t.r)


def chunk(delta, q, amount=0):
    """Return floor(delta/q)*q and floor(delta/q)*amount using +- and order."""
    assert delta >= 0
    powers = []
    while q <= delta:
        powers.append((q, amount))
        q += q
        amount += amount
    distance = price = 0
    for step, value in reversed(powers):
        if distance + step <= delta:
            distance += step
            price += value
    return distance, price


def origin(base, coord, q):
    if coord >= base:
        return base + chunk(coord - base, q)[0]
    hi = base - chunk(base - coord, q)[0]
    return hi if coord == hi else hi - q


class Stream:
    """One-pass state, returns the actual prefix value after every add()."""

    def __init__(self, q, audit=False):
        if q <= 0:
            raise ValueError("Positive payment required")
        self.u, self.q = Universe(audit), q
        self.tree = None
        self.value = 0
        self.jobs, self.tickets = [], []
        self.done = False
        self.folds = 0

    def add(self, r, d, w):
        if self.done or r > d or w < 0 or (self.jobs and r < self.jobs[-1][0]):
            raise ValueError("Invalid data or finalized stream")
        q, i = self.q, len(self.jobs)
        old, tree = cut(self.tree, r)
        retire(old, self.tickets)
        p = None
        if w > 0:
            if w > weight(tree):
                base = origin(first(tree).start, r, q) if tree is not None else r
                extra = base, (r - base, w - weight(tree), i, i - 1)
                low, high = None, tree
            else:
                low, high, extra = peel_rows(tree, w)
            translate(high, q)
            if extra is not None:
                base, piece = extra
                high = add_cell(self.u, high, base + q, self.u.make(*piece))
            v = first(high)
            p = v.start + v.root.lo[0]
            tree = concat(low, high)
            self.value += w
        self.jobs.append((r, d, w, p))
        tree, over = cut(tree, d)
        if over is not None:
            base = origin(first(over).start, d, q)
            for a, c in blocks(over):
                self.folds += 1
                distance, debit = chunk(a - base, q, c.mass)
                assert distance == a - base
                self.value -= debit
                l, h = separate(c, d - base)
                if l is not None:
                    l.c = i
                    tree = add_cell(self.u, tree, base, l)
                if h is not None:
                    h.c = i
                    self.value -= h.mass
                    tree = add_cell(self.u, tree, base - q, h)
            old, tree = cut(tree, r)
            retire(old, self.tickets)
        self.tree = tree
        return self.value

    def recover(self):
        if not self.jobs:
            return []
        e = self.jobs[-1][1]
        bits = []
        for r, d, _, p in reversed(self.jobs):
            e = min(e, d)
            flag = p is not None and p <= e
            if flag:
                e -= self.q
            assert e >= r
            bits.append(int(flag))
        return bits[::-1]

    def finish(self):
        if self.done:
            raise ValueError("Already finalized")
        self.done = True
        retire(self.tree, self.tickets)
        self.tree = None
        detach_parents(self.u.root)
        delta = [0] * (len(self.jobs) + 1)
        for a, c, m in self.tickets:
            delta[a] += m
            delta[c + 1] -= m
        cover = 0
        for i, (_, _, w, _) in enumerate(self.jobs):
            cover += delta[i]
            if w > cover:
                self.tickets.append((i, i, w - cover))
        return self.recover(), self.tickets


def reservoir(I, q, events, audit=False):
    """Yieldable input. Returns prefix list, one plan and an interval cover.

    The prefix list includes None from the first impossible step onward.
    The final two objects are None in that case.
    """
    if I < 0:
        raise ValueError("Negative initial stock")
    state = Stream(q, audit)
    r, d = 0, I
    prefixes = []
    possible = True
    for cap, supply, weight_ in events:
        if cap < 0:
            raise ValueError("Negative capacity")
        d += supply
        r = max(r, d - cap)
        possible = possible and r <= d
        prefixes.append(state.add(r, d, weight_) if possible else None)
    result = state.finish()
    return (prefixes, *result) if possible else (prefixes, None, None)


if __name__ == "__main__":
    sample = [(7, 0, 5), (7, 1, 7), (6, 2, 9), (4, -6, 4)]
    print(reservoir(7, 3, iter(sample), audit=True))

