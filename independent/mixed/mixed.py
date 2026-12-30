#!/usr/bin/env python3
"""Mixed atomic and continuous lot-sizing DP with one-pass rational input.

solve(q, periods) returns (prefix costs, one terminal production vector)
for the longest feasible prefix. Periods are (demand, end stock cap, setup,
unit price, end holding[, batch limit]). Each batch has capacity q. Its setup
is paid iff positive. Use integers, Fraction, or rational strings. Signed
unit and holding prices must satisfy p[i] + h[i] >= p[i+1].

The streaming interface is Stream(q).add(*period), followed by recover().
No future prices, input ranks, or sorting pass are required. See README.md
for operation/bit bounds and independent validation. Low-level rotation,
copy repair and AVL primitives come from ../structure/stream.py and are
included here so this module runs by itself.
"""
from fractions import Fraction as F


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

    __slots__ = ("u", "l", "r", "lo", "hi", "mass", "slope", "up",
                 "prev", "next")

    def __init__(self, u, mass, slope):
        self.u = u
        # For subtrees mass means B=sum(atom - residue * delta_slope).
        # On a complete row slope=0, so B is the true nonnegative mass.
        self.mass, self.slope = mass, slope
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
        """Dismantle one compressed fork."""
        assert self.l is not None
        self.l.up = self.r.up = None
        self.unlink()
        return self.l, self.r


def link(u, l, r):
    """Compress a unary vertex without allocating a copy."""
    if l is None or r is None:
        return l if l is not None else r
    assert l.hi <= u.l.hi < r.lo
    t = Cell(u, l.mass + r.mass, l.slope + r.slope)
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
        self.interiors = self.clusters = self.deaths = 0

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
        # Recursive local functions otherwise form a reference cycle that
        # can keep retired spine vertices alive until cyclic GC runs.
        project = assemble = None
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

    def reserve(self, residue):
        self.serial += 1
        u = Spine((residue, self.serial))
        self.root = self._insert(self.root, u)
        self.root.parent = None
        return u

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
    assert root.slope == 0 and root.mass > 0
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


def slope(t):
    return 0 if t is None else t.slope


def mark(u, m, c):
    """u is a freshly reserved universe leaf. Its key includes a unique id."""
    assert m >= 0
    return Cell(u, m - u.hi[0] * c, c)


def partition(t, z, include_ties):
    """Raw split by position, without cancelling density yet."""
    def before(x):
        return x <= z if include_ties else x < z

    if t is None or not before(t.lo[0]):
        return None, t
    if before(t.hi[0]):
        return t, None
    l, r = t.parts()
    if not before(r.lo[0]):
        a, b = partition(l, z, include_ties)
        return a, link(t.u, b, r)
    a, b = partition(r, z, include_ties)
    return link(t.u, l, a), b


def discard(u, t):
    if t is not None:
        if t.l is None:
            u.deaths += 1
            t.unlink()
        else:
            a, b = t.parts()
            discard(u, a)
            discard(u, b)


def retire(u, tree):
    if tree is not None:
        retire(u, tree.l)
        retire(u, tree.r)
        discard(u, tree.root)
        tree.root = None


def location(u, t, target):
    """Infimum of the support of strict excess in one positive row.

    Each decision tests the inclusive mass at the last id in the left child.
    Strict > skips all flats. A tied density jump changes no mass at its key.
    """
    assert t.slope == 0 and 0 <= target < t.mass
    b = c = 0
    while t.l is not None:
        x = t.l.hi[0]
        nb, nc = b + t.l.mass, c + t.l.slope
        if nb + nc * x > target:
            t = t.l
        else:
            b, c, t = nb, nc, t.r
    x = t.lo[0]
    prior = b + c * x
    assert prior + t.mass + x * t.slope > target
    if prior <= target:
        return x
    assert c > 0
    u.interiors += 1
    return (target - b) / c


def split_row(u, row, z, target=None):
    """Destroy a full row, return the measures before and after the cut.

    With target, give the left part exactly target including any atom share.
    Otherwise give it only positions strictly below z. Whole tied groups are
    removed and replaced by at most two marks. Callers install both results
    before another reservation, so all rotation repairs have valid owners.
    """
    t = row.root
    assert t.slope == 0 and t.mass > 0
    if target == 0 or (target is None and z <= t.lo[0]):
        row.root = t.up = None
        return None, t
    if t.hi[0] < z:
        assert target is None
        row.root = t.up = None
        return t, None
    # Rotations may change row.root. Reserve both keys before detaching it.
    ul, ur = u.reserve(z), u.reserve(z)
    t = row.root
    row.root = t.up = None
    l, ge = partition(t, z, False)
    eq, r = partition(ge, z, True)
    at = weight(eq) + z * slope(eq)
    before = weight(l) + z * slope(l)
    take = 0 if target is None else target - before
    assert 0 <= take <= at
    if eq is not None:
        u.clusters += 1
        discard(u, eq)

    def complete(t, leaf, atom):
        if atom or slope(t):
            t = u.merge(t, mark(leaf, atom, -slope(t)))
        if t is None:
            return None
        assert t.slope == 0 and t.mass >= 0
        if not t.mass:
            discard(u, t)
            return None
        return t

    a, b = complete(l, ul, take), complete(r, ur, at - take)
    assert target is None or weight(a) == target
    assert weight(a) + weight(b) == t.mass
    return a, b


def split_tree(u, t, q, x):
    """Partition the physical measure into y < x and y >= x."""
    if t is None:
        return None, None
    t.push()
    if x <= t.start:
        a, b = split_tree(u, t.l, q, x)
        return a, join(b, t, t.r)
    if x >= t.start + q:
        a, b = split_tree(u, t.r, q, x)
        return join(t.l, t, a), b
    l, r = split_row(u, t, x - t.start)
    a = t.l if l is None else join(t.l, Row(t.start, l), None)
    b = t.r if r is None else join(None, Row(t.start, r), t.r)
    return a, b


def split_mass(u, t, target):
    """Return the first target mass, the rest and the absolute threshold."""
    assert 0 <= target < t.mass
    t.push()
    left_mass = weight(t.l)
    if target < left_mass:
        a, b, x = split_mass(u, t.l, target)
        return a, join(b, t, t.r), x
    target -= left_mass
    if target >= t.root.mass:
        a, b, x = split_mass(u, t.r, target - t.root.mass)
        return join(t.l, t, a), b, x
    z = location(u, t.root, target)
    l, r = split_row(u, t, z, target)
    assert r is not None
    a = t.l if l is None else join(t.l, Row(t.start, l), None)
    return a, join(None, Row(t.start, r), t.r), t.start + z


def rows(tree):
    """Yield live rows. Their root pointers can change during other rotations."""
    if tree is not None:
        tree.push()
        yield from rows(tree.l)
        yield tree
        yield from rows(tree.r)


def chunk(delta, q):
    """Largest nonnegative k*q <= delta in O(1) temporary field registers."""
    assert delta >= 0
    step = F(q)
    while step <= delta:
        step += step
    distance = 0
    while step > q:
        step /= 2
        if distance + step <= delta:
            distance += step
    return distance


def origin(base, coord, q):
    """Track a nearby grid line. No floor primitive on rational numbers."""
    if coord >= base:
        return base + chunk(coord - base, q)
    hi = base - chunk(base - coord, q)
    return hi if coord == hi else hi - q


def density(u, t, start, lo, hi, c):
    """Add c on the entire half-open interval of residues [lo,hi)."""
    if hi > lo and c:
        l, r = u.reserve(lo), u.reserve(hi)
        root = u.merge(mark(l, 0, c), mark(r, 0, -c))
        t = add_cell(u, t, start, root)
    return t


class Stream:
    """One-pass DP. add returns the current empty-ending optimum, or None."""

    def __init__(self, q, audit=False):
        self.q = F(q)
        if self.q <= 0:
            raise ValueError("positive batch capacity required")
        self.u = Universe(audit)
        self.tree = None
        self.trace = []
        self.folds = 0
        self.done = False
        self.R = self.U = self.low = self.high = F(0)
        self.value = F(0)
        self.pending = None

    def add(self, D, H, f, p, h, m=1):
        if self.done:
            raise ValueError("the longest feasible prefix has already ended")
        D, H, f, p, h, m = map(F, (D, H, f, p, h, m))
        if min(D, H, f, m) < 0 or m.denominator != 1:
            raise ValueError("require D,H,f >= 0 and an integral batch limit >= 0")
        q, u, tree = self.q, self.u, self.tree
        a = 0 if self.pending is None else self.pending - p
        if a < 0:
            raise ValueError("Wagner-Whitin condition violated")
        capacity = q * m.numerator
        R = self.R + D
        U = min(R + H, self.U + capacity)
        if U < R:
            self.done = True
            return None

        # Insert the previous period's missing normalizing slope only now.
        # The measure at the end of each call therefore represents
        # C_i(b) - (p_i+h_i)b, with no lookahead.
        if a and self.U > self.R:
            lo = self.R - self.low
            hi = lo + min(q, self.U - self.R)
            tree = density(u, tree, self.low, lo, min(q, hi), a)
            tree = density(u, tree, self.low + q, 0, hi - q, a)

        if capacity and f < weight(tree):
            keep, lift, cutoff = split_mass(u, tree, f)
            translate(lift, capacity)
            tree = concat(keep, lift)
        else:
            cutoff = self.U
            if capacity and f > weight(tree):
                x = u.reserve(self.U - self.high)
                tree = add_cell(u, tree, self.high, mark(x, f - weight(tree), 0))
        self.trace.append((D, cutoff - self.R, capacity))
        self.value += p * D

        # Fold each y < R to the first y+k*q >= R and add k times its mass.
        # The row containing R is split once by split_tree itself.
        low = origin(self.low, R, q)
        old, tree = split_tree(u, tree, q, R)
        for v in rows(old):
            self.folds += 1
            if v.start == low:
                l, r = v.root, None
                l.up = v.root = None
            else:
                assert v.start < low
                self.value += ((low - v.start) / q) * v.root.mass
                l, r = split_row(u, v, R - low)
            self.value += weight(l)
            tree = add_cell(u, tree, low + q, l)
            tree = add_cell(u, tree, low, r)

        # No atom survives at U, because the cumulative difference uses [0,x).
        self.tree, drop = split_tree(u, tree, q, U)
        retire(u, drop)
        self.high = origin(self.high, U, q)
        self.low, self.R, self.U = low, R, U
        self.pending = p + h
        return self.value

    def close(self):
        """Retire the order and dictionaries after the last prefix query."""
        self.done = True
        retire(self.u, self.tree)
        self.tree = None
        detach_parents(self.u.root)
        self.u.root = None

    def recover(self):
        """Optimal production for the current prefix with zero terminal stock."""
        after = F(0)
        out = []
        for demand, tau, capacity in reversed(self.trace):
            x = demand + after
            if x <= tau or not capacity:
                production = F(0)
            else:
                z = min(capacity, x - tau)
                span = chunk(z, self.q)
                if span < z:
                    span += self.q
                production = min(span, x)
            out.append(production)
            after = x - production
        if after != 0:
            raise ArithmeticError("traceback requires nonzero initial inventory")
        return out[::-1]


def solve(q, periods):
    """Return prefix optima and final production, stopping at infeasibility."""
    dp = Stream(q)
    values = []
    for period in periods:
        value = dp.add(*period)
        if value is None:
            break
        values.append(value)
    production = dp.recover()
    dp.close()
    return values, production


if __name__ == "__main__":
    print(solve(3, [(1, 5, 2, 6, 2), (2, 2, 4, 5, 0), (4, 0, 9, 2, 0, 3)]))

