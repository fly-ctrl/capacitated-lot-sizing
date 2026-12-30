"""Small exact audit of a complete continuous inventory-cost curve.

The reference graph uses affine costs on open unit cells. The mixed measure
is a separate slow implementation with a literal list of atoms and slabs.
Neither imports a project solver. See audit.md for the three-point proof.
"""
from collections import Counter
from fractions import Fraction as Q
from random import Random


def canonical(parts, z, slope_cap, counts):
    """Disjoint positive density slabs plus atoms, with no row machinery."""
    atoms, jumps = Counter(), Counter()
    for l, r, m in parts:
        assert 0 <= l <= r <= z and m >= 0
        if not m:
            continue
        if l == r:
            assert l < z
            assert l.denominator == m.denominator == 1
            atoms[l] += m
        else:
            assert m.denominator == 1
            jumps[l] += m
            jumps[r] -= m
    result = []
    prev, slope = Q(0), Q(0)
    for x in sorted(atoms.keys() | jumps.keys()):
        assert x.denominator <= max(1, slope_cap)
        assert (x*jumps[x]).denominator == 1
        counts["mixed_marks"] += 1
        if x.denominator > 1:
            counts["fractional_marks"] += 1
        if slope and prev < x:
            result.append((prev, x, slope))
        if atoms[x]:
            result.append((x, x, atoms[x]))
        slope += jumps[x]
        assert 0 <= slope <= slope_cap
        prev = x
    assert slope == 0
    return result


def mass(l, r, m):
    return m if l == r else m*(r-l)


def lift(parts, f, q, z, slope_cap, counts):
    """Split the first f mass, translate excess by q, fill a shortfall."""
    out = []
    remain, tau = Q(f), None
    for l, r, m in parts:
        portion = mass(l, r, m)
        if portion <= remain:
            out.append((l, r, m))
            remain -= portion
            continue
        if tau is not None:
            out.append((l+q, r+q, m))
            continue
        if l == r:
            assert remain.denominator == 1
            if remain:
                counts["atom_splits"] += 1
                out.append((l, l, remain))
            out.append((l+q, l+q, m-remain))
            tau = l
        else:
            tau = l+remain/m
            if remain:
                counts["density_splits"] += 1
                out.append((l, tau, m))
            assert (tau*m).denominator == 1
            out.append((tau+q, r+q, m))
        remain = Q(0)
    if tau is None:
        tau = Q(z)
        if remain:
            assert remain.denominator == 1
            out.append((tau, tau, remain))
            counts["shortfalls"] += 1
    if tau.denominator > 1:
        counts["fractional_cuts"] += 1
    return canonical(out, z+q, slope_cap, counts), tau


def kernel(y, x, q):
    return -(min(0, y-x)//q)


def value(parts, base, q, x, right=False):
    v = Q(base)
    for l, r, m in parts:
        if l == r:
            v += kernel(l, x, q)*m
            if right and x >= l and (x-l) % q == 0:
                v += m
        else:
            for j in range(kernel(l, x, q)):
                v += (min(r, x-j*q)-l)*m
    return v


def fold(parts, d, q, z, tilt, slope_cap, counts):
    """Split every slab at all debit discontinuities. No lazy operations."""
    charge, out = Q(), []
    for l, r, m in parts:
        if l == r:
            h = kernel(l, d, q)
            charge += h*m
            y = l+h*q-d
            if y < z:
                out.append((y, y, m))
            continue
        cuts = sorted({l, r} | {Q(d-j*q) for j in range(d//q+1) if l < d-j*q < r})
        for a, b in zip(cuts, cuts[1:]):
            h = kernel(a, d, q)
            charge += h*m*(b-a)
            y = a+h*q-d
            if y < z:
                out.append((y, min(Q(z), b+h*q-d), m))
    if z and tilt:
        out.append((Q(), Q(min(z, q)), Q(tilt)))
    assert charge.denominator == 1 and charge == value(parts, 0, q, d)
    return canonical(out, z, slope_cap, counts), charge


def layers(q, rows):
    """Graph on stocks j or j+theta for 0<theta<1. Doubled-stock IDs."""
    all_layers, before = [], 0
    for d, cap, f, p, h in rows:
        edges = []
        for u in range(2*before+1):
            for v in range(2*cap+1):
                x2 = 2*d+v-u
                if not 0 <= x2 <= 2*q:
                    continue
                intercept = (f if x2 else 0)+p*(d+v//2-u//2)+h*(v//2)
                slope = p*((v % 2)-(u % 2))+h*(v % 2)
                edges.append((u, v, intercept, slope))
        all_layers.append((2*cap+1, edges))
        before = cap
    return all_layers


def path_values(graph, theta, integer=False):
    """Minimize the affine path costs at theta, retaining one-sided setup fees."""
    a, b = theta.numerator, theta.denominator
    now, tables = [0], []
    for size, edges in graph:
        nxt = [None]*size
        for u, v, c, k in edges:
            if (integer and v % 2) or now[u] is None:
                continue
            candidate = now[u]+b*c+a*k
            if nxt[v] is None or nxt[v] > candidate:
                nxt[v] = candidate
        now = nxt
        tables.append(nxt)
    return tables


def plan(q, rows, cuts, cost):
    after, production = 0, []
    for (d, cap, f, p, h), tau in reversed(list(zip(rows, cuts))):
        x = d+after
        u = min(q, x) if x > tau else 0
        production.append(u)
        after = x-u
    assert after == 0
    v, stock = 0, 0
    for (d, cap, f, p, h), u in zip(rows, reversed(production)):
        stock += u-d
        assert 0 <= stock <= cap and 0 <= u <= q
        v += (f if u else 0)+p*u+h*stock
    assert v == cost and stock == 0


def audit(q, rows, counts, points):
    graph = layers(q, rows)
    integer = path_values(graph, Q(0), True)
    cache = {}
    z, base, slope_cap, pieces, cuts = 0, Q(0), 0, [], []
    for i, (d, cap, f, p, h) in enumerate(rows):
        nz = min(cap, z+q-d)
        expected = integer[i]
        if nz < 0:
            assert all(all(x is None for x in layer) for layer in integer[i:])
            counts["failed_prefixes"] += 1
            break
        next_p = rows[i+1][3] if i+1 < len(rows) else p+h
        tilt = p+h-next_p
        assert tilt >= 0
        lifted, tau = lift(pieces, f, q, z, slope_cap, counts)
        cuts.append(tau)
        slope_cap += tilt
        pieces, charged = fold(lifted, d, q, nz, tilt, slope_cap, counts)
        base += p*d+charged
        z = nz
        counts["mixed_prefixes"] += 1
        plan(q, rows[:i+1], cuts, base)
        assert base.denominator == 1
        probes = {}
        for j in range(cap+1):
            if j > z:
                assert expected[2*j] is None
            else:
                assert expected[2*j] == value(pieces, base, q, j)+next_p*j
                probes[Q(j)] = Q(expected[2*j])
            counts["integer_cells"] += 1
        knots = set(map(Q, range(z+1)))
        for l, r, m in pieces:
            for x in (l, r):
                while x < z:
                    knots.add(x)
                    x += q
        order = sorted(knots)
        for lo, hi in zip(order, order[1:]):
            k = lo // 1
            counts["open_cells"] += 1
            for x in (lo, (lo+hi)/2, hi):
                alpha = x-k
                if alpha not in cache:
                    cache[alpha] = path_values(graph, alpha)
                got = value(pieces, base, q, x, right=(x == lo))+next_p*x
                assert got*alpha.denominator == cache[alpha][i][2*k+1]
                counts["affine_queries"] += 1
                if x.denominator != 1:
                    probes[x] = got
        # Convert exact-stock probes to empty-ending requests by appending
        # a dummy demand. Its setup exceeds the independently proven value.
        if points is not None and all(r[3] >= 0 and r[4] >= 0 for r in rows[:i+1]):
            for x, cost in probes.items():
                u = x.denominator
                gate = 10**9
                assert (cost*u).denominator == 1 and 0 <= cost*u < gate
                scaled = [(a*u, b*u, f*u, p, h) for a, b, f, p, h in rows[:i+1]]
                scaled.append((x.numerator, 0, gate, 0, 0))
                points.append((q*u, scaled, int(cost*u), u))


def run(points=None):
    rng = Random(1503357)
    counts = Counter()
    examples = [
        (3, [(0, 3, 0, 0, 2), (1, 0, 1, 0, 0)]),
        (3, [(0, 3, 5, 2, 0), (0, 6, 2, 2, 0), (6, 0, 1, 2, 1)]),
        (2, [(0, 2, 3, 3, 2), (0, 4, 5, 4, 2), (2, 1, 0, 5, 6)]),
        (3, [(0, 3, 1, 7, 0), (0, 6, 2, 5, 1), (2, 6, 3, 5, 3),
             (1, 7, 5, 4, 0), (7, 0, 5, 1, 0)]),
        (1, [(0, 0, 0, 1, 0)]*3),
    ]
    for trial in range(650):
        q = rng.randint(1, 5)
        rows = []
        p = rng.randint(-3, 7)
        for i in range(rng.randint(1, 6)):
            h = rng.randint(-2, 6)
            d = rng.randint(0, q+(trial % 3 == 0))
            if trial % 5 == 0 and i > 0:
                d = rng.randint(0, 2*q)
            rows.append((d, rng.randint(0, 8), rng.randint(0, 12), p, h))
            p += h-rng.randint(0, 5)
        examples.append((q, rows))
    for trial in range(150):
        q = rng.randint(1, 5)
        rows, p = [], rng.randint(0, 7)
        for i in range(rng.randint(1, 5)):
            h = rng.randint(0, 5)
            d = rng.randint(0, q+(i > 0))
            rows.append((d, rng.randint(0, 8), rng.randint(0, 12), p, h))
            p = rng.randint(0, p+h)
        examples.append((q, rows))
    for q, rows in examples:
        try:
            audit(q, rows, counts, points)
        except Exception:
            print("mixed audit instance", q, rows)
            raise
    print("continuous audit", len(examples), dict(sorted(counts.items())))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    run()
