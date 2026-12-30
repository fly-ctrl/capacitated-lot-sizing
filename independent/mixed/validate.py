#!/usr/bin/env python3
"""Deterministic adversarial and independent differential tests. Python >=3.10."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from random import Random

from mixed import Stream, retire, solve, weight
from oracle import lattice, normalize, plan_cost, scales, vertices

if not __debug__:
    raise SystemExit("Keep assertions enabled.")

SEED = 215070993
rng = Random(SEED)
stats = Counter()


def integral(x):
    return x.denominator == 1


def audit(state, grid, tilt, fees):
    """Linear scan only in tests. Verify the 1/K grid, slopes, and all links."""
    u, q = state.u, state.q
    L, P, F0 = grid
    K = L * P * F0
    assert integral(tilt * P)
    S = max(1, tilt * P)
    assert integral(K * state.value)
    assert integral(L * state.R) and integral(L * state.U)
    assert integral(state.low / q) and integral(state.high / q)
    assert state.low <= state.R < state.low + q
    assert state.high <= state.U < state.high + q
    assert weight(state.tree) <= fees + q * tilt
    tau = state.trace[-1][1]
    assert (tau * L * F0).denominator <= S
    if not integral(tau * L):
        stats['off_length_grid_cutoffs'] += 1

    universe, copies, seen = set(), set(), set()
    jumps = Counter()
    knots = []
    starts = []

    def scan(t, owner):
        assert t not in universe and t.parent is owner
        universe.add(t)
        c, prev = t.first, None
        while c is not None:
            assert c.prev is prev and c.u is t and c not in copies
            copies.add(c)
            prev, c = c, c.next
        if t.l is None:
            assert t.r is None and t.n == 1
            z = t.hi[0]
            assert 0 <= z <= q and (z * L * F0).denominator <= S
            return t.hi
        lo = scan(t.l, t)
        assert t.l.hi < scan(t.r, t)
        assert t.hi == t.r.hi and t.n == t.l.n + t.r.n
        assert max(t.l.n, t.r.n) <= 4 * min(t.l.n, t.r.n)
        return lo

    if u.root is not None:
        scan(u.root, None)
        assert u.serial == u.root.n
    assert len(universe) == max(0, 2*u.serial - 1)

    def inner(t, owner, start, change):
        assert t.up is owner and t not in seen
        seen.add(t)
        assert integral(P * t.slope) and integral(K * t.mass)
        if t.l is None:
            assert t.hi == t.lo == t.u.hi and t.u.l is None
            x = t.lo[0]
            y, c = start + x, t.slope
            m = t.mass + c*x
            assert integral(K * c * x) and integral(K * m)
            assert state.R <= y <= state.U and abs(c) <= tilt
            assert m >= 0 and (not m or (integral(x*L) and x < q and y < state.U))
            change[x] += c
            jumps[x] += c
            knots.append((y, m, c))
            return
        assert t.l.hi <= t.u.l.hi < t.r.lo
        assert t.lo == t.l.lo and t.hi == t.r.hi
        assert t.mass == t.l.mass + t.r.mass
        assert t.slope == t.l.slope + t.r.slope
        inner(t.l, t, start, change)
        inner(t.r, t, start, change)

    def check_density(change):
        acc = 0
        for x in sorted(change):
            acc += change[x]
            assert 0 <= acc <= tilt
        assert acc == 0

    def outer(t):
        if t is None:
            return 0, 0
        t.push()
        hl, ml = outer(t.l)
        assert integral(t.start / q)
        starts.append(t.start)
        change = Counter()
        inner(t.root, t, t.start, change)
        check_density(change)
        hr, mr = outer(t.r)
        assert abs(hl - hr) <= 1 and t.height == 1 + max(hl, hr)
        assert t.root.slope == 0 and t.root.mass > 0
        assert t.mass == ml + mr + t.root.mass
        return t.height, t.mass

    outer(state.tree)
    check_density(jumps)
    assert seen == copies and len(seen) == 2*len(knots) - len(starts)
    assert starts == sorted(set(starts))
    stats['audited_states'] += 1
    stats['audited_live_marks'] += len(knots)
    return knots


def evaluate(state, knots, b):
    """Reconstruct C_i(b) by direct integration of the displayed knots."""
    assert 0 <= b <= state.U - state.R
    v = state.value + state.pending*b
    x = state.R + b
    while x > state.R:
        for y, m, c in knots:
            if y < x:
                v += m + c*(x-y)
        x -= state.q
    return v


def check(q, periods, *, grid_dp=False, inspect=False, probe=False):
    norm = normalize(periods)
    units = scales(q, norm)
    if grid_dp:
        costs = lattice(q, periods)
        opt = [v[0] for v in costs]
        stats['lattice_instances'] += 1
    else:
        opt, _ = vertices(q, periods)
        stats['vertex_instances'] += 1
    state, values = Stream(q, audit=inspect), []
    tilt = fees = 0
    knots = []
    for i, row in enumerate(periods):
        val = state.add(*row)
        if val is None:
            break
        assert i < len(opt) and opt[i] == val, (q, periods, i, val, opt)
        values.append(val)
        if inspect:
            if i:
                tilt += norm[i-1][3] + norm[i-1][4] - norm[i][3]
            fees += norm[i][2]
            knots = audit(state, units, tilt, fees)
            assert plan_cost(q, norm[:i+1], state.recover()) == val
            stats['verified_prefix_plans'] += 1
            if grid_dp:
                assert units[0] == 1 and len(costs[i]) == state.U-state.R+1
                for b, expected in costs[i].items():
                    assert evaluate(state, knots, b) == expected
                    stats['stock_values'] += 1
    assert values == opt, (q, periods, values, opt)
    bought = state.recover()
    assert plan_cost(q, norm[:len(opt)], bought) == (opt[-1] if opt else 0)
    if probe and values:
        assert inspect
        end = state.U - state.R
        candidates = {F(0), end, end/3}
        for y, _, _ in knots:
            z = y - state.R
            while z <= end:
                candidates.add(z)
                z += q
        ordered = sorted(candidates)
        candidates.update((l+r)/2 for l, r in zip(ordered, ordered[1:]))
        for b in sorted(candidates):
            ref, exact = vertices(q, norm[:len(values)], b)
            assert ref == values
            actual = evaluate(state, knots, b)
            assert actual == exact, (q, periods, b, actual, exact)
            stats['rational_terminal_probes'] += 1
    stats['prefix_values'] += len(values)
    stats['verified_terminal_plans'] += 1
    stats['strict_density_searches'] += state.u.interiors
    stats['collapsed_tie_groups'] += state.u.clusters
    stats['whole_or_boundary_folds'] += state.folds
    stats['single_rotations'] += state.u.singles
    stats['double_rotations'] += state.u.doubles
    stats['repaired_copies'] += state.u.repairs
    retire(state.u, state.tree)
    return values, bought


def tied_dictionary():
    """Adversarial repeated positions with temporarily negative partial slope."""
    from mixed import Universe, Row, mark, split_row, location, discard
    raw = [(0, 5, 8), (1, 3, -5), (1, 1, -7), (1, 4, 6),
           (1, 0, 4), (2, 5, -6), (3, 4, 0)]
    grouped = [(0, 5, 8), (1, 8, -2), (2, 5, -6), (3, 4, 0)]

    def crossing(t):
        prev = acc = c = 0
        for x, m, dc in grouped:
            if acc + c*(x-prev) > t:
                return prev + (t-acc)/c
            acc += c*(x-prev) + m
            if acc > t:
                return x
            c += dc
            prev = x
        raise AssertionError("insufficient mass")

    def leaves(t):
        if t is None:
            return
        if t.l is None:
            x = t.lo[0]
            yield x, t.mass + x*t.slope, t.slope
        else:
            yield from leaves(t.l)
            yield from leaves(t.r)

    def verify(t, value):
        assert weight(t) == value
        if t is None:
            return
        assert t.slope == 0
        b = c = prev = 0
        for x, m, dc in leaves(t):
            assert m >= 0
            if m:
                assert x.denominator == 1
            b += m - dc*x
            c += dc
            assert b + c*x >= prev
            prev = b + c*x
        assert prev == value

    for k in range(4 * 36):
        u = Universe(audit=True)
        # Reserve all keys before constructing an unattached dictionary.
        keys = [u.reserve(F(x)) for x, _, _ in raw]
        root = None
        for key, (_, m, c) in zip(keys, raw):
            root = u.merge(root, mark(key, F(m), F(c)))
        assert root.mass == 36
        row = Row(0, root)
        for target in (F(k, 4), F(2), F(5), F(35), F(13)):
            x = location(u, row.root, target)
            assert x == crossing(target)
            l, r = split_row(u, row, x, target)
            verify(l, target)
            verify(r, 36-target)
            row = Row(0, u.merge(l, r))
            stats['tie_split_roundtrips'] += 1
        discard(u, row.root)


def special():
    assert solve(1, iter(())) == ([], [])
    # Without WW, minimizing the entering stock at a paid batch can fail.
    # Price jumps from 0 to 2. Bringing 1/2 forward reduces cost from 2 to 1.
    outside = [(0, F(1, 2), 0, 0, 0), (1, 0, 0, 2, 0)]
    assert vertices(1, outside) == ([0, 1], 1)
    try:
        solve(1, outside)
    except ValueError:
        pass
    else:
        raise AssertionError("WW violation accepted")

    def finite():
        yield (0, 1, 0, 5, 0)
        yield (3, 2, 1, 2, 0)
        raise AssertionError("read beyond the first infeasible period")

    assert solve(1, finite()) == ([0], [0])
    for q, case in [(0, []), (2, [(1, -1, 4, 2, 3)]),
                    (3, [(1, 0, 2, 1, 0, F(3, 2))]),
                    (3, [(1, 0, 2, 1, 0, -1)]),
                    (3, [(1, 0, 2, 1, -1), (2, 1, 4, 1, 0)])]:
        try:
            solve(q, iter(case))
        except ValueError:
            stats['invalid_rejections'] += 1
        else:
            raise AssertionError("bad input accepted")
    chain = [(0, 10, 0, 7, 0), (0, 20, 4, 4, 0),
             (0, 30, 4, 4, 0), (0, 40, 9, 2, 0)]
    check(10, chain, inspect=True, probe=True)
    state = Stream(10)
    for row in chain:
        state.add(*row)
    assert [t[1] for t in state.trace] == [0, F(4, 3), F(34, 3), F(5, 2)]
    for N in (999999999, 2**211-1):
        case = [(0, 1, 0, N+1, 0), (0, 2, 1, 1, 0), (0, 3, 1, 0, 0)]
        check(1, case, inspect=True, probe=True)
        s = Stream(1)
        for i, row in enumerate(case):
            s.add(*row)
            if i:
                assert s.trace[-1][1] == F(1, N+i-1)
        stats['near_collision_cases'] += 1

    M, q = 2**4096 + 503, F(17, 29)
    one = q*(M-F(2, 3))
    two = q*(M-F(1, 2))
    case = [(one, 0, 7, 4, 0, M), (0, M*q, 5, 3, 1, M),
            (two, 0, 0, 2, 0, 0)]
    prefix, plan = solve(q, iter(case))
    first = 7*M + 4*one
    assert prefix == [first, first, first+5*M+4*two]
    assert plan == [one, two, 0]
    assert plan_cost(q, case, plan) == prefix[-1]
    stats['huge_batch_bits'] = M.bit_length()


def exhaustive():
    # Three periods, all streams over the displayed 16-action alphabet,
    # unit rates (3,2,-2), end holding costs (0,1,-1).
    for q in (1, 2, 3):
        actions = list(product((0, 1), (0, q+1), (0, 3), (0, 2)))
        for triple in product(actions, repeat=3):
            data = [(d, h, f, p, c, m) for (d, h, f, m), p, c in
                    zip(triple, (3, 2, -2), (0, 1, -1))]
            check(q, data, grid_dp=True)
            stats['exhaustive_streams'] += 1


def random_integer():
    # Independent reproduction of the first random campaign (seed 42).
    gen = Random(42)
    for trial in range(10000):
        q, p = gen.randrange(1, 10), gen.randrange(2, 40)
        periods, z = [], 0
        for i in range(gen.randrange(1, 25)):
            m = gen.randrange(0, 6)
            d = gen.randrange(0, z + m*q + 1)
            H = gen.randrange(0, 5*q + 1)
            f = gen.randrange(0, 2*q*q + 1)
            h = gen.randrange(-4, 6)
            periods.append((d, H, f, p, h, m))
            z = min(H, z + m*q-d)
            p += h-gen.randrange(0, 8)
        check(q, periods, grid_dp=True, inspect=(trial < 600))
        stats['integer_random'] += 1


def random_rational():
    def randval(lo, hi):
        return F(rng.randint(lo, hi), rng.randint(1, 9))

    for trial in range(640):
        q, p = randval(1, 35), randval(-20, 50)
        z, data = F(0), []
        for i in range(rng.randint(1, 9)):
            m = 1 if trial % 3 == 0 else rng.randrange(4)
            possible = z + m*q
            d = min(randval(0, 20), possible)
            if rng.randrange(4) == 0:
                d = F(rng.randrange(11), 10) * possible
            H = randval(0, 83)
            f, h = randval(0, 33), randval(-7, 17)
            row = (d, H, f, p, h)
            data.append(row if m == 1 and i % 2 == 0 else row+(m,))
            p += h-randval(0, 14)
            z = min(H, possible - d)
        if trial % 7 == 0:
            data.append((z+q+1, 0, 1, p, 0))
        check(q, data, inspect=True, probe=(trial < 192))
        stats['rational_random'] += 1


def stress(n):
    """Many simultaneous folds. All n opening decisions are forced."""
    q = 1000003
    residual = q//3
    data = [(0, n*q, 1+(i*104729)%q, n-i, 0) for i in range(n)]
    final = (n*q-residual, 0, 0, 0, 0, 0)
    state = Stream(q)
    for row in data:
        assert state.add(*row) == 0
    fees = sum(t[2] for t in data)
    marks = audit(state, (1, 1, 1), n-1, fees)
    val = state.add(*final)
    assert val == fees + q*(n*(n+1)//2) - n*residual
    assert state.recover() == [q-residual] + [q]*(n-1) + [0]
    assert plan_cost(q, data+[final], state.recover()) == val
    audit(state, (1, 1, 1), n, fees)
    u = state.u
    assert u.root.n == u.serial and state.tree is None
    assert state.folds >= n-2
    return dict(periods=n+1, marks_before_fold=len(marks), folds=state.folds,
                reserved_ids=u.serial, melds=u.melds, intersections=u.intersections,
                rotations=u.singles+u.doubles, rotation_volume=u.volume,
                repaired_copies=u.repairs, terminal_cost=str(val))


if __name__ == '__main__':
    tied_dictionary()
    special()
    exhaustive()
    random_integer()
    random_rational()
    stresses = [stress(n) for n in (128, 256, 512, 1024)]
    print(json.dumps(dict(seed=SEED, integer_seed=42, status='pass',
                          tests=dict(stats), stress=stresses),
                     indent=2, sort_keys=True))

