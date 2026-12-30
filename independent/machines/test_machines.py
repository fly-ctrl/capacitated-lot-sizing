"""Small exact tests. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations_with_replacement as ordered, product
from random import Random

from exploration import schedules, scores
from machines import compressed_graph, solve, flip, ranges
from verify import verify


def cumulative(mask, n):
    return tuple((mask & ((1 << k)-1)).bit_count() for k in range(n+1))


def check_graph(jobs, m, q, tally):
    n = len(jobs)
    size, arcs = compressed_graph(jobs, min(m, max(1, n)), q)
    origins = [{} for _ in range(size)]
    windows = {}
    for u, v, c in arcs:
        if u <= n and v <= n:
            assert abs(u-v) == 1 and c == int(v > u)
            continue
        if u <= n:
            origins[v][u] = c
        elif v > n:
            assert u < v and c == 0
            assert not origins[u].keys() & origins[v].keys()
            origins[v].update(origins[u])
        else:
            for a, z in origins[u].items():
                assert a < v and (a, v) not in windows
                windows[a, v] = c+z
    assert len(windows) == n*(n+1)//2
    for (a, b), c in windows.items():
        cap = m*((jobs[b-1][1]-jobs[a][0]) // q)
        assert min(c, b-a) == min(cap, b-a)
    tally["compressed_intervals"] += len(windows)


def inspect(jobs, m, q, tally, closure):
    n = len(jobs)
    direct = schedules(jobs, min(m, max(n, 1)), q)
    check_graph(jobs, m, q, tally)
    caps = [(a, b, m*((jobs[b-1][1]-jobs[a][0]) // q))
            for b in range(1, n+1) for a in range(b)]
    p = [cumulative(mask, n) for mask in range(1 << n)]
    possible = [x for x, tab in enumerate(direct) if tab]
    lookup = {p[x]: x for x in possible}
    moves = {}
    for x, z in enumerate(p):
        assert bool(direct[x]) == all(z[b]-z[a] <= c for a, b, c in caps)
        if not direct[x]:
            continue
        tight = []
        for a, b, c in caps:
            pred = (z[a] % m == z[b] % m and
                    q*z[a]-m*jobs[a][0] < q*z[b]-m*jobs[b-1][1]+m*q)
            assert pred == (z[b]-z[a] == c)
            tally["tight_tests"] += 1
            if pred:
                tight.append((a, b))
        if closure:
            tight += [(i, i+1) if x >> i & 1 else (i+1, i) for i in range(n)]
            moves[x] = set()
            for bits in product((0, 1), repeat=n+1):
                new = tuple(t-v+bits[0] for t, v in zip(z, bits))
                closed = all(bits[a] <= bits[b] for a, b in tight)
                assert closed == (new in lookup)
                if closed:
                    moves[x].add(lookup[new])
                tally["cut_tests"] += 1
    tally["window_instances"] += 1
    tally["subsets"] += len(direct)
    return possible, p, moves


def compare(jobs, m, q, data, tally):
    n = len(jobs)
    possible, prefixes, moves = data
    cost = scores(jobs)
    best = max(cost[i] for i in possible)
    optimum = {prefixes[i] for i in possible if cost[i] == best}
    # Directly test the sharper nonnegative-weight multiplier n on every feasible mask.
    bonus = {i: n*cost[i] + sum(prefixes[i]) for i in possible}
    high = max(bonus.values())
    greatest = tuple(map(max, zip(*optimum)))
    assert {prefixes[i] for i in possible if bonus[i] == high} == {greatest}
    assert greatest in optimum
    tally["sharp_multiplier"] += 1
    for i, candidates in moves.items():
        assert (cost[i] < best) == any(cost[y] > cost[i] for y in candidates)
        tally["cut_optima"] += 1
    result, p, adj, rev = solve(jobs, m, q, details=True)
    d = verify(jobs, m, q, result)
    assert result["value"] == best and tuple(p) in optimum
    for a in range(n+1):
        span = ranges(p, adj, rev, a)
        lower, upper = [], []
        for b, (lo, hi) in enumerate(span):
            values = {z[b]-z[a] for z in optimum}
            assert values == set(range(lo, hi+1))
            assert (lo, hi) == (-d[b][a], d[a][b])
            lower.append(lo)
            upper.append(hi)
            tally["ordered_pairs"] += 1
        assert tuple(t-lower[0] for t in lower) in optimum
        assert tuple(t-upper[0] for t in upper) in optimum
    for i, label in enumerate(result["status"]):
        bits = {z[i+1]-z[i] for z in optimum}
        assert label == ("optional" if len(bits) == 2 else "required" if 1 in bits else "excluded")
        other = flip(p, adj, i)
        if label == "optional":
            assert tuple(other) in optimum
            assert p[i+1]-p[i] != other[i+1]-other[i]
            tally["flips"] += 1
        else:
            assert other is None
    tally["weighted_instances"] += 1
    tally["cover_terms"] += len(result["certificate"])
    tally["support_cycles"] += result["stats"]["support_cycles"]


def exhaustive():
    tally = Counter()
    for n in range(5):
        timeline = range(4 if n < 4 else 3)
        for r in ordered(timeline, n):
            for d in ordered(timeline, n):
                if any(t > u for t, u in zip(r, d)):
                    continue
                jobs = [(a, b, 0) for a, b in zip(r, d)]
                for m, q in product((1, 2, 3), repeat=2):
                    data = inspect(jobs, m, q, tally, True)
                    for w in product((0, 1), repeat=n):
                        compare(list(zip(r, d, w)), m, q, data, tally)
    return tally


def random_tests():
    tally = Counter()
    rng = Random(150033)
    for k in range(500):
        n = rng.randrange(1, 8)
        m = rng.choice((1, 2, 3, 5, 10**30))
        q = Q(rng.randrange(1, 8), rng.randrange(1, 6))
        r = d = Q(-10**90 if k % 9 == 0 else -2)
        jobs = []
        for i in range(n):
            if i == n//2 and k % 11 == 0:
                r += 10**78
            r += Q(rng.randrange(4), rng.randrange(1, 9))
            d = max(r, d)+Q(rng.randrange(6), rng.randrange(1, 9))
            w = rng.randrange(6)+(10**60 if k % 17 == 0 and i % 2 == 1 else 0)
            jobs.append((r, d, w))
        data = inspect(jobs, m, q, tally, n <= 5)
        compare(jobs, m, q, data, tally)
    return tally


def adversarial():
    cases = [
        ([(0, 3, 5)]*4, 2, 2),  # floor inside m would allow 3 instead of 2
        ([(0, 1, 0)]*6, 3, 2),
        ([(0, 0, 2)]*4, 1, 1),
        ([(i, i+10, 0) for i in range(7)], 2, 2),
        ([(0, 1, 1)]*3, 1, 1),  # extremes alone miss the middle job's flexibility
        ([(1, 3, 3), (1, 4, 4), (2, 4, 5)], 2, 2),
        ([(i, i+2, 1+(i % 2)) for i in range(8)], 2, 2),
        ([(0, 2, 8), (1, 3, 6), (1, 3, 7), (2, 4, 8), (3, 5, 7), (3, 5, 7)], 2, 2),
        ([(0, 1-Q(1, 10**100), 10**135), (1, 2, 10**138)], 10**70, 1),
        ([(0, 1, 2), (1, 10**90, 3), (10**90, 10**90+1, 4)], 1, 1),
        ([(Q(i, 3), Q(i+5, 3), i % 3) for i in range(7)], 2, Q(5, 3)),
    ]
    tally = Counter()
    for jobs, m, q in cases:
        data = inspect(jobs, m, q, tally, True)
        compare(jobs, m, q, data, tally)
    return tally


def reject_errors():
    for jobs, m, q in [
            ([(0, 0, -1)], 1, 1), ([(1, 0, 1)], 1, 1),
            ([(3, 3, 1), (0, 4, 1)], 1, 2), ([(0, 4, 1), (1, 3, 1)], 1, 2),
            ([], 0, 1), ([], 1, 0), ([], 1, 0.5)]:
        try:
            solve(jobs, m, q)
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    jobs, m, q = [(0, 1, 3)]*3, 1, 1
    result = solve(jobs, m, q)
    for mutate in [
            lambda z: z["assignment"].append(z["assignment"][0]),
            lambda z: z["assignment"][0].__setitem__(2, "-1"),
            lambda z: z["assignment"][0].__setitem__(0, 2), # optimal but smaller prefix
            lambda z: z.__setitem__("value", 9),
            lambda z: z["certificate"].clear(),
            lambda z: z["certificate"][0].__setitem__(2, 4),
            lambda z: z["status"].__setitem__(1, "required"),
            lambda z: z["prefix_count_ranges"][1].__setitem__(0, 1)]:
        z = deepcopy(result)
        mutate(z)
        try:
            verify(jobs, m, q, z)
        except ValueError:
            continue
        raise AssertionError("bad certificate accepted")
    jobs = [(0, 2, 1)]*2
    clash = solve(jobs, 1, 1)
    clash["assignment"][1][2:] = ["0", "1"]
    try:
        verify(jobs, 1, 1, clash)
    except ValueError as exc:
        assert str(exc) == "overlapping jobs"
    else:
        raise AssertionError("overlapping jobs accepted")
    return 16


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    for fn in (adversarial, random_tests, exhaustive):
        print(fn.__name__, dict(sorted(fn().items())), flush=True)
    print("rejections", reject_errors())
