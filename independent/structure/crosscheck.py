#!/usr/bin/env python3
"""Independent checks for the structured scheduling notes.

Python 3.10+ standard library only. Run without -O. The label solver is a
deliberately slow list implementation. Arithmetic is exact throughout. Times
and memory figures from this script are not algorithmic performance claims.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import json

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

rng = Random(15933)
stats = Counter()


def masks(I, q, events):
    """Subset oracle. The only state in a history is actual available stock."""
    best = None
    for take in product((False, True), repeat=len(events)):
        b = I
        v = 0
        for bit, (cap, s, w) in zip(take, events):
            b = min(cap, b + s) - bit * q
            if b < 0:
                break
            v += bit * w
        else:
            best = max(v, best) if best is not None else v
    return best


def cash(I, q, events):
    """Exact-balance DP, no window transforms."""
    table = {I: 0}
    for cap, s, w in events:
        nxt = {}
        for b, val in table.items():
            p = min(b + s, cap)
            if p >= 0:
                nxt[p] = max(nxt.get(p, -1), val)
            if p >= q:
                nxt[p - q] = max(nxt.get(p - q, -1), val + w)
        table = nxt
        yield table


def vals(I, q, events):
    return [max(row.values(), default=None) for row in cash(I, q, events)]


def audit(I, q, events, full=True):
    """Exact list of labelled particles versus independent raw-stock oracles."""
    requests = []
    r, d, value = 0, I, 0
    active = []  # tuples (x, unique birth ID, source a, last fold c, mass)
    dead = []
    serial = 0
    for i, ((cap, s, w), table) in enumerate(zip(events, cash(I, q, events))):
        d += s
        r = max(r, d - cap)
        if full:
            assert masks(I, q, events[:i + 1]) == max(table.values(), default=None)
            stats["subset_prefixes"] += 1
        if d < r:
            assert not table
            stats["first_infeasible"] += 1
            break
        assert table
        dead += [a for a in active if a[0] <= r]
        active = [a for a in active if a[0] > r]
        need, threshold = w, None
        moved = []
        for x, key, a, c, mass in sorted(active, reverse=True):
            if not need:
                moved.append((x, key, a, c, mass))
            else:
                amount = min(need, mass)
                if amount < mass:
                    moved.append((x, key, a, c, mass - amount))
                    serial += 1
                    key = serial
                    stats["partial_splits"] += 1
                moved.append((x + q, key, a, c, amount))
                threshold = x + q
                need -= amount
        if need:
            serial += 1
            moved.append((r + q, serial, i, i - 1, need))
            threshold = r + q
        value += w
        requests.append((r, d, w, threshold))
        active = []
        for x, key, a, c, mass in moved:
            if x > d:
                jumps = -((d - x) // q)
                stats["crossed_two_or_more"] += (jumps >= 2)
                value -= jumps * mass
                x -= jumps * q
                c = i
                assert d - q < x <= d
            assert mass > 0
            (active if x > r else dead).append((x, key, a, c, mass))
        if len({x for x, *_ in active}) < len(active):
            stats["coincident_label_steps"] += 1
        labels = active + dead
        assert len(labels) == len({a[1] for a in labels}) == serial <= i + 1
        assert value == max(table.values())
        stats["feasible_prefixes"] += 1
        if full:
            jumps = set()
            for x, _, _, _, _ in active:
                while x > r:
                    jumps.add(x)
                    x -= q
            assert len(jumps) <= (i + 1) * (i + 2) // 2
            for t in jumps | {d - b for b in table} | {r, d}:
                at = value - sum(m * (-((t - x) // q)) for x, _, _, _, m in active if x > t)
                assert at == max(v for b, v in table.items() if d - b <= t)
                stats["curve_endpoints"] += 1
                if t > r:
                    before = value - sum(m * (((x - t) // q) + 1)
                                         for x, _, _, _, m in active if x >= t)
                    assert before == max(v for b, v in table.items() if d - b < t)
                    stats["curve_left_limits"] += 1
        e = d
        take = set()
        for j in range(i, -1, -1):
            _, upper, _, p = requests[j]
            e = min(e, upper)
            if p is not None and e >= p:
                e -= q
                take.add(j)
        b = I
        earned = 0
        for j, (cj, sj, wj) in enumerate(events[:i + 1]):
            b = min(cj, b + sj) - q * (j in take)
            assert b >= 0
            earned += wj * (j in take)
        assert value == earned
        tickets = []
        covered = [0] * (i + 1)
        net = 0
        for x, _, a, c, mass in labels:
            h, rem = divmod(x - requests[a][0], q)
            assert rem == 0 and h >= 0
            net += mass * h
            if c >= a:
                assert c <= i
                tickets.append((a, c, mass))
                for j in range(a, c + 1):
                    covered[j] += mass
        assert net == value
        for j, (_, _, reward, _) in enumerate(requests):
            if reward > covered[j]:
                tickets.append((j, j, reward - covered[j]))
        assert len(tickets) <= 2 * (i + 1)
        check = [0] * (i + 1)
        cost = 0
        for a, c, mass in tickets:
            bound = min(c - a + 1, (requests[c][1] - requests[a][0]) // q)
            assert bound == sum(j in take for j in range(a, c + 1))
            for j in range(a, c + 1):
                check[j] += mass
            cost += mass * bound
        assert cost == value
        for j, (_, _, reward, _) in enumerate(requests):
            assert check[j] >= reward
            if j in take:
                assert check[j] == reward
        stats["certificates"] += 1


def verify_signed():
    options = list(product((0, 2, 3), (-2, 0, 1, 3), (0, 1, 3)))
    for I, q in product((0, 2), (1, 2)):
        for ev in product(options, repeat=3):
            audit(I, q, ev)
            stats["signed_length3"] += 1
    for _ in range(1800):
        den = rng.randint(1, 11)
        q = F(rng.randint(1, 12), den)
        I = F(rng.randint(0, 50), den)
        lim = I
        events = []
        for _ in range(rng.randint(1, 9)):
            cap = F(rng.randint(1, 55), den)
            s = F(rng.randint(-int(lim * den), 20), den)
            lim = min(cap, lim + s)
            w = F(rng.randint(0, 26), rng.randint(1, 11))
            events.append((cap, s, w))
        audit(I, q, events)
        stats["rational_random"] += 1
    for size in (4, 11, 21, 49):
        q = 2**193 + 37
        I = size * q
        events = [(I, int(i != 0), i + 1) for i in range(size)]
        events += [(I, -I, 1), (I, 10**144, 4), (I, -I, 2)]
        audit(I, q, events, full=False)
        stats["huge_integer_cases"] += 1


def full_events(C, r, prices):
    return [(C, r[i] - (r[i - 1] if i else 0), w) for i, w in enumerate(prices)]


def verify_compression():
    for _ in range(3300):
        n = rng.randint(4, 60)
        k = rng.randint(1, (n - 1) // 3)
        q = rng.randint(1, 27)
        C = (n - k) * q + rng.randrange(q)
        r = [0]
        while len(r) < n:
            delta = rng.choice((0, 0, 0, rng.randrange(q), rng.randrange(2 * q), 0))
            r.append(r[-1] + delta)
        prices = [rng.randint(0, 9) for _ in r]
        orig = vals(C, q, full_events(C, r, prices))
        forced = set(sorted(range(k, n - k), key=lambda i: (prices[i], i))[k:])
        add = sum(prices[i] for i in forced)
        keep = [i for i in range(n) if i not in forced]
        C2 = C - len(forced) * q
        short = vals(C2, q, full_events(C2, [r[i] for i in keep], [prices[i] for i in keep]))
        assert len(short) == 3 * k
        for i, answer in enumerate(orig):
            if i < n - k:
                assert answer == sum(prices[:i + 1])
            else:
                assert answer == add + short[i - len(forced)]
            stats["center_prefixes"] += 1
        stats["center_instances"] += 1


def bridge(beta, alpha, q, xx, yy, strict=False):
    m = len(xx)
    C = beta * q + alpha
    jobs = []
    wiggle = F(alpha, 8) if strict else 0
    for i, x in enumerate(xx):
        jobs.extend([(i * q + x, i + 1), (i * q + x + wiggle, i + 1),
                     ((i + 1) * q - wiggle, i + 1)])
    if strict:
        jobs += [(m * q - wiggle * F(j, beta), m) for j in range(beta - 1, 0, -1)]
    else:
        jobs += [(m * q, m)] * (beta - 1)
    for j, y in enumerate(yy):
        jobs.extend([((m + j) * q, m - j), ((m + j + 1) * q + y - alpha, m - j)])
    r, prices = zip(*jobs)
    assert sorted(r) == list(r)
    if strict:
        assert all(a < b for a, b in zip(r, r[1:]))
        stats["strict_release_cases"] += 1
    income = vals(C, q, full_events(C, r, prices))[-1]
    deficit = max(sum(x <= t for x in xx) - sum(y < t for y in yy) for t in xx)
    assert income == m * (m + beta) + deficit
    stats["bridge_instances"] += 1
    stats["bridge_alpha_gt_q"] += alpha > q
    return not deficit


def verify_bridges():
    for q in range(2, 6):
        for alpha in range(1, 2 * q):
            xs = range(0, min(alpha + 1, q))
            ys = range(max(0, alpha - q), min(alpha + 1, q))
            for beta in (1, 3):
                for x in product(xs, repeat=2):
                    for y in product(ys, repeat=2):
                        bridge(beta, alpha, q, x, y)
    for h, ell, q, a, b in ((2, 2, 11, 13, 5), (3, 1, 19, 17, 1), (4, 1, 17, 18, 3)):
        u = max(0, a - q)
        y = [u + 2 * i - 1 for i in range(1, h + 1) for _ in range(ell)]
        for z in product(range(2 * h + 3), repeat=h * ell):
            l = bridge(b, a, q, [u + t for t in z], y)
            r = bridge(b, a, q, [u + 2 * h + 2 - t for t in z], y)
            target = [v + 1 - u for v in y]
            assert (l and r) == (sorted(z) == target)
            stats["reflection_tests"] += 1
            stats["reflection_acceptances"] += l and r
    for _ in range(430):
        q = F(rng.randint(1, 19), rng.randint(1, 7))
        alpha = F(rng.randint(1, 99), 100) * q
        m = rng.randint(1, 9)
        x = [F(rng.randint(0, 100), 100) * alpha for _ in range(m)]
        y = [F(rng.randint(0, 100), 100) * alpha for _ in range(m)]
        bridge(rng.randint(1, 17), alpha, q, x, y)
        stats["bridge_rationals"] += 1
    strict_rng = Random(15849)
    for _ in range(500):
        q = F(strict_rng.randint(1, 50), strict_rng.randint(1, 13))
        beta = strict_rng.choice((1, 2, 3, 4, 16))
        alpha = q * strict_rng.choice((F(1, 10**53), F(1, 5), F(5, 12), 1))
        m = strict_rng.randint(1, 8)
        x = [alpha * F(strict_rng.randint(0, 30), 60) for _ in range(m)]
        y = [alpha * F(strict_rng.randint(1, 30), 60) for _ in range(m)]
        bridge(beta, alpha, q, x, y, strict=True)


def verify_rotations():
    def check(a, b):
        assert 13 * max(a, b) <= 10 * (a + b)
    for k in range(1, 151):
        for A in range(1, 4 * k + 1):
            B = 4 * k + 1 - A
            if 5 * max(A, B) > 4 * (4 * k + 1):
                continue
            if 2 * B <= 5 * k:
                check(B, k)
                check(A, B + k)
                stats["single_rotations"] += 1
            else:
                for P in range(1, B):
                    Q = B - P
                    if 5 * max(P, Q) <= 4 * B:
                        check(A, P)
                        check(Q, k)
                        check(A + P, Q + k)
                        stats["double_rotations"] += 1


if __name__ == "__main__":
    verify_rotations()
    verify_bridges()
    verify_compression()
    verify_signed()
    print(json.dumps(dict(sorted(stats.items())), indent=2))

