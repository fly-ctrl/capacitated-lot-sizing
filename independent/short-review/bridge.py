#!/usr/bin/env python3
"""Exact checks of fixed-charge production lower bounds. No solver imports."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from random import Random
import json

if not __debug__:
    raise SystemExit("Keep Python assertions enabled.")

counts = Counter()


@dataclass
class Bridge:
    q: F
    H: F
    b: int
    delta: F
    gap: F
    u: list
    left: list
    right: list
    baseline: list
    demands: list
    fees: list


def frame(q, H, h, x, sigma, anchor=None):
    """The same construction handles H<=q and H>q."""
    assert h == len(x)
    q, H, sigma = F(q), F(H), F(sigma)
    b = -((-H) // q) - 1
    c = H - b * q
    eta = q - c
    assert 0 < c <= q and (4 * h + 3) * sigma < c
    if b == 0:
        assert sigma >= eta
    M = (4 * h + 2) * sigma if anchor is None else F(anchor)
    u, left, right = [], [], []
    for v in x:
        assert 0 < v < c
        left.append(len(u))
        u.extend((v, F(0)))
    u.append(M)
    for j in range(1, b + 2):
        u.append(M - (M + b * q) * F(j, b + 1))
    for j in range(1, h + 1):
        y = (4 * j - 1) * sigma
        right.append(len(u))
        u.append(eta + y - b * q)
        if j < h:
            u.append(-b * q)
    assert len(u) == 4 * h + b + 1
    assert max(u) - min(u) <= H
    closed = [int(a > z) for a, z in zip(u, u[1:])]
    demand = [q * (1 - bit) + u[i] - u[i + 1] for i, bit in enumerate(closed)]
    assert all(0 < v < q for v in demand)
    fees = [sum(a <= e < z for a, z in zip(left, right, strict=True)) for e in range(len(demand))]
    assert min(fees) > 0
    assert sum(t * k for t, k in zip(closed, fees)) == h * (h + 1 + b)
    return Bridge(q, H, b, q - H, sigma, u, left, right, closed, demand, fees)


def saving(B, bits):
    return sum(p * v for p, v in zip(B.fees, bits, strict=True))


def physical(q, H, demands, paid, initial=0):
    """Construct productions directly with no disposal and zero final stock."""
    maximum = initial
    for d, flag in zip(demands, paid, strict=True):
        maximum = min(H, maximum + flag * q - d)
        if maximum < 0:
            return None
    stock = 0
    production = []
    for d, flag in zip(reversed(demands), reversed(paid), strict=True):
        before = max(0, stock + d - flag * q)
        made = d + stock - before
        assert 0 <= made <= flag * q and 0 <= before <= H
        stock = before
        production.append(made)
    assert stock <= initial
    # The initial value is a maximum. The reversal selected an exact one.
    for d, made in zip(demands, reversed(production), strict=True):
        stock += made - d
        assert 0 <= stock <= H
    assert stock == 0
    return production[::-1]


def feasible(B, bits):
    return physical(B.q, B.H, B.demands, [1 - v for v in bits], B.H) is not None


def brute(B):
    """The only exhaustive decision here is whether to pay for each setup."""
    best = -1
    for bits in product((0, 1), repeat=len(B.demands)):
        counts["enumerated_open_patterns"] += 1
        if feasible(B, bits):
            best = max(best, saving(B, bits))
    return best


def witness(B, t):
    h = len(B.left)
    marks = [False] * len(B.u)
    for k in B.left:
        marks[k] = B.u[k] <= t
        marks[k + 1] = True
    for k in range(2 * h + 1, B.right[0]):
        marks[k] = B.u[k] < t + B.delta
    for j, k in enumerate(B.right):
        marks[k - 1] = True
        marks[k] = (4 * (j + 1) - 1) * B.gap < t
    return [v + marks[i] - marks[i + 1] for i, v in enumerate(B.baseline)]


def check_frame(B, at_center=False, enumerate_all=False):
    assert feasible(B, B.baseline)
    baseline = saving(B, B.baseline)
    if at_center:
        order = sorted(B.left, key=B.u.__getitem__)
        for a, z in zip(order, B.right, strict=True):
            assert (B.H + B.u[z] - B.u[a]) // B.q == 0
        if enumerate_all:
            assert brute(B) == baseline
        return
    exits = []
    for k in B.left:
        x = B.u[k]
        if any(x == (4 * j - 1) * B.gap for j in range(1, len(B.left) + 1)):
            exits.append(x)
    for t in exits:
        bits = witness(B, t)
        assert all(v in (0, 1) for v in bits)
        assert saving(B, bits) == baseline + 1
        assert feasible(B, bits)
        counts["marking_witnesses"] += 1
    if exits and enumerate_all:
        assert brute(B) >= baseline + 1


def counterexample():
    # Original unrestricted anchor at 3.5. A budget of 11 and storage of
    # 10 yields two adjacent pairs each allowing at most one closure.
    old = frame(11, 10, 1, [3], 1, F(7, 2))
    assert old.demands == [3, F(15, 2), F(7, 2), 7]
    assert brute(old) == saving(old, old.baseline) == 2
    assert not feasible(old, witness(old, 3))
    fixed = frame(11, 10, 1, [3], 1)
    assert brute(fixed) == 3
    assert feasible(fixed, witness(fixed, 3))
    counts["anchor_counterexample_and_repair"] += 1


def multi(q, H, h, B0, B1):
    """Concatenate one center, one boundary and one center, all helpers open."""
    helper_n = B0.b + 2
    load = q - H / helper_n
    assert 0 < load < q
    demands, paid, weights = [], [], []
    scale = 3 * helper_n + 1
    baseline = 0
    for B in (B0, B1, B0):
        demands += [load] * helper_n + B.demands
        paid += [1] * helper_n
        alt = witness(B, 3 * B.gap) if B is B1 else B.baseline
        paid += [1 - z for z in alt]
        weights += [1] * helper_n + [scale * w for w in B.fees]
        baseline += scale * saving(B, B.baseline)
    got = physical(q, H, demands, paid)
    assert got is not None
    closed = sum(w for w, prod in zip(weights, got, strict=True) if not prod)
    assert closed > baseline + 3 * helper_n
    counts["three_block_physical"] += 1


def check_all():
    counterexample()
    rng = Random(50483)
    for h in (1, 2, 4, 7):
        for q, H in ((F(60), F(59)), (F(60), F(60)),
                     (F(60), F(60) + F(1, 10**45)), (F(60), F(90)),
                     (F(60), F(120)), (F(60), F(123)), (F(60), F(667))):
            b = -((-H) // q) - 1
            sigma = (H - b * q) / (4 * h + 6)
            center = [4 * j * sigma for j in range(1, h + 1)]
            B0 = frame(q, H, h, center, sigma)
            B1 = frame(q, H, h, [3 * sigma] + center[1:], sigma)
            multi(q, H, h, B0, B1)
            check_frame(B0, True, h <= 2 and b <= 2)
            sets = list(product((-1, 0, 1), repeat=h)) if h <= 4 else [
                [rng.choice((-1, 0, 1)) for _ in center] for _ in range(120)]
            for masks in sets:
                x = [v + s * sigma for v, s in zip(center, masks)]
                rng.shuffle(x)
                z = [4 * (h + 1) * sigma - v for v in x]
                before = counts["marking_witnesses"]
                for arr in (x, z):
                    B = frame(q, H, h, arr, sigma)
                    check_frame(B, not any(masks), h <= 2 and b <= 2)
                if any(masks):
                    assert counts["marking_witnesses"] > before
                counts["box_pairs"] += 1
            for _ in range(25):
                x = [v + sigma * F(rng.randint(-19, 19), 20) for v in center]
                idx = rng.randrange(h)
                x[idx] = center[idx] + rng.choice((-1, 1)) * sigma
                rng.shuffle(x)
                z = [4 * (h + 1) * sigma - v for v in x]
                before = counts["marking_witnesses"]
                for arr in (x, z):
                    check_frame(frame(q, H, h, arr, sigma))
                assert counts["marking_witnesses"] == before + 1
                counts["random_face_pairs"] += 1


if __name__ == "__main__":
    check_all()
    print(json.dumps(dict(sorted(counts.items())), indent=2))

