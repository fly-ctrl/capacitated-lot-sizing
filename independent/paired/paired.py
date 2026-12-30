"""Exact rational tests of the single-call, paired narrow-warehouse reduction.

All unit production and holding rates are 1. No imports from any solver.
Indices of periods and block vertices start at zero.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, permutations, product
from math import lcm
from random import Random
import json


def cost(q, H, M, demand, fee, plan):
    stock = total = F(0)
    for d, f, u in zip(demand, fee, plan, strict=True):
        stock += u-d
        assert 0 <= u <= M*q and 0 <= stock and (H is None or stock <= H)
        total += u+stock+f*(-(-u//q))
    assert stock == 0
    return total


def oracle(q, H, M, demand, fee):
    """Continuous optimum by anchored vertex residues, not a unit inventory grid."""
    numbers = [q, *demand, *fee] + ([] if H is None else [H])
    scale = lcm(*(v.denominator for v in numbers))
    unit = int(q*scale)
    bound = None if H is None else int(H*scale)
    prefix = [0]
    for d in demand:
        prefix.append(prefix[-1]+int(d*scale))
    residues = {p % unit for p in prefix}
    if bound is not None:
        residues.update((p+bound) % unit for p in prefix[1:-1])
    now, back = {0: 0}, []
    for i, f in enumerate(fee, 1):
        d, charge = prefix[i]-prefix[i-1], int(scale*f)
        top = prefix[-1]-prefix[i]
        if bound is not None:
            top = min(top, bound)
        nxt, pred = {}, {}
        for r in sorted(residues):
            for end in range((r-prefix[i]) % unit, top+1, unit):
                for start, old in now.items():
                    made = end+d-start
                    if not 0 <= made <= M*unit:
                        continue
                    value = old+made+end+charge*((made+unit-1)//unit)
                    if end not in nxt or value < nxt[end]:
                        nxt[end], pred[end] = value, start
        assert nxt
        now = nxt
        back.append(pred)
    end, plan = 0, []
    for i in range(len(demand)-1, -1, -1):
        start = back[i][end]
        plan.append(F(end+prefix[i+1]-prefix[i]-start, scale))
        end = start
    plan.reverse()
    value = F(now[0], scale)
    assert end == 0 and cost(q, H, M, demand, fee, plan) == value
    return value, plan


def parameters(n, q, H):
    assert 0 < H < q
    delta = q-H
    d = min(n//16, H//(8*delta))
    if d < 2:
        return None
    B, spare = divmod(n, 8*d+4)
    a = 4*B+spare
    assert a == n-8*d*B and (4*d+3)*delta < H and B >= 1
    assert n <= 20*B*d and 8*d <= min(n, H/delta) <= 32*d
    return d, B, spare, a, 1+a+n*H


def block(q, H, order, x, tally):
    """Build the instance from x alone. order is used only to check witnesses."""
    d, delta = len(order), q-H
    assert sorted(order) == list(range(1, d+1))
    assert all(2*delta <= z <= (4*d+2)*delta for z in x)
    y = [(4*j-1)*delta for j in range(1, d+1)]
    v = [z for a in x for z in (a, F(0))] + [(4*d+2)*delta]
    v += [z for b in y for z in (F(0), delta+b)]
    left, right = list(range(0, 2*d, 2)), list(range(2*d+2, 4*d+1, 2))
    assert len(v) == 4*d+1
    base = [int(a > b) for a, b in zip(v, v[1:])]
    demand = [q*(1-z)+v[i]-v[i+1] for i, z in enumerate(base)]
    changes = [0]*len(v)
    for a, b in zip(left, right, strict=True):
        changes[a] += 1
        changes[b] -= 1
    weights = list(accumulate(changes[:-1]))
    assert all(0 < u < q for u in demand) and min(weights) > 0
    assert sum(w*z for w, z in zip(weights, base)) == d*(d+1)
    low = []
    for a, j in zip(left, order):
        span = H+v[right[j-1]]-v[a]
        assert span//q == int(v[a] <= y[j-1])
        if span == q:
            tally["segment_equalities"] += 1
        if span >= q:
            low.append(y[j-1])
    if low:
        t = low[0]
        marked = [int(z <= t) for z in v[:2*d]]+[0]
        marked.extend(u for b in y for u in (1, int(b < t)))
        assert all(z <= t if bit else z >= t+delta for bit, z in zip(marked, v))
        selected = [z+marked[i]-marked[i+1] for i, z in enumerate(base)]
        assert all(z in (0, 1) for z in selected)
        assert sum(w*z for w, z in zip(weights, selected)) == d*(d+1)+1
    else:
        selected = base
    # Construct just the witness. The optimization oracle never sees it.
    entry, production = F(0), []
    for z, u in zip(reversed(selected), reversed(demand)):
        xmade = min(q*(1-z), u+entry)
        entry += u-xmade
        assert 0 <= entry <= H and (xmade == 0) == bool(z)
        production.append(xmade)
    tally["main_blocks"] += 1
    return demand, weights, production[::-1], entry, bool(low)


def paired(n, q, H, groups, tally):
    """All original and reflected blocks go through one optimizer invocation."""
    d, B, spare, a, K = parameters(n, q, H)
    assert B == len(groups)
    demand, fee, witness, shifted = [], [], [], 0
    for order, relative in groups:
        assert len(order) == len(relative) == d
        for reflect in (False, True):
            ranks = [d+1-j if reflect else j for j in order]
            x = [(4*(d+1)-u if reflect else u)*(q-H) for u in relative]
            D, w, u, entry, improves = block(q, H, ranks, x, tally)
            demand += [q-H/2]*2+D
            fee += [F(1)]*2+[K*v for v in w]
            witness += [q-H/2+entry/2]*2+u
            shifted += improves
    demand += [q/2]*spare
    fee += [F(1)]*spare
    witness += [q/2]*spare
    assert len(demand) == len(fee) == n and min(fee) > 0 and all(0 < u < q for u in demand)
    total = sum(demand)+sum(fee)
    threshold = K*2*B*d*(d+1)+a
    feasible = cost(q, H, 1, demand, fee, witness)
    value, _ = oracle(q, H, 1, demand, fee)
    assert value <= feasible
    gap = total-value-threshold
    radius = max(abs(x-4*j) for order, v in groups for j, x in zip(order, v))
    assert (gap <= 0) == (radius < 1)
    assert bool(shifted) == (radius >= 1)
    if shifted:
        assert total-feasible-threshold >= 1
    tally["one_call_instances"] += 1
    tally["centers" if not radius else "interior" if radius < 1 else
          "boundary" if radius == 1 else "outside_probes"] += 1
    tally["multigroup"] += B > 1
    tally["spare_periods_present"] += spare > 0
    tally["max_B"] = max(tally["max_B"], B)
    tally["max_n"] = max(tally["max_n"], n)
    return value, total, threshold, gap


def reduction_tests():
    tally = Counter()
    for n, q, H in [(32, 17, 16), (40, 17, 16), (48, 25, 24)]:
        q, H = F(q), F(H)
        d, B, *_ = parameters(n, q, H)
        grid = [(order, [4*j+u for j, u in zip(order, shifts)])
                for order in permutations(range(1, d+1))
                for shifts in product((-1, 0, 1), repeat=d)]
        for groups in product(grid, repeat=B):
            paired(n, q, H, groups, tally)

    rng = Random(1503397)
    sizes = [
        (39, F(17), F(16)), (60, F(17), F(16)),
        (74, F(1), F(24, 25)), (104, F(1), 1-F(1, 2**70)),
        (103, F(3, 7), F(48, 119)), (64, F(1, 10**8), F(16, 17*10**8)),
        (128, F(17), F(16)), (114, F(49), F(48))]
    for n, q, H in sizes:
        d, B, *_ = parameters(n, q, H)
        for turn in range(3):
            orders = [rng.sample(range(1, d+1), d) for j in range(B)]
            paired(n, q, H, [(r, [4*j for j in r]) for r in orders], tally)
            groups = [(r, [4*j+F(rng.randrange(-8, 9), 9) for j in r]) for r in orders]
            k, i = turn % B, rng.randrange(d)
            for sign in (-1, 1):
                for offset in (-1, 0, 1):
                    groups[k][1][i] = 4*orders[k][i]+sign*(1+F(offset, 2**89))
                    paired(n, q, H, groups, tally)

    for n in range(1, 258):
        for ratio in (F(1, 100), F(16)-F(1, 2**100), F(16), F(16)+F(1, 2**100),
                      F(24), F(56), F(2**121)):
            H = ratio/(1+ratio)
            result = parameters(n, F(1), H)
            assert bool(result) == (n >= 32 and ratio >= 16)
            tally["parameter_checks"] += 1
    return dict(tally)


def multiplicity_tests():
    q, tally = F(5, 7), Counter()
    for H in (F(0), q/2**100, q/2, q, 13*q/5, q*100, None):
        for n, M in product((1, 2, 3), repeat=2):
            grid = [q*j/2 for j in range(1, 2*M+1)]
            data = list(product(grid, repeat=n))
            for k in range(1, M+1):
                for e in (-1, 1):
                    b = k*q+q*F(e, 2**103)
                    if 0 < b <= M*q:
                        data.append((b,)+(q,)*(n-1))
            equality = 0
            for D in data:
                value, u = oracle(q, H, M, D, [1]*n)
                gap = value-(1+1/q)*sum(D)
                assert gap >= 0 and (gap == 0) == all(x % q == 0 for x in D)
                if gap == 0:
                    assert tuple(u) == D
                    equality += 1
                tally["cost_queries"] += 1
                tally["better_than_just_in_time"] += value < cost(q, H, M, D, [1]*n, D)
            assert equality == M**n
            tally["equality_points"] += equality
            tally["horizon_capacity_triples"] += 1
        for n in (1, 2, 5, 8):
            D = [q-q/(2*n)]*n
            for i in range(n):
                fees = [F(1)]*n
                fees[i] += F(1, 2**93)
                value, u = oracle(q, H, 1, D, fees)
                assert value == sum(D)+sum(fees) and u == D
                tally["linear_fee_perturbations"] += 1
    assert tally["better_than_just_in_time"] > 0
    return dict(tally)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    print(json.dumps({"paired": reduction_tests(), "multiplicity": multiplicity_tests()},
                     sort_keys=True, indent=2))
