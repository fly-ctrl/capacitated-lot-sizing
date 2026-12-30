"""Independent stock-space oracles, with no WW or threshold logic.

All inputs are rational. The direct oracle traverses a full stock lattice.
The sparse oracle traverses cumulative production coordinates sufficient for
all vertices of each fixed batch-count polytope. See README.md.
"""
from fractions import Fraction as F
from math import lcm


def normalize(periods):
    return [tuple(map(F, row[:5])) + ((int(row[5]) if len(row) == 6 else 1),)
            for row in periods]


def scales(q, periods, terminal=0):
    lengths = [F(q), F(terminal)]
    rates, fees = [], []
    for d, h, f, p, c, _ in periods:
        lengths.extend((d, h))
        rates.extend((p, c))
        fees.append(f)
    return tuple(lcm(*(x.denominator for x in group))
                 for group in (lengths, rates, fees))


def scaled(q, periods, terminal):
    periods = normalize(periods)
    L, P, F0 = scales(q, periods, terminal)
    K = L * P * F0

    def exact(x):
        assert x.denominator == 1
        return x.numerator

    data = [(exact(d * L), exact(h * L), exact(f * K),
             exact(p * P * F0), exact(c * P * F0), m)
            for d, h, f, p, c, m in periods]
    return exact(F(q) * L), data, K, exact(F(terminal) * L)


def lattice(q, periods):
    """Every prefix, all integral ending stocks. Small common grids only."""
    q, data, K, _ = scaled(q, periods, 0)
    costs = {0: 0}
    out = []
    for d, H, fee, rate, hold, m in data:
        nxt = {}
        for prev, val in costs.items():
            for amount in range(max(0, d - prev), min(m*q, d + H - prev) + 1):
                stock = prev + amount - d
                trial = val + fee*((amount + q - 1)//q) + rate*amount + hold*stock
                if stock not in nxt or nxt[stock] > trial:
                    nxt[stock] = trial
        if not nxt:
            break
        costs = nxt
        out.append({z: F(v, K) for z, v in costs.items()})
    return out


def vertices(q, periods, terminal=0):
    """Sparse continuous-state oracle. Prefix minima and final exact-stock cost."""
    q, data, K, terminal = scaled(q, periods, terminal)
    anchors, M, total = {0}, 0, 0
    for d, H, _, _, _, m in data:
        M += m
        total += d
        anchors.update((total, total + H))
    anchors.add(total + terminal)
    keys = sorted({a + k*q for a in anchors for k in range(-M, M+1)
                   if 0 <= a + k*q <= M*q})
    out, prev, total = [], {0: 0}, 0
    for d, H, fee, rate, hold, m in data:
        total += d
        nxt = {}
        for z in keys:
            if total <= z <= total + H:
                best = None
                for y, v in prev.items():
                    x = z - y
                    if 0 <= x <= m*q:
                        alt = v + fee*((x + q - 1)//q) + rate*x + hold*(z - total)
                        if best is None or alt < best:
                            best = alt
                if best is not None:
                    nxt[z] = best
        if not nxt:
            return out, None
        prev = nxt
        out.append(F(nxt[total], K))
    key = total + terminal
    return out, F(prev[key], K) if key in prev else None


def plan_cost(q, periods, plan):
    """Direct physical playback, with no reliance on cutoff or stage values."""
    stock = total = F(0)
    for (d, H, f, p, h, m), amount in zip(normalize(periods), plan, strict=True):
        amount = F(amount)
        assert 0 <= amount <= q*m
        stock += amount - d
        assert 0 <= stock <= H
        total += f*(-((-amount)//q)) + p*amount + h*stock
    assert stock == 0
    return total

