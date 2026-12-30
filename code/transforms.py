"""Exact reductions for cumulative windows and orders discounted at the cap.

Only exact integer or Fraction inputs. Times are chronological in the input and
in the output. No extrapolation of the reversed cost to forward prefixes.
"""
from fractions import Fraction as F
import planww  # also makes the packaged mixed reference importable
from mixed import solve


def number(x):
    planww.require(type(x) in (int, F), 'use int or Fraction')
    return F(x)


def windows(q, rows):
    """Rows (lo, hi, reference, fee, unit, holding, max_batches).

    Bounds apply to cumulative production X. Charge holding*(X-reference).
    Return every feasible prefix bill ending at max(0, lo so far) and the
    production plan for the last such prefix. Stop at infeasibility.
    """
    q = number(q)
    planww.require(q > 0, 'positive batch size required')
    B = c = F(0)
    series, offsets = [], []
    for lo, hi, reference, fee, unit, holding, m in rows:
        lo, hi, reference, fee, unit, holding = map(number, (lo, hi, reference, fee, unit, holding))
        planww.require(type(m) is int and m >= 0 and fee >= 0, 'invalid limit or fee')
        if series:
            planww.require(unit <= series[-1][3] + series[-1][4], 'WW violation')
        new = max(B, lo)
        if hi < new:
            break
        series.append((new - B, hi - new, fee, unit, holding, m))
        B = new
        c += holding * (B - reference)
        offsets.append(c)
    values, production = solve(q, series)
    return [v + a for v, a in zip(values, offsets)], production


def discount(q, rows):
    """Rows (demand, after_stock_limit, regular, discounted, holding).

    Limit each order to q. Charge the discounted unit price only at q.
    Demands in [0,q], nonnegative discount, WW on regular prices, zero ends.
    Return (cost, orders) for this one horizon. This transformation is offline.
    """
    q = number(q)
    planww.require(q > 0, 'positive cap required')
    a = []
    for row in rows:
        d, H, regular, reduced, h = map(number, row)
        planww.require(0 <= d <= q and H >= 0 and regular >= reduced, 'invalid order row')
        if a:
            planww.require(regular <= a[-1][2] + a[-1][4], 'WW violation')
        a.append((d, H, regular, reduced, h))
    rev = []
    offset = F(0)
    for j in reversed(range(len(a))):
        d, _, regular, reduced, _ = a[j]
        H = a[j-1][1] if j else F(0)
        h = a[j-1][4] if j else F(0)
        rev.append((q-d, H, (regular-reduced)*q, -regular, h, 1))
        offset += reduced*q
    values, production = solve(q, rev)
    # Ordering the demand exactly in each period is feasible.
    if len(values) != len(a):
        raise ArithmeticError('a just-in-time instance was rejected')
    return (values[-1] if values else F(0)) + offset, [q-u for u in reversed(production)]
