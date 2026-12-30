#!/usr/bin/env python3
"""Standalone linear-operation primal / interval-cover checker.

No calls to either optimizer, no optimization, no floating point. For stock,
replay the account itself. This certifies the value and plan at the longest
feasible prefix. Intermediate prefix profits require their own checks.
"""
from fractions import Fraction
from pathlib import Path
import sys


def require(test, desc):
    if not test:
        raise ValueError(desc)


def verify(instance, answer):
    data = iter(instance.split())
    out = iter(answer.split())
    mode = next(data)
    n, q = int(next(data)), Fraction(next(data))
    require(mode in ('stock', 'clock', 'jobs') and n >= 0 and q > 0, 'instance header')
    stock = Fraction(next(data)) if mode == 'stock' else None
    require(stock is None or stock >= 0, 'initial stock')
    E, prev = stock, None
    rows, inputs = [], []
    for i in range(n):
        a, b, w = (Fraction(next(data)) for _ in range(3))
        inputs.append((a, b, w))
        if stock is not None:
            require(a >= 0, 'capacity')
            E += b
            r, d = max(0 if prev is None else prev, E - a), E
        else:
            r, d = a, b
            require(prev is None or r >= prev, 'release order')
            if mode == 'jobs':
                require(d >= r and (i == 0 or d >= inputs[i-1][1]), 'agreeable order')
        prev = r
        if i == len(rows) and r <= d:
            rows.append((r, d, w))
    require(next(data, None) is None, 'trailing input')
    k, value, m = int(next(out)), Fraction(next(out)), int(next(out))
    require(k == len(rows) and m >= 0, 'feasible length or term count')
    values = [Fraction(next(out)) for _ in range(k)]
    require(value == (values[-1] if k else 0), 'endpoint profit')
    bits = [int(next(out)) for _ in range(k)]
    count = [0]
    time = rows[0][0] if k else 0
    profit = 0
    for i, (r, d, w) in enumerate(rows):
        bit = bits[i]
        require(bit in (0, 1), 'nonbinary decision')
        time = max(time, r) + q * bit
        require(time <= d, f'clock failure at {i}')
        if stock is not None:
            cap, s, _ = inputs[i]
            stock = min(cap, stock + s) - bit * q
            require(stock >= 0, f'overdraft at {i}')
        count.append(count[-1] + bit)
        profit += w * bit
    require(value == profit, 'profit')
    # Every cover term must bind. At the chosen count t, either length is
    # attained or the next integer count exceeds the temporal width.
    change = [0] * (k+1)
    cost = 0
    for _ in range(m):
        i, j, z = int(next(out)), int(next(out)), Fraction(next(out))
        require(0 <= i <= j < k and z > 0, 'bad interval')
        t = count[j+1] - count[i]
        require(t == j-i+1 or (t+1)*q > rows[j][1]-rows[i][0], 'slack interval')
        cost += z*t
        change[i] += z
        change[j+1] -= z
    require(next(out, None) is None, 'trailing output')
    level = 0
    for i, (_, _, w) in enumerate(rows):
        level += change[i]
        require(level >= w, f'uncovered weight at {i}')
        require(not bits[i] or level == w, 'slack at selected job')
    require(cost == profit, 'nonzero duality gap')
    return k, value, m


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: proofcheck.py INSTANCE SOLUTION')
    try:
        print('PASS (length, terminal value, terms)', *verify(*(Path(x).read_text() for x in sys.argv[1:])))
    except (StopIteration, ValueError, ZeroDivisionError) as exc:
        sys.exit(f'certificate rejected ({exc or "truncated"})')

