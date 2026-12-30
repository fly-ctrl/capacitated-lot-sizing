#!/usr/bin/env python3
"""Exact capacitated lot sizing with setup charges only.

Input starts with n q. Each next triple is demand, end stock bound, setup
price. Use rational numbers such as 17/5. Stock starts and ends at 0.
Output is a JSON record for the longest feasible prefix. Fractions are
printed as strings. Uses the dynamic-universe implementation, one pass
before recovery. See checklots.py for an independent plan / bound test.
"""
from fractions import Fraction
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'independent' / 'structure'))
from stream import Stream


def produce(q, periods):
    """Periods can be a single-use iterable. Zero-based closed intervals."""
    if q <= 0:
        raise ValueError('capacity must be positive')
    engine = Stream(q)
    prefix, kept = [], []
    E = H = r = price = 0
    for demand, bound, charge in periods:
        if min(demand, bound, charge) < 0:
            raise ValueError('demand, inventory cap and setup cost must be nonnegative')
        r = max(r, E-H)
        E += q-demand
        if r > E:
            break
        H = bound
        price += charge
        prefix.append(price - engine.add(r, E, charge))
        kept.append(demand)

    closed, cover = engine.finish()
    make, after = [], 0
    for bit, demand in zip(reversed(closed), reversed(kept)):
        before = max(0, after + demand - (1-bit)*q)
        make.append(demand + after - before)
        after = before
    if after != 0:
        raise ArithmeticError('recovery needs nonzero initial inventory')
    return prefix, make[::-1], cover


def parse(text):
    it = iter(text.split())
    n = int(next(it))
    q = Fraction(next(it))
    if n < 0:
        raise ValueError('negative number of periods')
    periods = [(Fraction(next(it)), Fraction(next(it)), Fraction(next(it))) for i in range(n)]
    if next(it, None) is not None or any(min(row) < 0 for row in periods):
        raise ValueError('trailing or invalid period')
    return q, periods


def render(result):
    prefix, make, cover = result
    return json.dumps(dict(k=len(prefix), setup=list(map(str, prefix)),
                           production=list(map(str, make)),
                           cover=[[a, c, str(z)] for a, c, z in cover]),
                      ensure_ascii=False, indent=2)+'\n'


if __name__ == '__main__':
    try:
        sys.stdout.write(render(produce(*parse(sys.stdin.read()))))
    except (StopIteration, ZeroDivisionError, ValueError) as exc:
        sys.exit(f'invalid input ({exc or "truncated"})')
