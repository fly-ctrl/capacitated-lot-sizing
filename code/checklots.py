#!/usr/bin/env python3
"""Independent exact checker for the lot-sizing certificate.

The stock simulation proves the upper bound on the minimum fee. To check
the lower bound for arbitrary production decisions, count the periods
with zero production. Stock available at a and nonnegativity at c imply
  q * #closed[a,c] <= H[a] + sum_{i=a}^c (q - D[i]).
The same inequality holds with any earlier starting index. As #closed
cannot decrease when extending the counted interval, the minimum right
side over earlier starts is valid. Only the terminal fee is certified.
"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def unique(pairs):
    result = dict(pairs)
    need(len(pairs) == len(result), 'duplicate JSON key')
    return result


def verify(instance, solution):
    it = iter(instance.split())
    n, q = int(next(it)), F(next(it))
    need(n >= 0 and q > 0, 'header')
    rows = [(F(next(it)), F(next(it)), F(next(it))) for _ in range(n)]
    need(next(it, None) is None and all(min(x) >= 0 for x in rows), 'invalid period')
    s = json.loads(solution, object_pairs_hook=unique)
    need(type(s) is dict and set(s) == {'k', 'production', 'cover', 'setup'}, 'fields')
    need(all(type(s[key]) is list for key in ('production', 'cover', 'setup')), 'arrays')
    need(all(type(x) is list and len(x) == 3 for x in s['cover']), 'cover triples')
    k = s['k']
    need(type(k) is int and 0 <= k <= n and len(s['setup']) == len(s['production']) == k, 'length')
    need(all(type(v) in (str, int) for v in s['setup']+s['production']), 'numbers')
    v = list(map(F, s['setup']))
    made = list(map(F, s['production']))
    maximum = 0
    stock = cost = prices = 0
    net = [0]
    available = [0]
    closed = [0]
    for i, (d, cap, price) in enumerate(rows):
        maximum = min(cap, maximum + q - d)
        if i == k:
            need(maximum < 0, 'no proof of infeasibility')
            break
        need(0 <= made[i] <= q, 'bad production')
        stock += made[i] - d
        need(0 <= stock <= cap, 'stock violation')
        prices += price
        cost += price * (made[i] > 0)
        closed.append(closed[-1] + (made[i] == 0))
        net.append(net[-1]+q-d)
        available.append(min(available[-1], cap-net[-1]))
    need(stock == 0 and cost == (v[-1] if k else 0), 'terminal stock or bill')
    delta = [0]*(k+1)
    bound = 0
    for a, c, z in s['cover']:
        need(type(a) is int and type(c) is int and type(z) in (str, int), 'interval')
        z = F(z)
        need(0 <= a <= c < k and z > 0, 'interval')
        t = closed[c+1] - closed[a]
        width = net[c+1] + available[a]
        need(t*q <= width and (t == c-a+1 or (t+1)*q > width), 'interval slack')
        delta[a] += z
        delta[c+1] -= z
        bound += z*t
    level = 0
    for i in range(k):
        level += delta[i]
        need(level >= rows[i][2], 'missing charge')
        need(made[i] != 0 or level == rows[i][2], 'slack at closed period')
    need(prices - bound == cost, 'gap')
    return k, cost


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('usage: checklots.py INSTANCE SOLUTION')
    try:
        print('PASS (length, terminal fee)', *verify(*(Path(x).read_text() for x in sys.argv[1:])))
    except (ValueError, StopIteration, ZeroDivisionError, TypeError, KeyError) as exc:
        sys.exit(f'certificate rejected ({exc or "truncated"})')
