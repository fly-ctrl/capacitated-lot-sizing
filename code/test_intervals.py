#!/usr/bin/env python3
"""Regression and differential tests. No cost cutoff is used by intervals.solve."""
from fractions import Fraction as F
from collections import Counter
from random import Random
from itertools import product
from subprocess import run
import json
import argparse
import intervals
import planww
import mixed
import oracle


def main():
    if not __debug__:
        raise RuntimeError("run with assertions")
    p = argparse.ArgumentParser()
    p.add_argument('binary')
    p.add_argument('--full', action='store_true')
    args = p.parse_args()
    rng = Random(1153021)
    checks = Counter()
    integer = []

    def cross(q, rows, direct=False, cpp=False):
        costs, x = intervals.solve(q, rows)
        k = len(costs)
        fast, y = mixed.solve(q, rows)
        assert fast == costs, (q, rows, fast, costs)
        for plan in (x, y):
            assert len(plan) == k
            assert oracle.plan_cost(q, rows[:k], plan) == (costs[-1] if k else 0)
        if direct:
            independent = oracle.vertices(q, rows)[0]
            assert costs == independent, (q, rows, costs, independent)
            checks['vertices'] += 1
        if cpp:
            integer.append((q, rows, costs))
        checks['instances'] += 1
        checks['prefixes'] += k
        checks['truncated'] += int(k < len(rows))
        checks['alternative_plans'] += int(x != y)

    def check_binary(cases, narrow=False, regen=False):
        data = []
        for q, rows, _ in cases:
            data.append(f'{len(rows)} {q}\n' +
                        ''.join(' '.join(map(str, r))+'\n' for r in rows))
        cmd = [args.binary, '--batch'] + (['--narrow'] if narrow else ['--intervals'] if regen else [])
        a = run(cmd, text=True, input=''.join(data), capture_output=True, check=True)
        lines = a.stdout.splitlines(keepends=True)
        assert len(lines) == 3*len(cases)
        for i, (q, rows, expected) in enumerate(cases):
            costs, plan = planww.parse_costs(''.join(lines[3*i:3*i+3]))
            assert costs == expected, (q, rows, costs, expected)
            assert oracle.plan_cost(q, rows[:len(costs)], plan) == (costs[-1] if costs else 0)
            checks['cpp_intervals' if regen else 'narrow' if narrow else 'integer'] += 1

    # Explicit policy distinctions including zero production and a tied breakpoint.
    cross(1, [], True, True)
    cross(1, [(F(1,2),1,1,0,4,1),(F(1,2),1,1,0,0,1)], True)
    cross(2, [(0,2,1,0,0,1),(2,0,10,0,0,1)], True, True)
    cross(2, [(0,2,1,0,0,1),(4,0,10,0,0,1)], True, True)
    cross(2, [(0,1,0,3,1,0),(1,0,0,4,0,0)], True, True)
    cross(5, [(1,3,5,1,3,1),(4,1,4,1,0,1)], True, True)
    # A tied family. Feasibility must survive zero capacities and late demands.
    types = [(0,1,0,0,0,0),(0,2,1,0,0,1),(0,1,1,0,1,2),
             (1,0,0,0,0,1),(1,1,0,0,1,0),(2,2,2,0,0,2),
             (3,5,1,0,1,1),(4,2,0,0,0,2)]
    for rows in product(types, repeat=4 if args.full else 2):
        cross(2, rows, True, True)
    for j in range(1800 if args.full else 55):
        rows = []
        n = rng.randrange(1, 47)
        q = rng.choice([1, 2, 10, 10007, 10**9])
        rate = rng.randrange(10)
        z = total = 0
        for i in range(n):
            m = rng.randrange(0, 7)
            if j % 3 == 0 and total < 10**15//q:
                m = rng.randrange(min(10**9, 10**15//q-total)+1)
            m = min(m, 10**15//q-total)
            total += m
            cap = rng.choice([0, q-1, rng.randrange(q)]) if j%2 else rng.choice(
                [10**15, q, q*5, rng.randrange(10**15+1)])
            d = rng.choice([0, q*m, rng.randrange(z+q*m+1)])
            if j % 4 == 0 and i == n-1:
                d = min(10**15, z+q*m+1)
            z = min(cap, z+q*m-d)
            h = rng.randrange(21)
            p = rng.randrange(rate+1)
            rate = p+h
            rows.append((d, cap, rng.choice([0, 1, 10**9, rng.randrange(10000)]), p, h, m))
        cross(q, rows, False, True)
    check_binary(integer)
    check_binary(integer,regen=True)
    check_binary([(q,r,c) for q,r,c in integer if all(z[1]<q for z in r)], True)
    for j in range(1300 if args.full else 35):
        # Speculation-free signed prices, unrelated denominators, compressed runs.
        n = rng.randrange(1, 15)
        q = F(rng.randint(1, 13), rng.randint(1, 11))
        rows = []
        rate = F(0)
        def f():
            return F(rng.randint(0, 99), rng.choice([1,2,3,7,13,17,47]))
        for i in range(n):
            m = rng.randrange(5) if j%3 else rng.getrandbits(60)
            D = rng.choice([f(), q*m, max(0, q*m-f()), q * F(2*m, 3)])
            p = rate-f()
            h = f()-f()
            rate = p+h
            rows.append((D, rng.choice([q*3, f(), q*m]), f(), p, h, m))
        cross(q, rows, j%3 != 0)
    for exponent in ([73, 256, 512, 1031, 4096] if args.full else [73]):
        M = 2**exponent + 47
        q = F(3, 7)
        cross(q, [(0, q*M, 7, 0, 2, M),
                  ((M-1)*q+q/2,q*M,1,-1,0,M), (1, q*M, 5, -1, 1, M),
                  (M*q, q/3, 7, 0, 0, M)])
        # Huge decline in the reachable endpoint, then a huge advance.
        cross(q, [(0,q*M,1,0,1,M),(0,0,2,0,0,0),
                  (q*M,0,11,0,0,M),(q,0,12,0,0,0)])
        checks['max_exponent'] = exponent
    for x in range(-120, 121):
        q = F(7, 13)
        z = F(x, 15)
        for a in (-8,0,15):
            qt, rt = intervals.locate(z,q,(a,0))
            assert z == qt*q+rt and 0 <= rt < q
            checks['grid'] += 1
    print(json.dumps(dict(sorted(checks.items())), sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
