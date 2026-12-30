#!/usr/bin/env python3
"""Reoptimize every prefix after checking the terminal certificate.

The independent clock DP keeps actual attainable (earliest finish, reward)
pairs. The setup-only checker uses regeneration intervals in physical
inventory coordinates. This stronger check can cost superlinear time.
"""
import argparse
import json
from fractions import Fraction as F
from pathlib import Path
import checklots
import proofcheck


def merge(skips, takes):
    """Sorted union with domination pruning. A tie keeps the higher reward."""
    result = []
    i = j = 0
    while i < len(skips) or j < len(takes):
        if j == len(takes) or (i < len(skips) and skips[i][0] <= takes[j][0]):
            t, v = skips[i]
            i += 1
        else:
            t, v = takes[j]
            j += 1
        if result and v <= result[-1][1]:
            continue
        if result and t == result[-1][0]:
            result.pop()
        result.append((t, v))
    return result


def clock_values(instance):
    """For syntactically verified input only. Every surviving finish lies at
    r_j+k*q, hence O(n^2) pairs and O(n^3) total arithmetic operations."""
    it = iter(instance.split())
    mode, n, q = next(it), int(next(it)), F(next(it))
    stock = mode == 'stock'
    E = F(next(it)) if stock else 0
    r = 0
    states, answers = [], []
    for i in range(n):
        x, y, w = (F(next(it)) for _ in range(3))
        if stock:
            E += y
            r, d = max(r, E-x), E
        else:
            r, d = x, y
        if not i:
            states = [(r, 0)]
        no, yes = [], []
        for t, v in states:
            t = max(t, r)
            if t > d:
                break
            no.append((t, v))
            if t+q <= d:
                yes.append((t+q, v+w))
        states = merge(no, yes)
        if not states:
            break
        answers.append(states[-1][1])
    return answers


def verify(instance, answer):
    if instance.split()[:1] in (['stock'], ['jobs'], ['clock']):
        k, value, _ = proofcheck.verify(instance, answer)
        reported = list(map(F, answer.split()[3:3+k]))
        reference = clock_values(instance)
    else:
        from intervals import solve
        k, value = checklots.verify(instance, answer)
        reported = list(map(F, json.loads(answer)['setup']))
        it = iter(instance.split())
        n, q = int(next(it)), F(next(it))
        data = [(F(next(it)), F(next(it)), F(next(it)), 0, 0, 1) for _ in range(n)]
        reference = solve(q, data)[0]
    if len(reference) != k:
        raise ValueError("inconsistent prefix length")
    for i, (actual, expected) in enumerate(zip(reported, reference), 1):
        if actual != expected:
            raise ValueError(f"prefix {i} expected {expected}, found {actual}")
    return k, value


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('instance', type=Path)
    ap.add_argument('answer', type=Path)
    options = ap.parse_args()
    try:
        print("PASS (all prefixes, final objective)",
              *verify(options.instance.read_text(), options.answer.read_text()))
    except (StopIteration, ValueError, TypeError, KeyError, ZeroDivisionError, OSError) as error:
        ap.exit(1, f"check failed ({error or 'truncated'})\n")
