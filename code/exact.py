#!/usr/bin/env python3
"""Exact rational labelled-mass reference. Uses lists and sorting, not the
fast structure. Inputs use int or Fraction for both coordinates and profits.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
import sys


@dataclass
class Point:
    y: Q
    z: Q
    a: int
    c: int = -1


def recover(q, rows, cuts, end=None):
    """Absolute cuts give the plan and latest starts under a new end bound."""
    if end is None:
        end = rows[-1][1] if rows else 0
    bits, starts = [0]*len(rows), [None]*len(rows)
    for i in reversed(range(len(rows))):
        r, d, _ = rows[i]
        end = min(end, d)
        if end < r:
            raise ValueError("bound precedes release")
        if cuts[i] is not None and end >= cuts[i]:
            bits[i] = 1
            end -= q
            starts[i] = end
    return bits, starts


class Exact:
    def __init__(self, q):
        if q <= 0:
            raise ValueError('nonpositive charge')
        self.q = q
        self.points, self.closed, self.cuts, self.values, self.rows = [], [], [], [], []
        self.total = 0

    def expire(self, r):
        keep = []
        for atom in self.points:
            if atom.y > r:
                keep.append(atom)
            elif atom.c >= 0:
                self.closed.append((atom.a, atom.c, atom.z))
        self.points = keep

    def add(self, r, d, price):
        i = len(self.rows)
        if r > d or i and r < self.rows[-1][0]:
            raise ValueError('invalid clock')
        self.rows.append((r, d, price))
        self.expire(r)
        rest = max(price, 0)
        self.total += rest
        cut = None
        moved = []
        while rest > 0:
            if self.points:
                atom = self.points.pop()
                if rest < atom.z:
                    self.points.append(replace(atom, z=atom.z-rest))
                    atom.z = rest
            else:
                atom = Point(r, rest, i)
            rest -= atom.z
            atom.y += self.q
            cut = atom.y
            moved.append(atom)
        self.cuts.append(cut)
        self.points.extend(moved)
        for atom in self.points:
            if atom.y > d:
                count = -((d-atom.y)//self.q)
                self.total -= count*atom.z
                atom.y -= count*self.q
                atom.c = i
        self.expire(r)
        self.points.sort(key=lambda p: p.y)
        self.values.append(self.total)
        return self.total

    def at(self, end):
        if self.rows and end < self.rows[-1][0]:
            raise ValueError('retired')
        return self.total + sum(min(0, (end-x.y)//self.q)*x.z for x in self.points)

    def plan(self, end=None):
        return recover(self.q, self.rows, self.cuts, end)

    def cover(self):
        terms = self.closed + [(x.a, x.c, x.z) for x in self.points if x.c >= 0]
        delta = [0]*(len(self.rows)+1)
        for a, c, z in terms:
            delta[a] += z
            delta[c+1] -= z
        level = 0
        for i, (_, _, price) in enumerate(self.rows):
            level += delta[i]
            if price > level:
                terms.append((i, i, price-level))
        return terms

    def output(self):
        terms = self.cover()
        ans = [f'{len(self.rows)} {self.total} {len(terms)}',
               ' '.join(map(str, self.values)), ' '.join(map(str, self.plan()[0]))]
        ans.extend(f'{a} {c} {z}' for a, c, z in terms)
        return '\n'.join(ans)+'\n'


def solve(text):
    fields = iter(text.split())
    mode, n, q = next(fields), int(next(fields)), Q(next(fields))
    if mode not in ('stock', 'clock', 'jobs') or n < 0:
        raise ValueError('header')
    dp = Exact(q)
    E = Q(next(fields)) if mode == 'stock' else None
    if E is not None and E < 0:
        raise ValueError('negative stock')
    last = prev = None
    for i in range(n):
        a, b, w = (Q(next(fields)) for _ in range(3))
        if E is not None:
            if a < 0:
                raise ValueError('negative capacity')
            E += b
            r, d = max(0 if last is None else last, E-a), E
        else:
            r, d = a, b
            if last is not None and r < last:
                raise ValueError('release order')
            if mode == 'jobs' and (r > d or prev is not None and d < prev):
                raise ValueError('window order')
        if i == len(dp.rows) and r <= d:
            dp.add(r, d, w)
        last, prev = r, d
    if next(fields, None) is not None:
        raise ValueError('trailing input')
    return dp


if __name__ == '__main__':
    try:
        sys.stdout.write(solve(sys.stdin.read()).output())
    except (StopIteration, ZeroDivisionError, ValueError) as exc:
        sys.exit(f'invalid input ({exc or "truncated"})')

