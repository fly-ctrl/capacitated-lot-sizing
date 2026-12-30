#!/usr/bin/env python3
"""Exact independent checks of the closed-box formula, including interiors.

Uses only Python's standard library. The comparison DP runs right to left in
physical stock quantities. There is no call to the WW or scheduling solvers.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from random import Random
import json

if not __debug__:
    raise SystemExit("Use enabled assertions.")

SEED = 419105
rng = Random(SEED)
stats = Counter()


def suffix_opt(d, f, h, bound):
    """Direct minimization over production patterns, compressed by required stock.

    Quantities and charges are converted to exact common integer grids. In
    every period D>0, so opened periods under the minimal-stock rule really
    produce a positive amount. All rates are constant, all holdings nonnegative.
    """
    Q = lcm(*(t.denominator for t in d))
    P = lcm(*(t.denominator for t in f+h))
    states = {0: 0}
    for D, fee, hold in reversed(list(zip(d, f, h, strict=True))):
        D, fee, hold = int(D*Q), int(fee*Q*P), int(hold*P)
        nxt = {}
        stats['suffix_states'] += len(states)
        for ending, cost in states.items():
            cost += hold*ending
            need = D + ending
            for prev, pay in ((need, cost), (max(need-Q, 0), cost+fee)):
                if (not bound or prev <= Q) and (prev not in nxt or pay < nxt[prev]):
                    nxt[prev] = pay
        states = nxt
    stats['suffix_optimizations'] += 1
    return sum(d) + F(states[0], P*Q)


def make_case(labels, misses, pad):
    m = len(labels)
    n = 4*m+pad
    σ = F(1, 4*(m+1))
    ε = σ/(2*m)
    h = 1+ε
    y = [F(0)]+[4*j*σ+ε for j in range(1, m+1)]
    x = [y[j]-t for j, t in zip(labels, misses, strict=True)]
    assert all(0 <= t <= σ+ε for t in misses)
    highs = x+y[1:]
    # Construct coefficients by *prefix* differences. Right 0 is the end.
    mass = [m*h*v-ε*j for j, v in enumerate(y)] + [F(m)]
    r = [b-a for a, b in zip(mass, mass[1:])]
    assert min(r)>0 and sum(r)==m
    u = [v for high in highs for v in (high, F(0))]
    co = [v for a in ([F(1)]*m + [-t for t in r[1:]]) for v in (a, F(0))]
    co[-1] = -r[0]
    assert sum(co)==0
    prefix = F(0)
    demand = [1-σ/4]*pad+[σ]
    fees = [F(1)]*(pad+1)
    hold = [F(0)]*pad+[h,F(0)]*m+[F(0)]*(2*m)
    for t in range(4*m-1):
        demand.append((t % 2)+u[t]-u[t+1])
        prefix += co[t]
        fees.append(prefix)
    assert min(fees)>0 and min(demand)>0 and max(demand)<1
    assert len(fees)==n==len(hold)==len(demand)
    baseline = sum(demand) + pad + 1 + sum(fees[pad+2::2]) + h*sum(x)
    scores = [h*i*t - ε for i,t in enumerate(misses,1)]
    best = min(F(0), min(scores))
    predicted = baseline + best
    return n, demand, fees, hold, predicted, baseline, scores, u, ε


def check(labels, misses, pad):
    m = len(labels)
    n, d, f, h, pred, base, scores, u, ε = make_case(labels, misses, pad)
    if any(t==0 for t in misses):
        assert pred==base-ε
        stats['upper_face'] += 1
    elif all(t==ε for t in misses):
        assert pred==base
        stats['center'] += 1
    elif min(scores)==0:
        stats['threshold_equality'] += 1
    elif pred < base:
        stats['gain_without_upper_hit'] += 1
    else:
        stats['other_baseline'] += 1
    if any(t==F(1,4*(m+1))+ε for t in misses):
        stats['also_on_lower_face'] += 1

    # Reconstruct an explicit plan. Its cut is x_i, not y_j.
    if pred < base:
        k = scores.index(min(scores))
        cut = u[2*k]
        flags = [int(t >= cut) for t in u]
        stock = []
        v = F(0)
        for t, flag in zip(reversed(u), reversed(flags), strict=True):
            v = max(v, flag-t)
            stock.append(t-flag+v)
        stock.reverse()
        for i in range(m):
            offset = 1 - cut if i <= k else 1 - cut - misses[k]
            assert stock[2*i] == u[2*i]-flags[2*i]+offset
    else:
        stock = u
    stock = [F(0)]*(pad+1) + stock
    assert min(stock)>=0 and max(stock)<=1 and stock[-1]==0
    value = F(0)
    for i in range(n):
        amount = d[i] + stock[i+1] - stock[i]
        assert 0 <= amount <= 1
        value += amount + (f[i] if amount else 0) + h[i]*stock[i+1]
    assert value == pred
    stats['witness_replays'] += 1
    for cap in (False, True):
        assert suffix_opt(d, f, h, cap) == pred
        strict = suffix_opt(d, f, [t+ε/(8*n) for t in h], cap)
        assert pred <= strict <= pred+ε/8
    stats['streams'] += 1


def main():
    case = 0
    for m in range(1,4):
        ε = F(1,8*m*(m+1))
        σ = ε*2*m
        choices = []
        for i in range(1,m+1):
            t = ε/((1+ε)*i)
            choices.append((F(0),t/3,t,t*4/3,ε,σ+ε))
        for labels in permutations(range(1,m+1)):
            for misses in product(*choices):
                check(labels, misses, case % 4)
                case += 1
    stats['exhaustive_grid'] = case
    for m in (4,5,7,10,16,25,40):
        ε = F(1,8*m*(m+1))
        σ = ε*2*m
        for rep in range(36):
            labels = list(range(1,m+1))
            rng.shuffle(labels)
            misses = []
            for i in range(1,m+1):
                step = ε/((1+ε)*i)
                choice = rng.randrange(4)
                if choice==0:
                    t = ε
                elif choice==1:
                    t = step
                elif choice==2:
                    t = step * F(rng.randrange(1,199),100)
                else:
                    t = (σ+ε) * F(rng.randrange(1,101),100)
                misses.append(t)
            if rep%4==0:
                misses[rng.randrange(m)] = F(0)
            check(labels, misses, rep%4)
            stats['random'] += 1
    print(json.dumps(dict(status="pass", seed=SEED, counts=dict(stats)),
                     sort_keys=True, indent=2))


if __name__=="__main__":
    main()

