#!/usr/bin/env python3
"""Differential tests of adaptive center deletion and interval lifting."""
from collections import Counter
from itertools import product
from random import Random
import json

from center import Adaptive, lift, select
from crosscheck import vals
from test_stream import certificate, Surd

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

rng = Random(15994)
counts = Counter()


def one(C, q, requests, check=True):
    a = Adaptive(C, q)
    v = [a.add(s, w) for s, w in iter(requests)]
    assert (v[-1] if v else 0) == a.value
    if check:
        assert v == vals(C, q, [(C, s, w) for s, w in requests])
        counts["direct_prefixes"] += len(v)
    jobs = [(r, r + C, w, None) for r, w in zip(a.times, a.prices)]
    bits, terms = a.finish()
    certificate(jobs, q, bits, terms, a.value)
    assert a.processed <= 10 * len(v)
    counts["certified_inputs"] += 1
    counts["starts"] += a.starts
    counts["multiple_stages"] += a.starts >= 2
    counts["lifted_certificates"] += bool(a.forced)
    counts["retained_inputs_with_replay"] += a.processed
    counts["input_events"] += len(v)


def small():
    one(0, 1, [])
    for eps in (0, 1):
        for b in (0, 1, 2, 3, 4, 5):
            for gains in product((0, 1, 2), repeat=6):
                one(2 * b + eps, 2, [(0, w) for w in gains])
                counts["zero_supply_six"] += 1
    for _ in range(1200):
        b = rng.randint(1, 43)
        q = rng.randint(1, 39)
        C = b * q + rng.randrange(q)
        n = rng.randint(b - 1, 2 * b + 7)
        data = [(rng.choice((0, 0, 1, rng.randrange(q + 1))),
                 rng.choice((0, 1, 1, 4, rng.randrange(100)))) for _ in range(n)]
        one(C, q, data)
        counts["integer_cases"] += 1
    for _ in range(135):
        q = Surd(7, -1)
        C = Surd(60, 2)
        n = rng.randrange(11, 21)
        data = [(Surd(rng.randrange(3), rng.randrange(2)),
                 Surd(rng.randrange(8), rng.randrange(3))) for _ in range(n)]
        one(C, q, data)
        counts["irrational_cases"] += 1


def oversized():
    # Deliberately oversized price on the sole long interval. Optimal compressed
    # dual, but merely inserting omitted positions would overpay on expansion.
    for low in range(5):
        for limit in range(low, 6):
            for price in range(limit + 1, 11):
                weights = [10, low, limit, 10]
                short = [(0, 2, w, None) for w in (10, low, 10)]
                dual = [(0, 2, price)]
                if price < 10:
                    dual += [(0, 0, 10 - price), (2, 2, 10 - price)]
                bits = [1, 0, 1]
                certificate(short, 1, bits, dual, 20)
                real, expanded = lift(weights, [0, 1, 3], [2], 1, bits, dual)
                certificate([(0, 3, w, None) for w in weights], 1, real, expanded, 20 + limit)
                counts["deliberate_oversized"] += 1


def large():
    B, q = 32768, 37
    for k in (0, 1, 255, 2048, 2049, 4097, 8193, 16385):
        n = B + k
        data = [(int(i % 17 == 2), (i * 12347) % 7043) for i in range(n)]
        one(B * q + 1, q, data, check=False)
        counts["large_no_dp"] += 1
    for i in range(1, 1025):
        keys = [(rng.randint(1, 10), j) for j in range(i)]
        k = rng.randrange(i)
        assert select(keys, k) == sorted(keys)[k]
        counts["selector_checks"] += 1


if __name__ == "__main__":
    small()
    oversized()
    large()
    print(json.dumps(dict(sorted(counts.items())), indent=2))

