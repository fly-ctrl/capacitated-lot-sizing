"""Compile, independently check the original inventory problem, audit curves.

Python 3.10+ standard library. The optional peer accepts a sixth field m=1.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import os
import platform
import subprocess
import sys
import mixed_check

BASE = Path(__file__).resolve().parent


def build(source, target, sanitize, peer=False):
    flags = ["-std=c++20"]
    if not peer:
        flags += ["-Wall", "-Wextra", "-Werror"]
    if sanitize:
        flags += ["-O1", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    else:
        flags += ["-O2"]
    subprocess.run([os.environ.get("CXX", "c++"), *flags, str(source), "-o", str(target)], check=True)


def encode(q, rows, peer=False):
    out = [str(len(rows))+" "+str(q)]
    out.extend(" ".join(map(str, row))+(" 1" if peer else "") for row in rows)
    return "\n".join(out)+"\n"


def solve_batch(program, cases, peer=False):
    data = "".join(encode(q, rows, peer) for q, rows in cases)
    job = subprocess.run([str(program), "--batch"], input=data,
                         text=True, stdout=subprocess.PIPE, check=True)
    lines = job.stdout.splitlines()
    assert len(lines) == 3*len(cases), (len(lines), len(cases))
    for i in range(len(cases)):
        k = int(lines[3*i])
        values, production = (list(map(Q, line.split())) for line in lines[3*i+1:3*i+3])
        assert k == len(values) == len(production)
        yield values, production


def check(q, rows, solution, expected):
    values, production = solution
    assert values == expected, (q, rows, solution, expected)
    stock, actual = Q(), Q()
    for u, (d, cap, f, p, h) in zip(production, rows):
        stock += u-d
        assert 0 <= stock <= cap and 0 <= u <= q
        actual += (f if u else 0) + p*u + h*stock
    assert stock == 0 and actual == (expected[-1] if expected else 0)


def brute(q, rows, tally, integral):
    # Dense reachable end inventories. No price normalization or WW in this DP.
    quantities = prices = 1
    if not integral:
        quantities = q.denominator
        for d, cap, f, p, h in rows:
            quantities = lcm(quantities, d.denominator, cap.denominator)
            prices = lcm(prices, f.denominator, p.denominator, h.denominator)
    q_int = int(q*quantities)
    current = {0: 0}
    ans = []
    for d, cap, f, p, h in rows:
        if not integral:
            d, cap = int(d*quantities), int(cap*quantities)
            f, p, h = int(f*prices*quantities), int(p*prices), int(h*prices)
        after = {}
        for stock, old in current.items():
            limit = min(q_int, d+cap-stock)
            for u in range(max(0, d-stock), limit+1):
                s = stock+u-d
                val = old+(f if u else 0)+p*u+h*s
                if s not in after or val < after[s]:
                    after[s] = val
        tally["states"] += len(after)
        if not after:
            break
        assert 0 in after
        current = after
        ans.append(Q(current[0], quantities*prices))
    return ans


def exhaustive():
    patterns = [
        ((0, 0), (0, 0), (0, 0)),
        ((0, 3), (2, 0), (0, 0)),
        ((4, 0), (3, 2), (5, 0)),
    ]
    yield 1, []
    for n in (1, 2, 3):
        for q in (1, 2):
            for fields in product(product(range(3), range(3), (0, 2)), repeat=n):
                for costs in patterns:
                    yield q, [row+rate for row, rate in zip(fields, costs)]


def random_int():
    rng = Random(1503360)
    for trial in range(1500):
        rows, q, limit = [], rng.randint(1, 7), 8
        for i in range(rng.randint(1, 10)):
            d = rng.randint(0, q + (i > 0)*(trial % 5))
            cap = rng.randint(0, 3*q)
            p = rng.randint(0, limit)
            h = rng.randrange(9)
            rows.append((d, cap, rng.randrange(16), p, h))
            limit = p+h
        yield q, rows


def rational():
    rng = Random(1503361)
    for trial in range(650):
        q, p, rows = Q(rng.randint(1, 15), 6), Q(rng.randint(-8, 14), 5), []
        for i in range(rng.randint(1, 7)):
            d = Q(rng.randint(0, int(6*q)+trial % 4), 6)
            cap = Q(rng.randrange(24), rng.choice((2, 3, 6)))
            f = Q(rng.randrange(18), rng.randint(1, 9))
            h = Q(rng.randint(-3, 10), rng.randint(1, 7))
            rows.append((d, cap, f, p, h))
            p += h-Q(rng.randrange(9), rng.randint(1, 6))
        yield q, rows


def adversarial():
    yield 2, [(0, 2, 1, 0, 0), (2, 0, 10, 0, 0)]  # hi-1 wins
    yield 2, [(0, 0, 1, 0, 0), (2, 0, 10, 0, 0)]  # cap must forbid that move
    yield 2, [(0, 2, 1, 0, 0), (4, 0, 10, 0, 0)]  # do not stop when x>q
    yield 3, [(0, 3, 0, 0, 2), (1, 0, 1, 0, 0)]   # nonintegral cutoff
    yield 1, [(0, 0, 0, 0, 0)]*12
    yield 2, [(3, 99, 5, 5, 5), (0, 99, 0, 2, 1)]
    yield 3, [(0, 3, 1, 0, 3), (0, 6, 2, 3, 1), (7, 0, 1, 3, 0)]
    yield 5, [(0, 5, 0, 3, 0), (1, 10, 0, 3, 0), (3, 10, 0, 3, 0)]*3
    yield 6, [(1, 4, 8, 3, 4), (9, 1, 8, 6, 1), (1, 4, 1, 6, 1), (15, 0, 0, 6, 0)]


def compare(program, peer, name, cases, integral=True):
    tally = Counter()
    for at in range(0, len(cases), 1024):
        chunk = cases[at:at+1024]
        expected = [brute(q, rows, tally, integral) for q, rows in chunk]
        for solver, is_peer in [(program, False), (peer, True)]:
            if solver is None or (is_peer and not integral):
                continue
            results = solve_batch(solver, chunk, is_peer)
            for (q, rows), solution, want in zip(chunk, results, expected, strict=True):
                check(q, rows, solution, want)
                if is_peer:
                    tally["peer"] += 1
                else:
                    tally["instances"] += 1
                    tally["prefixes"] += len(want)
                    tally["infeasible"] += len(want) < len(rows)
    print(name, dict(sorted(tally.items())))


def probe_curves(program, peer):
    points = []
    mixed_check.run(points)
    for solver, is_peer in ((program, False), (peer, True)):
        if solver is None:
            continue
        for at in range(0, len(points), 1024):
            chunk = points[at:at+1024]
            cases = [(q, rows) for q, rows, _, _ in chunk]
            answers = solve_batch(solver, cases, is_peer)
            for (q, rows, expected, scale), answer in zip(chunk, answers, strict=True):
                values, made = answer
                assert len(values) == len(rows) and values[-1] == expected and made[-1] == 0
                # The probe asks only for the last exact-stock cost.
                check(q, rows, answer, values[:-1]+[expected])
        print("exact terminal stock", "peer" if is_peer else "margins", len(points),
              "noninteger", sum(scale > 1 for _, _, _, scale in points))


def reject_errors(program):
    invalid = [
        "-1 1", "0 0", "1 1 -1 0 1 0 0", "1 1 0 -1 1 0 0", "1 1 0 0 -1 0 0",
        "2 1 1 1 0 0 0 1 1 0 1 1", "1 2 0 0 0 1", "0 1 extra", "0 1/0", "0 1.5",
        "0 "+str(2**127), "1 "+str(2**126)+" 0 0 0 3 0",
        "1 1/"+str(2**126)+" 1/3 0 0 0 0", "1 1 0 1 1/ 0 0"]
    for sample in invalid:
        job = subprocess.run([program], input=sample, text=True, capture_output=True)
        assert job.returncode == 1 and job.stderr and "runtime error" not in job.stderr, sample
    print("rejections", len(invalid))


def big(program, peer):
    q = 10**9
    rows = [(q, 0, q, q, 0)]*12
    want = [(i+1)*(q*q+q) for i in range(len(rows))]
    for solver in [program, peer]:
        if solver is not None:
            check(q, rows, next(solve_batch(solver, [(q, rows)], solver == peer)), want)
    print("beyond signed 64-bit objective", want[-1])


def main():
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = ArgumentParser()
    parser.add_argument("--peer-source", type=Path)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    command = os.environ.get("CXX", "c++")
    compiler = subprocess.check_output([command, "--version"], text=True).splitlines()[0]
    print("python", platform.python_version(), platform.system(), platform.machine(), flush=True)
    print(compiler, "ubsan", args.sanitize, flush=True)
    with TemporaryDirectory(dir=BASE, prefix="margin-test-") as directory:
        tmp = Path(directory)
        program, rows, peer = tmp/"margins", tmp/"check_rows", None
        build(BASE/"margins.cpp", program, args.sanitize)
        build(BASE/"check_rows.cpp", rows, args.sanitize)
        if args.peer_source:
            peer = tmp/"peer"
            build(args.peer_source.absolute(), peer, args.sanitize, True)
        subprocess.run([rows], check=True)
        sample = subprocess.check_output([program], input=(BASE/"example.in").read_bytes())
        assert sample == (BASE/"example.out").read_bytes()
        print("example matched")
        reject_errors(program)
        big(program, peer)
        compare(program, peer, "boundary", list(adversarial()))
        compare(program, peer, "random", list(random_int()))
        compare(program, None, "rational", list(rational()), False)
        compare(program, peer, "exhaustive", list(exhaustive()))
        probe_curves(program, peer)
        print("PASS")


if __name__ == "__main__":
    main()
