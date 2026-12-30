"""Independent exact verifier. No import from machines.py.

python3 -B verify.py example.in example.json
Use --primal-dual-only to skip the cubic check of the optimal face.
"""
from fractions import Fraction
import json
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def exact(x):
    require(type(x) in (int, str, Fraction), "number must be an integer or rational string")
    return Fraction(x)


def natural(x, lower=0):
    require(type(x) is int and x >= lower, "bad natural number")
    return x


def read(src):
    n, m, q = src.readline().split()
    n = natural(int(n))
    rows = []
    for i in range(n):
        r, d, w = src.readline().split()
        rows.append((exact(r), exact(d), natural(int(w))))
    require(not src.read().strip(), "extra input")
    return rows, natural(int(m), 1), exact(q)


def primal_dual(jobs, m, q, result):
    natural(m, 1)
    require(exact(q) > 0, "processing time must be positive")
    n = len(jobs)
    for i, (r, d, w) in enumerate(jobs):
        natural(w)
        require(exact(r) <= exact(d), "negative window")
        if i:
            require(jobs[i-1][0] <= r and jobs[i-1][1] <= d, "unordered windows")
    expected = natural(result["value"])
    chosen, lanes, score = [0]*n, {}, 0
    for i, lane, s, t in result["assignment"]:
        require(natural(i, 1) <= n and natural(lane, 1) <= m, "out-of-range ID")
        require(not chosen[i-1], "duplicate job")
        r, d, w = jobs[i-1]
        s, t = exact(s), exact(t)
        require(s >= r and t-s == q and t <= d, "invalid start or end time")
        lanes.setdefault(lane, []).append((s, t))
        chosen[i-1] = 1
        score += w
    for lane in lanes.values():
        lane.sort()
        require(all(a[1] <= b[0] for a, b in zip(lane, lane[1:])), "overlapping jobs")
    require(score == expected, "primal sum mismatch")

    coverage, dual = [0]*(n+1), 0
    cert = result["certificate"]
    require(len(cert) <= n, "too many intervals")
    for i, j, price in cert:
        require(natural(i, 1) <= natural(j, 1) <= n, "bad covering interval")
        natural(price, 1)
        capacity = min(j-i+1, m*((jobs[j-1][1]-jobs[i-1][0]) // q))
        dual += capacity*price
        coverage[i-1] += price
        coverage[j] -= price
    loads, here = [], 0
    for i, (r, d, w) in enumerate(jobs):
        here += coverage[i]
        require(here >= w, "not a cover")
        loads.append(here)
    require(dual == expected, "dual sum mismatch")
    return chosen, loads


def check_face(jobs, m, q, result, loads):
    """Dense Floyd-Warshall on uncompressed bounds, without a base potential."""
    n = len(jobs)
    d = [[max(j-i, 0) for j in range(n+1)] for i in range(n+1)]
    for i in range(n):
        for j in range(i+1, n+1):
            k = m*((jobs[j-1][1]-jobs[i][0]) // q)
            d[i][j] = min(j-i, k)
        if loads[i] > jobs[i][2]:
            d[i][i+1] = 0  # strict overcoverage forces rejection
    for i, j, price in result["certificate"]:
        k = min(j-i+1, m*((jobs[j-1][1]-jobs[i-1][0]) // q))
        d[j][i-1] = min(d[j][i-1], -k)
    for k in range(n+1):
        z = d[k]
        for row in d:
            a = row[k]
            for b, x in enumerate(z):
                if a+x < row[b]:
                    row[b] = a+x
        require(z[k] == 0, "inconsistent optimal-face constraints")
    want = [[-row[0], b] for row, b in zip(d, d[0])]
    for a, b in result["prefix_count_ranges"]:
        natural(a)
        natural(b)
    require(want == result["prefix_count_ranges"], "wrong count ranges")
    statuses = []
    for i in range(n):
        lo, hi = -d[i+1][i], d[i][i+1]
        require(0 <= lo <= hi <= 1, "invalid selection range")
        statuses.append("required" if lo else "optional" if hi else "excluded")
    require(statuses == result["status"], "wrong job status")
    return d


def verify(jobs, m, q, result, check_all=True):
    chosen, loads = primal_dual(jobs, m, q, result)
    if check_all:
        distances = check_face(jobs, m, q, result, loads)
        count = 0
        for i, bit in enumerate(chosen, 1):
            count += bit
            require(count == distances[0][i], "assignment misses a largest prefix count")
        return distances


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4) or (len(sys.argv) == 4 and sys.argv[3] != "--primal-dual-only"):
        raise SystemExit("usage: verify.py INPUT OUTPUT [--primal-dual-only]")
    with open(sys.argv[1], encoding="utf-8") as inp:
        instance = read(inp)
    with open(sys.argv[2], encoding="utf-8") as out:
        result = json.load(out)
    verify(*instance, result, len(sys.argv) == 3)
    print("OK primal dual" + (" ranges status" if len(sys.argv) == 3 else ""))
