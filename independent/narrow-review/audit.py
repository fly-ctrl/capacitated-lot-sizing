"""Instrument a temporary header and audit real-valued narrow storage profiles."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import os
import platform
import re
import subprocess

BASE = Path(__file__).resolve().parent
CODE = BASE.parent.parent / "code"


def expose(tmp):
    body = (CODE/"narrow.hpp").read_text(encoding="utf-8")
    assert body.count("class Narrow {") == 1
    body = body.replace("class Narrow {", "inline std::uint64_t probeCalls = 0;\nclass Narrow {\npublic:")
    for name in ("move", "push", "join", "removeFirst", "removeLast", "pack",
                 "split", "divide", "last", "pop", "piece", "clear", "balance"):
        pattern = re.compile(r"^    [\w:<>,*& ]+ "+name+r"\([^)]*\) \{\n", re.MULTILINE)
        body, count = pattern.subn(lambda m: m[0]+"        ++probeCalls;\n", body)
        assert count == 1, (name, count)
    (tmp/"exposed.hpp").write_text(body, encoding="utf-8")


def cases():
    yield 1, []
    # A cap removes two atoms in descending order. The chronological
    # first pop is at 3, but the correct threshold is the last pop at 2.
    yield 5, [(1, 4, 1, 0, 0, 1), (1, 4, 3, 0, 0, 1), (1, 4, 5, 0, 0, 1),
              (0, 4, 1, 0, 0, 1), (3, 0, 10, 0, 0, 1)]
    # At k=m it is illegal to buy one extra batch.
    yield 3, [(0, 2, 0, 0, 5, 1), (4, 0, 1, 0, 0, 1)]
    yield 1, [(0, 0, 0, 0, 0, 0), (3, 0, 0, 0, 0, 3)]
    yield 5, [(0, 4, 0, 0, 2, 1), (1, 4, 1, 0, 0, 1), (4, 4, 1, 0, 0, 1)]
    yield 6, [(1, 5, 3, 2, 1, 2), (5, 5, 1, 3, 1, 2), (11, 0, 2, 3, 0, 1)]
    yield 7, [(0, 6, 3, 0, 4, 1), (0, 6, 1, 0, 0, 1), (0, 6, 1, 0, 2, 2),
              (5, 6, 2, 0, 0, 2), (13, 0, 0, 0, 0, 1)]
    for q in (2, 3):
        fields = product((0, q-1, q, q+1), (0, q-1), (0, 2), (0,), (0, 3), (0, 1, 2))
        for pair in product(fields, repeat=2):
            yield q, pair
    rng = Random(1503369)
    for trial in range(1200):
        q, z, p, data = rng.randint(1, 8), 0, rng.randint(0, 10), []
        for i in range(rng.randint(1, 8)):
            m = rng.randint(0, 4)
            d = rng.randint(0, z+m*q+(trial % 7 == 0))
            cap = q-1 if trial % 2 else rng.randrange(q)
            h = rng.randint(0, 5)
            f = rng.randint(0, 16)
            data.append((d, cap, f, p, h, m))
            z = max(0, min(cap, z+m*q-d))
            p = rng.randint(0, p+h)
        yield q, data


def layers(q, data):
    """Vertex stocks in cell k+theta are integers or integers plus theta."""
    graph = []
    top = 0
    for d, cap, f, p, h, m in data:
        edges = []
        for i in range(2*top+1):
            for j in range(2*cap+1):
                twice = 2*d+j-i
                if not 0 <= twice <= 2*m*q:
                    continue
                batches = (twice+2*q-1)//(2*q)
                c = f*batches + p*(d+j//2-i//2) + h*(j//2)
                a = p*(j % 2-i % 2)+h*(j % 2)
                edges.append((i, j, c, a))
        graph.append((2*cap+1, edges))
        top = cap
    return graph


def paths(graph, theta):
    num, den = theta.numerator, theta.denominator
    now, all_costs = [0], []
    for size, edges in graph:
        new = [None]*size
        for u, v, c, a in edges:
            if now[u] is None:
                continue
            x = now[u]+c*den+a*num
            if new[v] is None or new[v] > x:
                new[v] = x
        all_costs.append(new)
        now = new
    return all_costs


def reference(q, period, old):
    d, cap, f, p, h, m = period
    out = []
    for b in range(cap+1):
        candidates = []
        for before, start_cost in enumerate(old):
            made = b+d-before
            if 0 <= made <= q*m:
                batches = (made+q-1)//q
                candidates.append((start_cost+p*made+h*b+f*batches, batches, before))
        if candidates:
            assert len(out) == b
            out.append(min(candidates))
    return out


def decode(lines):
    records = []
    for line in lines:
        mode, *numbers = line.split()
        if mode == "E":
            assert len(records) == int(numbers[0])
            return records
        assert mode == "R"
        z, bill, rate, whole, high, low, size, *fields = map(int, numbers)
        assert len(fields) == 4*size
        marks = [(Q(fields[i], fields[i+1]), fields[i+2], fields[i+3]) for i in range(0, len(fields), 4)]
        records.append((z, bill, rate, whole, high, low, marks))
    raise ValueError("truncated probe output")


def evaluate(marks, base, rate, x, right=False):
    return base+rate*x+sum(a*x+b for y, a, b in marks if y < x or (right and y == x))


def check_case(q, data, trajectory, tally):
    graph = layers(q, data)
    cache, old = {}, [0]
    tally["cases"] += 1
    for i, row in enumerate(data):
        d, cap, f, p, h, m = row
        layer = reference(q, row, old)
        if not layer:
            assert len(trajectory) == i
            tally["failed"] += 1
            return
        z, bill, rate, k, high, low, marks = trajectory[i]
        assert z == len(layer)-1 and bill == layer[0][0] and k == d//q and rate == p+h
        tally["prefixes"] += 1
        alpha = d-k*q
        end, beta = min(q, alpha+z), max(0, alpha+z-q)
        for a, b, j, threshold in ((alpha, end, k, high), (0, beta, k+1, low)):
            if a == b == 0 and j > m:
                continue
            candidates = [r for r in range(a, b+1)
                          if r < len(old) and (j == m or old[r]-old[0]-p*r <= f)]
            assert threshold == max(candidates, default=-1)
            tally["thresholds"] += 1
        for b, (true, batches, before) in enumerate(layer):
            assert evaluate(marks, bill, rate, b) == true
            x = d+b
            r = x-k*q
            wrap = r > q
            t = r-q if wrap else r
            prev = t if t <= (low if wrap else high) else 0
            assert before == prev and batches == (x-before+q-1)//q
            tally["integer_stocks"] += 1
            if r == q:
                tally["exact_wrap"] += 1
            if wrap:
                tally["wrapped"] += 1
            if batches == m:
                tally["saturated"] += 1
            if m == 0:
                tally["zero_batch"] += 1
        points = sorted(set(map(Q, range(z+1))) | {a for a, _, _ in marks})
        for l, r in zip(points, points[1:]):
            k0 = l // 1
            for x in (l, (l+r)/2, r):
                theta = x-k0
                if theta not in cache:
                    cache[theta] = paths(graph, theta)
                got = evaluate(marks, bill, rate, x, x == l)
                assert got*theta.denominator == cache[theta][i][2*k0+1]
                tally["affine_checks"] += 1
            tally["open_cells"] += 1
        old = [x[0] for x in layer]
    assert len(trajectory) == len(data)


def frames():
    """One corrected narrow lower-bound block, together with its reflection."""
    for size in (1, 2, 3):
        H, q = 8*size, 8*size+1
        for perm in permutations(range(1, size+1)):
            for signs in product((-1, 0, 1), repeat=size):
                values = [4*j+s for j, s in zip(perm, signs)]
                for actual in (values, [4*(size+1)-x for x in values]):
                    offsets = []
                    for x in actual:
                        offsets.extend([x, 0])
                    offsets.append(4*size+2)
                    for j in range(1, size+1):
                        offsets.extend([0, 4*j])
                    # Strictly positive p=h=1. One unit of main savings
                    # must dominate all helper fees and all holding costs.
                    scale = 3+(4*size+2)*H
                    rows = [(q-H//2, H, 1, 1, 1, 1)]*2
                    for i, (a, b) in enumerate(zip(offsets, offsets[1:])):
                        length = sum(2*j <= i < 2*size+2+2*j for j in range(size))
                        d = a-b if a > b else q+a-b
                        assert 0 < d < q and length > 0
                        rows.append((d, H, length*scale, 1, 1, 1))
                    threshold = scale*size*(size+1)+2
                    yield q, rows, threshold, not any(signs)


def encode(q, data):
    return str(len(data))+" "+str(q)+"\n"+"".join(" ".join(map(str, row))+"\n" for row in data)


def run(tmp, sanitize):
    expose(tmp)
    cc = os.environ.get("CXX", "c++")
    print("Python", platform.python_version(), platform.system(), platform.machine())
    print(subprocess.check_output([cc, "--version"], text=True).splitlines()[0], "sanitizers", sanitize)
    flags = ["-std=c++20", "-I", str(tmp), "-I", str(CODE)]
    flags += (["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
              if sanitize else ["-O2"])
    for source in (CODE/"checkww.cpp", BASE/"probe.cpp"):
        subprocess.run([cc, *flags, str(source), "-o", str(tmp/source.stem)], check=True)
    standard = subprocess.check_output([tmp/"checkww"], text=True)
    print("\n".join(standard.splitlines()[-2:]))
    checks = list(cases())
    boxes = list(frames())
    tally = Counter()
    buffer = "".join(encode(q, rows) for q, rows in checks)
    buffer += "".join(encode(q, rows) for q, rows, _, _ in boxes)
    output = subprocess.run([tmp/"probe"], text=True, input=buffer, check=True, stdout=subprocess.PIPE)
    lines = iter(output.stdout.splitlines())
    for which, (q, data) in enumerate(checks):
        try:
            trajectory = decode(lines)
            if which == 1:
                assert trajectory[3][4] == 2 and trajectory[4][1] == 2
            if which == 2:
                assert trajectory[1][1] == 6
            check_case(q, data, trajectory, tally)
        except Exception:
            print("counterexample", q, data)
            raise
    print("narrow", dict(sorted(tally.items())))
    pair = []
    for q, rows, threshold, center in boxes:
        path = decode(lines)
        assert len(path) == len(rows)
        saving = sum(d+f for d, H, f, p, h, m in rows)-path[-1][1]
        pair.append(saving <= threshold)
        if len(pair) == 2:
            assert all(pair) == center
            pair = []
    print("strictly positive price and holding box pairs", len(boxes)//2)
    print(next(lines))
    assert not list(lines)
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    parser = ArgumentParser()
    parser.add_argument("--sanitize", action="store_true")
    with TemporaryDirectory(dir=BASE, prefix="narrow-audit-") as folder:
        run(Path(folder), parser.parse_args().sanitize)
