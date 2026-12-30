#!/usr/bin/env python3
"""Small independent tests for lot sizing and the compact short-overlap solver."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
import os
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise SystemExit("Assertions are required.")

HERE = Path(__file__).resolve().parent
CODE = HERE.parents[1] / "code"
sys.path.insert(0, str(CODE))
sys.dont_write_bytecode = True
import lots
import checklots

rng = Random(164710)
stats = Counter()


def lot_values(q, events):
    """Independent DP over actual production amounts 0,...,q."""
    state = {0: 0}
    ans = []
    for demand, cap, fee in events:
        nxt = {}
        for before, old in state.items():
            for made in range(q + 1):
                after = before + made - demand
                if 0 <= after <= cap:
                    cost = old + (fee if made else 0)
                    if after not in nxt or cost < nxt[after]:
                        nxt[after] = cost
        if not nxt:
            break
        assert 0 in nxt
        ans.append(nxt[0])
        state = nxt
    return ans


def clock_values(q, events):
    """Enumerate all choices. No jump or interval representation."""
    old = [(events[0][0], 0)] if events else []
    answers = []
    for r, d, w in events:
        nxt = []
        for end, total in old:
            idle = max(end, r)
            if idle <= d:
                nxt.append((idle, total))
                if idle + q <= d:
                    nxt.append((idle + q, total + w))
        if not nxt:
            break
        answers.append(max(v for _, v in nxt))
        old = nxt
    return answers


def verify_lot(q, events, pref, prod):
    truth = lot_values(q, events)
    assert pref == truth and len(prod) == len(pref)
    b = paid = 0
    for made, (demand, cap, fee) in zip(prod, events):
        assert 0 <= made <= q
        b += made - demand
        assert 0 <= b <= cap
        if made > 0:
            paid += fee
    assert b == 0 and paid == (pref[-1] if pref else 0)
    stats["lot_dp_prefixes"] += len(truth)


def verify_clock(q, events, pref, bits):
    truth = clock_values(q, events)
    assert pref == truth and len(bits) == len(pref)
    total = 0
    end = events[0][0] if events else 0
    for bit, (r, d, w) in zip(bits, events):
        assert bit in (0, 1)
        end = max(end, r) + bit * q
        assert end <= d
        total += w * bit
    assert total == (pref[-1] if pref else 0)
    stats["clock_mask_prefixes"] += len(truth)


def text_rows(rows):
    return "".join(f"{a} {b} {c}\n" for a, b, c in rows)


def verify_python(q, h, ev):
    source = f"{len(ev)} {q}\n" + text_rows(ev)
    qf, events = lots.parse(source)
    result = lots.produce(qf, iter(events))
    pref, prod, _ = result
    verify_lot(q, ev, pref, prod)
    assert checklots.verify(source, lots.render(result)) == (len(pref), pref[-1] if pref else 0)
    stats["python_H_less_q" if h < q else "python_H_equal_q" if h == q else "python_H_above_q"] += 1
    if pref:
        saved = json.loads(lots.render(result))
        saved["setup"][-1] = str(pref[-1] + 1)
        try:
            checklots.verify(source, json.dumps(saved))
        except ValueError:
            stats["terminal_mutations_refused"] += 1
        else:
            raise AssertionError("changed terminal objective accepted")


def cpp(binary, cases):
    content = "".join(f"{mode} {len(ev)} {q} {h}\n" + text_rows(ev)
                      for mode, q, h, ev in cases)
    proc = subprocess.run([binary, "--batch"], input=content, text=True,
                          capture_output=True, check=True)
    it = iter(proc.stdout.splitlines())
    assert not proc.stderr
    for mode, q, h, ev in cases:
        k = int(next(it))
        pref = list(map(int, next(it).split()))
        answer = list(map(int, next(it).split()))
        assert len(pref) == k
        if mode == "lots":
            verify_lot(q, ev, pref, answer)
            stats["cpp_lot_cases"] += 1
        else:
            verify_clock(q, ev, pref, answer)
            stats["cpp_clock_cases"] += 1
    assert next(it, None) is None


def generated():
    for q in range(1, 6):
        for H in range(q):
            yield "lots", q, H, []
            yield "clock", q, H, []
            for demands in product(range(q + 2), repeat=4):
                ev = [(d, H, w) for d, w in zip(demands, (7, 0, 5, 9))]
                yield "lots", q, H, ev
            for _ in range(150):
                ev = [(rng.randint(0, q + 1), rng.randint(0, H), rng.randint(0, 6))
                      for _ in range(rng.randint(1, 9))]
                yield "lots", q, H, ev
            for _ in range(360):
                r = rng.randint(-14, 2)
                ev = []
                for _ in range(rng.randint(1, 10)):
                    length = rng.choice((0, q - 1, q, q + H, q + H + 1, q * 4, rng.randrange(2 * q)))
                    d = r + length
                    ev.append((r, d, rng.randint(-2, 11)))
                    r = max(r, d - H) + rng.randint(0, 1)
                yield "clock", q, H, ev
    # The callback should still restore the cut of a promotion which was
    # immediately dropped because its coordinate is below the new base.
    yield "clock", 6, 2, [(0, 30, 7), (28, 32, 12)]
    yield "clock", 9, 4, [(0, 15, 7), (11, 20, 12), (16, 18, 13)]
    yield "clock", 999999999999, 1, [(-10**12, 10**12, 10**12), (10**12, 10**12, 1)]
    yield "clock", 2, 1, [(0, 2, 2), (1, 0, 3), (2, 9, 7)]


def python_cases():
    for q in range(1, 6):
        for H in (max(0, q - 1), q, 2 * q + 1):
            for ds in product(range(q + 2), repeat=3):
                verify_python(q, H, [(d, H, w) for d, w in zip(ds, (3, 9, 5))])
            for _ in range(55):
                ev = [(rng.randint(0, q + 1), rng.randint(0, H), rng.randint(0, 6))
                      for _ in range(rng.randint(0, 8))]
                verify_python(q, H, ev)
    for _ in range(130):
        scale = F(13, rng.randint(3, 61))
        q = rng.randint(1, 9)
        ev = [(rng.randint(0, q + 1), rng.randint(0, 2 * q), rng.randint(0, 9))
              for _ in range(9)]
        rows = [(d * scale, cap * scale, w * scale) for d, cap, w in ev]
        source = f"9 {q * scale}\n" + text_rows(rows)
        ans = lots.produce(*lots.parse(source))
        assert ans[0] == [v * scale for v in lot_values(q, ev)]
        checklots.verify(source, lots.render(ans))
        stats["rational_scaled"] += 1


def main():
    with TemporaryDirectory(prefix="audit-", dir=HERE) as out:
        binary = str(Path(out) / "short")
        flags = ["-std=c++20", "-O1", "-Wall", "-Wextra", "-Werror", "-DCHECK_STRUCTURE"]
        if "--san" in sys.argv:
            flags.extend(["-fsanitize=address,undefined", "-fno-sanitize-recover=all"])
        subprocess.run([os.environ.get("CXX", "c++"), *flags, str(CODE / "short.cpp"), "-o", binary],
                       cwd=out, check=True)
        cases = []
        for c in generated():
            cases.append(c)
            if len(cases) == 1000:
                cpp(binary, cases)
                cases = []
        if cases:
            cpp(binary, cases)
        reject = subprocess.run([binary], input="lots 1 3 3\n2 3 1\n",
                                text=True, capture_output=True)
        assert reject.returncode != 0 and "0<=H<q" in reject.stderr
        stats["cpp_H_equal_q_rejected"] += 1
    python_cases()
    print(json.dumps(dict(sorted(stats.items())), indent=2))


if __name__ == "__main__":
    main()

