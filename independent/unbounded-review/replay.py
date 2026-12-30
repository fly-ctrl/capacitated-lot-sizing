#!/usr/bin/env python3
"""Verify both archived receipts. Requires the Lean/Mathlib environment."""
from pathlib import Path
import json
import platform
import resource
from subprocess import check_output
import sys
from time import perf_counter

root = Path(__file__).resolve().parent


def replay(command, reference):
    start = perf_counter()
    result = check_output(command, cwd=root, text=True)
    elapsed = perf_counter()-start
    expected = (root / reference).read_text()
    if result != expected:
        raise SystemExit(f"receipt mismatch in {reference}")
    return round(elapsed, 3)


if __name__ == '__main__':
    lean = replay(["lean", "Pivot.lean"], "axioms.txt")
    check = replay([sys.executable, "-B", "check.py"], "check.json")
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps(dict(status="pass", lean_seconds=lean, check_seconds=check,
                          user_seconds=round(usage.ru_utime,3),
                          system_seconds=round(usage.ru_stime,3),
                          python=platform.python_version(),
                          lean=check_output(["lean","--version"], text=True).strip()),
                     indent=2, sort_keys=True))

