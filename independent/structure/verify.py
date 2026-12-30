#!/usr/bin/env python3
"""Repeat three independent assertion-based checks and compare saved counters."""
import json
import platform
import subprocess
import sys
from pathlib import Path
from time import perf_counter

try:
    import resource
except ImportError:
    resource = None

HERE = Path(__file__).resolve().parent


def main():
    print(f"Python {platform.python_version()} {sys.platform} {platform.machine()}")
    for source, expected in (("crosscheck.py", "checks.json"),
                             ("test_stream.py", "stream-checks.json"),
                             ("test_center.py", "center-checks.json")):
        started = perf_counter()
        result = subprocess.run([sys.executable, "-B", source], cwd=HERE,
                                check=True, text=True, stdout=subprocess.PIPE)
        observed = json.loads(result.stdout)
        wanted = json.loads((HERE / expected).read_text(encoding="utf-8"))
        if observed != wanted:
            raise RuntimeError(f"Different counters in {source}. Inspect the random seed or runtime: {observed!r}")
        print(f"PASS {source} counters={len(observed)} elapsed_s={perf_counter() - started:.3f}")
    if resource is not None:
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        unit = {"darwin": "bytes", "linux": "KiB"}.get(sys.platform, "system units")
        print(f"sum_child_user_s={usage.ru_utime:.3f} sum_child_system_s={usage.ru_stime:.3f}")
        print(f"child_maxrss={usage.ru_maxrss} {unit}")


if __name__ == "__main__":
    main()

