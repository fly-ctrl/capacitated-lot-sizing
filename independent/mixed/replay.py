#!/usr/bin/env python3
"""Run the test suite in a child and compare it with the included receipt."""
import json
from pathlib import Path
import platform
import resource
import subprocess
import sys
import time

if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    start = time.perf_counter()
    out = subprocess.run([sys.executable, "-B", "validate.py"], cwd=base,
                         check=True, capture_output=False, stdout=subprocess.PIPE)
    wall = time.perf_counter() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    same = json.loads(out.stdout) == json.loads((base / "check.json").read_text())
    if not same:
        raise SystemExit("test counters differ from the archived receipt")
    print(json.dumps(dict(status="pass", python=platform.python_version(),
                          system=platform.system(), machine=platform.machine(),
                          suite_wall_seconds=round(wall, 3),
                          suite_user_seconds=round(usage.ru_utime, 3),
                          suite_system_seconds=round(usage.ru_stime, 3),
                          suite_peak_rss=usage.ru_maxrss,
                          rss_units="bytes" if sys.platform == "darwin" else "native"),
                     sort_keys=True, indent=2))

