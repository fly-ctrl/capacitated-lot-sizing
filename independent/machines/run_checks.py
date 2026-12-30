"""Reproduce the self-contained Python checks and optional Lean kernel audit."""
from argparse import ArgumentParser
from pathlib import Path
from time import perf_counter
import hashlib
import json
import platform
import subprocess
import sys

try:
    import resource
except ImportError:
    resource = None

BASE = Path(__file__).resolve().parent


def invoke(*args, data=None):
    command = [sys.executable, "-B", *args]
    print("python3 -B", *args, flush=True)
    result = subprocess.run(command, cwd=BASE, input=data, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, check=True)
    return result.stdout


def main():
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    wall = perf_counter()
    print("python", platform.python_version(), platform.system(), platform.release(), platform.machine())
    source = (BASE / "example.in").read_text(encoding="utf-8")
    output = invoke("machines.py", data=source)
    assert json.loads(output) == json.loads((BASE / "example.json").read_text(encoding="utf-8"))
    print("example JSON matched")
    print(invoke("verify.py", "example.in", "example.json"), end="")
    print(invoke("verify.py", "example.in", "example.json", "--primal-dual-only"), end="")
    for script in ("exploration.py", "monotonicity.py", "test_machines.py"):
        print(invoke(script), end="")
    if args.lean:
        actual = invoke("check_lean.py").splitlines()
        reference = json.loads((BASE / "audit.json").read_text())["output_sha256"]
        # Toolchain host information may differ.
        if hashlib.sha256("\n".join(actual[1:]).encode()).hexdigest() != reference:
            raise ValueError("Lean audit changed")
        print(actual[0])
        print(actual[-1])
    print("PASS elapsed_s", round(perf_counter()-wall, 6))
    if resource is not None:
        ru = resource.getrusage(resource.RUSAGE_CHILDREN)
        print("RUSAGE_CHILDREN user_s", round(ru.ru_utime, 6), "system_s", round(ru.ru_stime, 6),
              "ru_maxrss_raw", ru.ru_maxrss)


if __name__ == "__main__":
    main()
