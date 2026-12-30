#!/usr/bin/env python3
"""Build the three standalone Std modules and replay named modules only."""
from pathlib import Path
import os
import platform
import re
import shutil
import subprocess
import tempfile
from time import perf_counter

try:
    import resource
except ImportError:
    resource = None

HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "Rotation": ("turn_ok", "repair_ok", "insert_ok", "logarithmic", "total", "bound"),
    "Virtual": ("compact", "accounts", "norm_meld", "cut_ok", "rotate_single", "rotate_double"),
    "Kernel": ("slope", "short", "compression", "swap_low", "force"),
}


def run():
    lean = os.environ.get("LEAN", "lean")
    replay = os.environ.get("LEANCHECKER", "leanchecker")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version)
    if "4.33.1" not in version:
        raise RuntimeError("Use Lean 4.33.1 to match the archived run")
    started = perf_counter()
    with tempfile.TemporaryDirectory(prefix="structures-", dir=HERE) as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = tmp
        for name, expected in EXPECTED.items():
            source = name + ".lean"
            shutil.copyfile(HERE / source, Path(tmp) / source)
            result = subprocess.run([lean, "-j", "2", "-DwarningAsError=true",
                                     "-o", name + ".olean", source],
                                    text=True, cwd=tmp, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end="")
            result.check_returncode()
            found = re.findall(r"'EqualCharge\.(\w+)\.(\w+)' depends on axioms: \[([^\]]*)\]",
                               result.stdout)
            if [(a, b) for a, b, _ in found] != [(name, e) for e in expected]:
                raise RuntimeError(f"Unexpected report for {name}")
            for _, _, raw in found:
                if not set(raw.split(", ")) <= ALLOWED:
                    raise RuntimeError(f"Unexpected dependency in {name}")
            check = subprocess.run([replay, "-v", name], text=True, cwd=tmp, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   timeout=90)
            print(check.stdout.replace(tmp, "<isolated>"), end="")
            check.check_returncode()
            if check.stdout.splitlines() != [f"replaying {name}"]:
                raise RuntimeError(f"Unexpected modules replayed for {name}")
            print(f"PASS replay {name}")
    print(f"elapsed_s={perf_counter()-started:.3f}")
    if resource is not None:
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        unit = "bytes" if platform.system() == "Darwin" else "OS units"
        print(f"sum_child_user_s={usage.ru_utime:.3f} sum_child_system_s={usage.ru_stime:.3f}")
        print(f"child_maxrss={usage.ru_maxrss} {unit}")


if __name__ == "__main__":
    run()

