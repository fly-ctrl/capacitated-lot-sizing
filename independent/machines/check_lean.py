"""Compile the five independent modules, replay them, audit named theorems.

Set LEAN and optionally LEANCHECKER to paths, or put Lean 4.33.1 on PATH.
This script uses only Python's standard library and the Lean toolchain.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import os
import re
import subprocess

BASE = Path(__file__).resolve().parent
UNITS = ("Machines", "Face", "Bridge", "Execution", "Perturbation")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def program(var, name, path):
    found = which(os.environ.get(var, name), path=path)
    if found is None:
        raise SystemExit(f"set {var} or put {name} on PATH")
    return str(Path(found).absolute())


def run(args, env, cwd):
    job = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8")
    if job.returncode:
        print(job.stdout)
        job.check_returncode()
    return job.stdout.strip()


def inspect(lines, expected):
    names = []
    for line in lines.splitlines():
        found = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]", line)
        none = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if found:
            name, uses = found.groups()
            if not set(uses.split(", ")) <= ALLOWED:
                raise ValueError(line)
        elif none:
            name = none.group(1)
        else:
            raise ValueError(f"unexpected Lean output {line!r}")
        names.append(name)
    if names != expected:
        raise ValueError((names, expected))


def main():
    env = os.environ.copy()
    lean = program("LEAN", "lean", env["PATH"])
    env["PATH"] = str(Path(lean).parent) + os.pathsep + env["PATH"]
    replay = program("LEANCHECKER", "leanchecker", env["PATH"])
    with TemporaryDirectory(prefix="machine-audit-", dir=BASE) as temp:
        env["LEAN_PATH"] = temp
        print(run([lean, "--version"], env, temp))
        all_names, probes = [], 0
        for unit in UNITS:
            path = BASE / (unit + ".lean")
            text = path.read_text(encoding="utf-8")
            if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", text):
                raise ValueError(f"unexpected proof feature in {unit}")
            ns, = re.findall(r"^namespace (\w+)$", text, flags=re.MULTILINE)
            theorems = re.findall(r"^theorem (\w+)", text, flags=re.MULTILINE)
            names = re.findall(r"^#print axioms (\w+)$", text, flags=re.MULTILINE)
            if len(names) != 9 or not set(names) <= set(theorems):
                raise ValueError(unit)
            all_names += [ns + "." + name for name in theorems]
            output = run([lean, "-DwarningAsError=true", "-j", "2",
                          "-o", str(Path(temp) / (unit + ".olean")), unit + ".lean"], env, BASE)
            inspect(output, [ns + "." + name for name in names])
            probes += len(names)
            msg = run([replay, "-v", unit], env, temp)
            if msg != "replaying " + unit:
                raise ValueError((unit, msg))
            print("compiled and replayed", unit, len(theorems), "theorems", flush=True)
        if len(all_names) != len(set(all_names)):
            raise ValueError("duplicate declaration name")
        audit = "import Perturbation\n" + "".join(f"#print axioms {x}\n" for x in all_names)
        (Path(temp) / "Audit.lean").write_text(audit, encoding="utf-8")
        output = run([lean, "-DwarningAsError=true", "-j", "2", "Audit.lean"], env, temp)
        inspect(output, all_names)
        print(output)
        print("PASS", len(UNITS), "modules", probes, "inline checks",
              len(all_names), "distinct named theorem dependency lists")


if __name__ == "__main__":
    main()
