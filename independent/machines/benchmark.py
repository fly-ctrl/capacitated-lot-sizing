"""Process-isolated smoke measurements of the reference code, not the flow oracle."""
from argparse import ArgumentParser
from random import Random
from time import perf_counter, process_time
import platform
import resource
import subprocess
import sys

from machines import solve
from verify import verify


def sample(name, n):
    rng = Random(15033+n)
    if name == "coincident":
        return [(0, n//8, rng.randrange(1, n)) for i in range(n)], 4, 1
    if name == "spread":
        return [(13*i, 13*i+40+(i % 7), rng.randrange(1, n)) for i in range(n)], 3, 37
    if name == "residues":
        q = 10**35+111
        step = q//17
        return [(step*i, step*i+q+q//3, rng.randrange(1, n))
                for i in range(n)], 11, q
    raise ValueError(name)


def worker(name, n):
    jobs, m, q = sample(name, n)
    wall, cpu = perf_counter(), process_time()
    ans = solve(jobs, m, q)
    wall, cpu = perf_counter()-wall, process_time()-cpu
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    if sys.platform != "darwin":
        peak *= 1024
    verify(jobs, m, q, ans, check_all=False)
    stats = ans["stats"]
    print(name, n, m, ans["value"], len(ans["certificate"]), stats["vertices"], stats["edges"],
          stats["ssp_paths"], stats["support_cycles"], f"{wall:.6f}", f"{cpu:.6f}", peak)


def main():
    parser = ArgumentParser()
    parser.add_argument("--case")
    parser.add_argument("--n", type=int)
    args = parser.parse_args()
    if args.case:
        worker(args.case, args.n)
        return
    print("python", platform.python_version(), platform.system(), platform.release(), platform.machine(), flush=True)
    print("family n m value cover_terms nodes arcs ssp_paths cancellations wall_s cpu_s peak_bytes", flush=True)
    for name in ("coincident", "spread", "residues"):
        for n in (64, 128, 256, 512):
            subprocess.run([sys.executable, "-B", __file__, "--case", name, "--n", str(n)], check=True)


if __name__ == "__main__":
    main()
