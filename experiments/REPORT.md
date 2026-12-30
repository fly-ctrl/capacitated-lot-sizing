# Experiments and interpretation

The [results tables](RESULTS.md) put both faster and slower cases beside the corresponding memory measurements. All figures describe the included C++ implementations on generated inputs. The theoretical bounds concern worst-case operation and record counts. The tests contain no industrial traces and no comparison with an external commercial solver.

## Protocol

The [platform record](../evidence/platform.txt) and per-study environment files describe an arm64 macOS 26.5 machine with Apple Clang 21.0.0, C++20, `-O3 -DNDEBUG`. The measured code uses 128-bit arithmetic for lot-sizing bills, 64-bit arithmetic for clock rewards and hardware integer division. In particular these measurements do not compare floor-free algebraic computation trees. Python 3.14.3 runs one child process at a time.

| Study | Input cases | Method and input combinations | Repetitions | Timed processes | Data |
|---|---:|---:|---:|---:|---|
| [Lot sizing](wwrun.py) | 60 | 153 | 5 | 765 | [Raw](../evidence/ww/runs.csv) · [Summary](../evidence/ww/summary.csv) · [Environment](../evidence/ww/environment.json) |
| [Clocks](run.py) | 43 | 266 | 5 | 1,330 | [Raw](../evidence/performance/runs.csv) · [Summary](../evidence/performance/summary.csv) · [Environment](../evidence/performance/environment.json) |
| [Paired analysis](paired.py) | 144 | 372 | 3 | 1,116 | [Raw](../evidence/paired/runs.csv) · [Summary](../evidence/paired/summary.csv) · [Environment](../evidence/paired/environment.json) |

In the first two studies each trial shuffles the entire method and size list using a generator initialized with 729013. Each child recreates the deterministic input using seed 12289 and the relevant `recipe` in [wwbench.cpp](wwbench.cpp) or [bench.cpp](bench.cpp). Methods on a case receive the same data. Generator work, program startup and compilation are excluded. The timer runs from invocation until return, including method-specific checks and conversions, solver initialization, temporary workspace destruction, every feasible prefix value and reconstruction of a plan. Results remain in memory. Certificate construction is included for methods emitting prices. Independent evaluation, digest computation, formatting and file I/O follow the timer. Instrumentation in the measured code includes method-specific counters. Different representations and input checks can have different costs.

The first two studies report each median over five processes, alongside the full time range in the summaries. Repetition alone only measures run variation on identical data. The paired study additionally varies seeds. It defines 12 family-size cases, each with 12 seeds `137 + 1009 i`, $0\le i<12$. In each of three rounds, all 372 method and input combinations run in shuffled order using generator seed 307951. Each ratio uses the two medians **on the same input**. The interval in [the table](RESULTS.md#paired-sensitivity-analysis) spans the observed ratios across those seeds. Deterministic adversarial examples are excluded from this sweep. No pinning, frequency control, uncertainty estimate for a workload population, or selection of the best trial was used.

Peak process RSS is read immediately after return, via `getrusage`. It includes the program, generated input, output arrays, and allocator effects. The runners use bytes on macOS and convert KiB to bytes on Linux. One MiB is $2^{20}$ bytes. The earlier high-water mark is retained for context. Subtracting it need not yield solver memory. The peak and time medians may come from different repetitions. A missing cell is a comparison omitted by the predefined method and size lists. It does not record a timeout.

## Lot sizing

`mixed` maintains the full measure with integer radix keys. `narrow` uses blocks only below one batch. `grid` fills every reachable integer stock cell, using binary search for the same cutoff rule and storing one cutoff per period. Its cost for maximum integer stock $H$ is $O(n(1+H))$ operations and $O(n+H)$ space. `intervals` is the independent [multiple-batch interval DP](../review/regeneration.md) with counts indexed by price. `margin` is a separate [single-batch method](../independent/margins/margins.hpp). Both interval methods have a quadratic-logarithmic worst-case bound and can end a scan when the full-batch suffix becomes infeasible. These are project implementations, with no attribution of observed speeds to published code by others. `short` applies only to a setup-only case that can be translated to a clock.

- The default batch size is 1,000,003. Baseline pseudo-random draws use remainders to generate $D\in[0,q]$, $p\in[1,19]$, $h=20-p$, $f\in[0,83q)$. A nonbinding bound of $10^{15}$ is used for `unbounded`. In `warehouse` the bound is at most $7q$ and occasional demands exceed a batch when feasible. `stack` places demand $nq$ at the end and can trigger many folds in one update.
- `var` uses $q=7919$ and zero to seven batches. `bulk` uses $q=49$, $H=41$, up to $10^7$ permissions and demand near capacity. `tiny` uses $q=7$, $H=4$. `buffer` uses $q=29$ and varying limits up to 127.
- `shelf` uses half-batch storage rounded down. `near` in the paired study uses $H=q-1$ with random demands and costs. `fan` and `prices` also have $H=q-1$, with rising fees and deterministic small demands. `fan` has $q=2{,}000{,}003$, $D=1$, $p=h=0$. `prices` has $D=2$, $p=h=1$.

![Half-batch and nearly full-batch storage with different inputs](figures/ww.png)

On one million periods `shelf` took 185.284 ms for `mixed` and 56.565 ms for `narrow`, with slightly higher peak memory for the latter. In `fan` the narrow solver used 500,000 block slots and took 464.466 ms (range 462.898–735.531), against 120.299 ms for `mixed`. On random `near` inputs at 131,072 periods it was faster in all 12 seeds. The mathematical dependence on the storage gap bounds what can happen, while the sequence of marks determines how many blocks occur. With five stock cells, `grid` beat both implementations. On `unbounded` the mixed solver used 4,483,042 trie node slots and 499,567 row slots. An explicit grid at this scale would be a different experiment.

At 2,048 periods the paired `intervals` to `mixed` time ratio varied from 93.83 to 97.17 on `unbounded` and from 0.76 to 0.81 on `shelf`. Short suffix scans can favor the interval method. Some timings here are well below a millisecond. At the smallest sizes fixed allocation and call costs matter.

## Clocks

`plain` uses the atomic solver without emitting a certificate and combines coincident positions. `direct` retains separate identifiers and emits the prices. `rank` additionally precomputes ranks. Price construction, history maintenance and the change in possible merging all contribute to their timing differences. `avl` is the persistent method from the earlier replenishment project. `sparse`, `adaptive` and `budget` use sparse states or switches back to the persistent method. `list` sweeps sorted atoms and `dense` scans integer budgets. `short` uses packed blocks for compatible overlapping windows. The earlier headers in [legacy](legacy) are used only by the comparison drivers. Input construction and traceback are made common where possible.

![Matched clock comparisons, with no method asked to emit prices](figures/clock.png)

- At $n=65{,}536$, `triangle` sets $q=n$, $C=n(n-1)+1$, unit replenishment and rising rewards. Median times for `avl`, `plain` and `direct` were 477.380, 6.770 and 7.031 ms. The first and last times differ by about 68 times on **this constructed instance**. The matched comparison is `avl` against `plain`. The persistent structure is deliberately stressed. The [separate counter study](../evidence/space.csv) at this size reports 2,147,516,416 logical positive jumps, 2,064,372 distinct live nodes under the final jump root and 2,326,509 across both persistent roots. The explicit zero runs are important for the paper's representation-specific lower bound.
- `compete` reduces the width to about $n^2/5$ with random rewards. `flat` has width $2q$. The equal-width adaptive compression theorem in the paper is distinct from these baseline switches.
- In `mix` the width is $64q+143$ and replenishment and rewards vary. At one million periods `list` held at most 111 live positions and took 101.592 ms, compared with 174.707 ms for `plain`. `direct` took 287.950 ms and emitted 918,969 prices. Across 12 seeds at 131,072 periods the median `list` to `plain` ratio was 0.553. The unit-charge and pulse families likewise favor compact scans. These rankings exclude any general speedup claim.
- `drop` introduces a falling deadline every 521 steps. `packed`, `thin` and `shuttle` vary the overlap and the shift sequence. Narrow-overlap methods can lose on a nearly full overlap.

## Integrity and regeneration

Both timed drivers first check 5,000 small instances. The archived runs record [15,668 lot-sizing comparisons](../evidence/checks/counters.json) and [55,000 clock comparisons](../evidence/checks/counters.json). Every returned plan on the timed inputs gets a feasibility and objective check. The clock driver checks extra prices when present and compares digests of the entire prefix and decision arrays across methods. The lot-sizing driver compares all prefix digests and final costs, and compares production digests among `mixed`, `narrow` and `grid`. Other plans may break ties differently. These 64-bit rolling digests can collide. The [correctness suite](../reproduce/check.py) also makes direct small-instance comparisons without digests.

Use a fresh output directory for each script. Timings and resident memory are machine dependent. The [combined driver](../reproduce/all.py) compares deterministic columns to archived results. The tables and plot scripts read the archives. Redrawing the two optional PNGs uses ReportLab, pypdfium2 and Pillow. Neither PNG is a dependency of the article.

~~~sh
work=$(mktemp -d)
python3 -B experiments/wwrun.py "$work/lot-study" --full
python3 -B experiments/run.py "$work/clock-study" --full
python3 -B experiments/paired.py "$work/seed-study"
python3 -B experiments/paired.py "$work/seed-study" --verify
python3 -B experiments/tables.py --verify
python3 -B experiments/plot.py "$work/lot-plots"
~~~
