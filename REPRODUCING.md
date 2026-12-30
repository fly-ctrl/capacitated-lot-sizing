# Reproduction guide for v1.0.0

Start in a fresh copy of the repository, with that directory as the working directory. All commands below use a POSIX shell. Preserve LF line endings. Keep Python assertions enabled. Use a fresh output location **outside** the repository for each run. The numerical tests, example programs, integrity checks, figure sources and project proofs are included. Compiler toolchains and Mathlib are external.

## 1. Check the archive and the evidence

When using the distribution files, first check the outer `SHA256SUMS` in the directory containing the two ZIPs and PDF. On macOS use `shasum -a 256 -c SHA256SUMS`. GNU systems can use `sha256sum -c SHA256SUMS`. Extract `capacitated-lot-sizing-v1.0.0.zip`. Inside its single top-level folder run

~~~sh
python3 -B reproduce/verify.py
python3 -B reproduce/claims.py
python3 -B code/planww.py examples/figure.in examples/figure.sol --method vertices
~~~

These commands use the Python standard library. The first checks the [inner inventory](MANIFEST.sha256), relative Markdown targets, source ranges in Lean links, the proof receipts, stored test counts, timing summaries, tables, figure inputs and PDF digest. The manifest covers repository files other than itself. Caches and local build directories are excluded. A checksum detects differences relative to a known copy. It does not authenticate the publisher or establish the theorems.

## 2. Build the programs and run the examples

The reference machine ran arm64 macOS 26.5, Apple Clang 21.0.0, C++20 and CPython 3.14.3. Use a 64-bit compiler and standard library with `__int128`, overflow built-ins and C++20 bit utilities. `CXX`, if set, should name one executable. Python's `resource` module and a POSIX temporary directory are needed for full measurements. Other compiler and OS combinations have not been qualified. The paper and archived evidence can be read without any build.

~~~sh
work=$(mktemp -d)
python3 -B reproduce/demo.py
python3 -B reproduce/all.py "$work/quick"
~~~

The quick profile also checks the archive before and after solving. The demo builds the integer solvers in a temporary directory and checks the bundled examples, including the rational example and alternative interval plans. See [file formats](code/README.md). An error return invalidates all output of that invocation.

## 3. Full profile

After preparing Lean and TeX as described below, the single command for the complete profile is

~~~sh
work=$(mktemp -d)
python3 -B reproduce/all.py "$work/full" --full --sanitize --performance --lean --identical-pdf
cat "$work/full/result.json"
~~~

A successful run records `"status": "pass"`. Subprocess logs and the rebuilt objects of interest are in that output directory. Compiled test executables and project Lean objects are temporary. Expect several minutes, a few GiB of RAM for Lean and temporary disk space for the toolchain and dependencies. Keep ample memory available because some large synthetic tests deliberately stress the allocation strategy.

| Flag | Action and expected result |
|---|---|
| `--full` | Includes the [alternative supply checks](review/alternative.py), independent physical oracles, representation checks, lower-bound instances, transformed models, space counters and high-range tests. |
| `--sanitize` | Adds selected AddressSanitizer and UndefinedBehaviorSanitizer builds. Requires both runtimes. With `--full` this gives 54 named stages. Some sanitizer drivers use reduced cases. |
| `--performance` | Repeats 765 lot-sizing, 1,330 clock and 1,116 paired runs. Compares input and answer identities and deterministic counters. Wall time and resident memory are recalculated. |
| `--lean` | Clean compile, declaration audit, signature comparison and 62 module replays. |
| `--paper` | Rebuild with the archived measurement table and vector PDFs. |
| `--identical-pdf` | As above, also requiring exact PDF bytes. Use `--paper` on a different TeX distribution. |

Individual numerical commands are also available.

~~~sh
work=$(mktemp -d)
python3 -B reproduce/check.py "$work/numerical" --full --sanitize
python3 -B reproduce/check.py "$work/reviews" --independent-only
~~~

The release provides [test counts and deterministic output hashes](evidence/checks/counters.json) in place of build logs. The full run compares generated output against these values. [Archived counters](evidence/checks/) include 1,695,481 primary WW instances with independent interval comparisons, 120,000 arbitrary-price cases, 8,192 additional high-range cases and 7,212 interval tests. Some drivers share inputs. Do not add overlapping counts. The [high-range identity](code/test_scale.py) makes a small-grid oracle applicable to much larger demands and multiplicities. Of those 8,192 instances, 5,665 have at least one bill exceeding signed 64-bit range.

For experiments, [the protocol](experiments/REPORT.md) details the input families, baseline restrictions, repeated trials, matched outputs and the separate multi-seed study. Full runs always use fresh inputs from the recorded generators. Rebuilding the paper continues to cite the archived trial results. This makes its numbers and PDF independent of the speed of the machine performing a replay.

## 4. Lean 4

Use [Lean 4.33.1](lean/lean-toolchain), the matching `leanchecker`, and the eight dependencies pinned in [lake-manifest.json](lean/lake-manifest.json), including [Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In an environment already provisioned with their compiled libraries, set `R15_MATHLIB_PATH` to the colon-separated absolute `lib/lean` paths, excluding any previous build of this project. `LEAN_PATH` is a fallback. The script rejects prebuilt project modules in dependency paths.

For a separate clean setup, with a compatible Lean installation and permission to download public dependencies, run the following from a disposable copy. The preparation can require network access. It is unnecessary with a local cache.

~~~sh
cd lean
lake exe cache get
lake build Charge
cd ..
~~~

The build above covers the main library. To include all supplemental modules and the independent declaration audit, run from the repository root

~~~sh
work=$(mktemp -d)
python3 -B reproduce/lean.py "$work/formal"
python3 -B reproduce/claims.py --formal "$work/formal"
~~~

The driver can discover the paths via `lake env` in the prepared local project. It compiles in a fresh temporary directory with `-DwarningAsError=true` and `-DautoImplicit=false`. The [receipt](evidence/formal/receipts.json) covers 49 main modules, 12 supplementary modules from the independent proofs and the top-level import. The declaration table includes 4,933 entries, of which 2,919 have Lean's theorem flag. Generated equations and helper declarations are included. The [map](lean/CORRESPONDENCE.md) explains proof scope. The scripts check the revisions of identifiable dependency checkouts. Cached dependency objects and the compiler remain trusted inputs. Replaying or independently rebuilding Mathlib is outside this profile.

## 5. Two paths to the paper

**Standalone LaTeX.** In a fresh directory unpack `capacitated-lot-sizing-v1.0.0-latex.zip`. There is no enclosing directory in this ZIP. It includes `measurements.tex`, all other TeX inputs, three PDF figures, the Vera notice and licensing information. Run directly from the extraction directory. No Python, bibliography program, image conversion, shell escape or parent checkout is needed.

~~~sh
for pass in 1 2 3
do
  pdflatex -interaction=nonstopmode -file-line-error -halt-on-error -no-shell-escape -recorder lot-sizing.tex || exit 1
done
~~~

The reference was built with pdfTeX 1.40.29 in TeX Live 2026. Packages include `geometry`, `fontenc`, `lmodern`, `amsmath`, `amssymb`, `amsthm`, `booktabs`, `graphicx`, `xcolor`, `array` and `hyperref` with standard dependencies. Use pdfLaTeX, since the main source uses pdfTeX suppression primitives. The bibliography is in [refs.tex](paper/refs.tex). Compare with [the archived PDF](output/pdf/lot-sizing.pdf).

**Repository build.** From the repository root the driver checks that the TeX table exactly matches the [archived WW data](evidence/ww/summary.csv), uses a fresh working directory and checks the recorder and final warnings.

~~~sh
work=$(mktemp -d)
python3 -B reproduce/paper.py "$work/pdf" --logs "$work/tex-logs"
cmp "$work/pdf/lot-sizing.pdf" output/pdf/lot-sizing.pdf
~~~

Optional regeneration uses Python 3.12.16 with ReportLab 4.4.10 and its Vera fonts. The layout check uses pdfplumber 0.11.9. The supplementary plots also use pypdfium2 5.13.0 and Pillow 13.0.0. Choose an interpreter with those packages. These checks are separate from `all.py`.

~~~sh
work=$(mktemp -d)
python3 -B reproduce/paper.py "$work/redrawn" --regenerate
python3 -B reproduce/paper_check.py "$work/redrawn/lot-sizing.pdf" > "$work/layout.json"
python3 -B experiments/plot.py "$work/plots"
~~~

The archived [layout report](evidence/layout.json) describes 34 pages. Byte identity requires the same effective typesetter, fonts and package versions. The supplied vector PDFs suffice on other machines. The two PNG plots appear in the experiment report only.

## 6. Rebuild the archives

~~~sh
work=$(mktemp -d)
python3 -B reproduce/package.py "$work/dist"
~~~

This reads the pinned [version](VERSION) and manifest. Entry order, timestamps and permissions are fixed. ZIP members are stored uncompressed. The program rereads all members and writes the two ZIPs, `lot-sizing.pdf` and `SHA256SUMS`. The maintainer-only option `--refresh-manifest` rewrites the inner checksums after intentional changes. Do not use it to verify an existing release or to bypass a failed check. No network publishing step is part of this workflow.
