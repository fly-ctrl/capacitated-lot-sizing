# Capacitated lot sizing in optimal time and linear space under Wagner–Whitin costs

**v1.0.0** · [Paper (PDF)](output/pdf/lot-sizing.pdf) · [中文导读](README.zh-CN.md) · [Reproduction guide](REPRODUCING.md) · [Proof map](lean/CORRESPONDENCE.md) · [Measurements](experiments/REPORT.md)

**AI-authored by OpenAI Codex**  
**Pengfei Lian (fly-ctrl)**  
Project Organizer and Repository Maintainer

This repository studies how to make a single item over time when each batch costs a fixed fee and may be partially filled. At the end of every period, the stock has an upper bound that can change. For each prefix, the solver reports its own minimum cost with empty final stock. It returns a production plan for the longest feasible prefix.

## A three-period example

Run with Python 3 and its standard library. No compiler, solver package or network access is needed for this example.

~~~sh
python3 -B code/planww.py < examples/figure.in
~~~

~~~text
3
0 0 11/2
1 0 4
~~~

The three periods are feasible. The final plan makes one unit early and four at the end. Its fee, production and holding bill is $11/2$. Stopping after one period would cost zero, even though the final plan had already spent one unit by then. This is the example in Figure 1 of the [paper](paper/measure.tex). The exact [input](examples/figure.in) and [answer](examples/figure.sol) are included.

Check the example against an independent enumeration of candidate vertices.

~~~sh
python3 -B code/planww.py examples/figure.in examples/figure.sol --method vertices
~~~

## Model and result

One batch produces at most $q>0$. For period $i$, let $D_i,H_i,f_i,p_i,h_i,m_i$ denote demand, the end-stock limit, the fee per batch, the unit production price, the holding rate and the maximum batch count. Demand, stock limits and fees are nonnegative. Production may be fractional. There is no backlog, disposal or initial stock. The effective rate $p_i+h_i-p_{i+1}$ is nonnegative. Setup fees can vary freely subject to their sign.

$$
s_i=s_{i-1}+u_i-D_i,\qquad 0\le s_i\le H_i,\qquad 0\le u_i\le m_i q .
$$

The cost is $\sum_i(f_i\lceil u_i/q\rceil+p_i u_i+h_i s_i)$. The one-batch case charges once for each period of positive production. The last stock is zero. A separate period surcharge can lead to weak NP-completeness under the [restrictions in Section 6](paper/prices.tex).

| Input class | Worst-case work without floor |
|---|---|
| At most one batch per period, unrestricted or varying warehouse limits | $\Theta(n\log(2+n))$ |
| At most one batch, $H_i\le H<q$ | $\Theta(n\log(2+\min\{n,H/(q-H)\}))$ |
| At most $M\ge1$ batches per period | Add $n\log(1+M)$ inside either order bound |

All these upper bounds use $O(n)$ simultaneous records, including the saved decisions for one plan. The comparison algorithms use exact real arithmetic. The lower bounds concern a single terminal value in algebraic computation trees. A unit-cost floor instruction removes the extra quotient work from the upper bound. The topology argument does not give the same lower bound with floor or on an integer word RAM. The small-warehouse algorithm is given the common upper bound $H$.

The difference between two normalized cost values one batch apart is the cumulative mass of a positive measure. Atoms describe jumps. Densities describe slopes. Splitting the measure by a fee, lifting a suffix and folding at demand replace an enumeration of possible stock levels. The paper charges for changes to the order of these pieces, including interleaved tree merges and repairs. See the [recurrence](paper/measure.tex), [linear-space data structure](paper/structure.tex), [small-warehouse algorithm](paper/narrow.tex) and [lower bounds](paper/lower.tex).

The result answers the **common no-backlogging, constant-capacity, Wagner–Whitin branch** of questions in [Hwang and van den Heuvel, Section 6](https://repub.eur.nl/pub/18591/EI2010-17.pdf#page=28) and [Akbalık, Penz and Rapine, Table 1 and Sections 3 and 5](https://doi.org/10.1007/s10479-015-1816-6). The comparable partial-batch bound in [Van Vyve](https://doi.org/10.1287/moor.1070.0257) is Proposition 3.6. Proposition 3.4 requires full discrete batches. See [scope and prior work](review/ORIGINS.md) and the [model comparisons in Appendix A](paper/comparison.tex). The paper makes no claim of worldwide priority.

## Run and verify

The C++20 programs require a compiler with signed and unsigned 128-bit integers. Run from the repository root on a POSIX system.

~~~sh
work=$(mktemp -d)
c++ -std=c++20 -O3 code/ww.cpp -o "$work/ww"
"$work/ww" < examples/ww.in > "$work/ww.sol"
python3 -B code/planww.py examples/ww.in "$work/ww.sol" --method intervals
python3 -B reproduce/demo.py
python3 -B reproduce/verify.py
~~~

The first input line contains `n q`. The next $n$ lines contain `D H f p h m`. Use a finite nonbinding ceiling, for example the total available production, for an unbounded warehouse. Output has three lines even when the feasible prefix is empty. The lines contain its length, all its prefix optima and one chronological production vector. Input after the first infeasible row must still satisfy the file contract. Discard output if a command exits with an error.

| Implementation | Intended use |
|---|---|
| [Mixed C++](code/ww.hpp) | Bounded integers, exact radix order and 128-bit bills. Default mode. |
| [Packed blocks](code/narrow.hpp) | Use `--narrow` only if every written limit is strictly below $q$. The C++ library also accepts nondecreasing total price quotes. |
| [Regeneration](code/intervals.hpp) | `--intervals` uses price ranks with no measure operations. It takes $O(n^2\log(2+n))$ work in the integer model. |
| [Exact rational solver](independent/mixed/mixed.py) | The dynamic comparison tree with exact fractions. Allows signed linear rates satisfying the cost condition. |
| [Verification program](code/planww.py) | Check every prefix and the returned bill. `permissions` and `vertices` suit small inputs. `intervals` uses [independent regeneration](review/regeneration.md). `stream` repeats the fast rational recurrence. |

For the C++ lot-sizing CLI, $n\le10^6$, $1\le q\le10^9$, $0\le f,p,h,m\le10^9$, $0\le D,H\le10^{15}$ and $q\sum_i m_i\le10^{15}$. The sum of the $n-1$ effective rates is at most $10^9$. The input parser and the tree both rely on these bounds. Other programs have their own [contracts and examples](code/README.md). The mathematical model has no such fixed word sizes.

## Additional results and evidence

- [Weighted scheduling and signed deposits](paper/clock.tex) admit a terminal interval certificate. [proofcheck.py](code/proofcheck.py) verifies it. [prefixcheck.py](code/prefixcheck.py) adds a separate optimization for earlier prefixes. A short certificate for the full mixed model remains open.
- [Cumulative windows and order discounts](review/transforms.md) explain two transformations. The discount equivalence needs a separate order cap and a fixed horizon.
- [Lean statements](lean/CORRESPONDENCE.md) cover real billed optimality, both repeated and direct row folds, recovery, selected bounds and reductions. The optimized trees, their joint complexity and the C++ executables have no end-to-end machine proof.
- [Checks](evidence/checks/checks.json), [formal receipts](evidence/formal/receipts.json), [timings](experiments/RESULTS.md) and the [file inventory](MANIFEST.sha256) are included. The synthetic experiments show reversals between methods. Read the [protocol](experiments/REPORT.md) before quoting a speed ratio.
- [Reproduction](REPRODUCING.md) includes a clean Lean replay and a standalone pdfLaTeX build. The generated [table](paper/measurements.tex) and all three vector figures ship with the source.

OpenAI Codex performed the research, derivations, literature review, formalization, programming, experiments, internal checks and writing autonomously. The organizer and maintainer role carries no claim of human mathematical authorship or independent human peer review. This preprint has not undergone independent human peer review. See [contributions and exceptions](NOTICE.md).

## Citation and reuse

Use the [BibTeX entry](CITATION.bib) and the [versioned preprint and reproducibility files](https://github.com/fly-ctrl/capacitated-lot-sizing/releases/tag/v1.0.0). The attribution distinguishes the AI research and writing from the organizer's role.

[Licensing and exceptions](LICENSE.md) specify MIT for original code and Lean, CC BY 4.0 for the article, LaTeX, original charts and documentation, and CC0 1.0 for original instances and applicable self-generated data, within the rights available. Third-party terms remain in force.

The 2010 and 2015 sources concern one overlapping Wagner–Whitin question. The public abstracts on two production modes and on subcontracting leave some special cases unresolved in the priority review. See [Appendix A](paper/comparison.tex). We make no worldwide priority claim.
