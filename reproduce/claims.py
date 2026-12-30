#!/usr/bin/env python3
"""Resolve reviewed claims against actual Lean module, name and source data.
By default compare the generated source map with the checked-in one.
"""
from pathlib import Path
import csv
import argparse
import os

ROOT = Path(__file__).resolve().parents[1]


def table(p):
    with p.open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))


def build(path):
    claims = table(ROOT/'lean/claims.tsv')
    sources = {'Charge.'+p.stem:p for p in (ROOT/'lean/Charge').glob('*.lean')}
    sources.update({p.stem:p for p in (ROOT/'independent').glob('*/*.lean')})
    sig = table(path/'signatures.tsv')
    located = {(r['module'],r['declaration']):r for r in sig if int(r['start'])>0}
    problems = []
    titles, referenced = [], set()
    content = []
    for item in claims:
        m, topic = item['module'], item['section']
        if not titles or titles[-1] != topic:
            titles.append(topic)
            content.extend(['','## '+topic,'','| Role | Mathematical statement or restriction | Source |',
                            '|---|---|---|'])
        links = []
        for name in item['symbols'].split():
            options = [r for (module,full),r in located.items()
                       if module==m and (name==full or full.endswith('.'+name))]
            if len(options)!=1:
                problems.append((m,name,[r['declaration'] for r in options]))
                continue
            r=options[0]
            referenced.add((m,r['declaration']))
            rel=Path(os.path.relpath(sources[m],ROOT/'lean')).as_posix()
            line='#L'+r['start']
            if r['end']!=r['start']: line+='-L'+r['end']
            links.append('[`'+r['declaration']+'`]('+rel+line+')')
        content.append('| '+item['role']+' | '+item['claim']+' | '+', '.join(links)+' |')
    if problems:
        raise ValueError(problems)
    if {k[0] for k in referenced} != set(sources):
        raise ValueError('missing source module in reviewed claims')
    header=f"""# What the formal statements prove

The following {len(claims)} entries link {len(referenced)} distinct declarations across {len(sources)} proof-bearing modules to the paper and supplements. The [full type inventory](../evidence/formal/signatures.tsv) contains all {len(sig):,} project declarations seen by Lean, including generated equations, projections and auxiliary proofs. Type strings come from Lean's pretty printer with proof arguments and universe levels suppressed. A zero source range means that Lean supplied no range. The [axiom ledger](../evidence/formal/axioms.tsv) can be joined on module and declaration name.

* **Model** gives definitions and input assumptions. **Result** is a conclusion on those mathematical objects. **Local** is one step or a supporting identity. **Bound** counts quantities in a stated representation. **Supplement** concerns additional models outside the main result.
* Each prefix can be treated as a separate horizon ending with empty stock. An optimizer for the last horizon need not be optimal if truncated. An interval certificate concerns one horizon. For the full WW problem, optimality is a property of the mathematical recurrence and is checked in software by separate optimization.
* The cumulative variable is a function on the reals. The formalization does not construct Borel measures. A finite-list algorithm refines the delayed state, cutoffs and trace through physical optimality and bounds the stored list lengths. It uses repeated one-batch lifts with real arithmetic. DirectFold also proves optimality using whole-row translations for every valid layout and proves that such layouts exist. Tree maintenance and the work of finding the nonempty rows have separate local lemmas or paper proofs. Equivalence and complexity of that optimized implementation remain paper arguments.
* The small-warehouse proof first normalizes with the next unit price. QuoteStream then proves the equivalent delayed update on observed requests. Unlike the linear-fee finite list, this state retains a mathematical function. Extension of a finite quote table beyond its last entry by a constant is implicit when using the total-function model.
* The lower-bound constructions do not formalize the external algebraic computation tree theorem, the cost of guard and instance generation, or the full asymptotic derivation. The surcharge proof does not formalize the complexity-theoretic hardness of its source problem.
* Further work outside the kernel includes the joint runtime and storage analysis for the executable algorithms, the independent regeneration implementation, general convex fee expansion, the [Appendix A comparisons](../paper/comparison.tex), C++ arithmetic and ownership, Python parsing, and all empirical and literature claims.

The links in the tables point to source lines. Run `python3 -B reproduce/claims.py` from the repository root to check resolution and detect drift. The scope summaries are editorial judgments. The script checks name and range correspondence and cannot decide semantic equivalence."""
    return header+'\n'+'\n'.join(content)+'\n'


def verify(path):
    result=build(path)
    if result != (ROOT/'lean/CORRESPONDENCE.md').read_text():
        raise ValueError('formal correspondence differs from the archived map')
    return len(table(ROOT/'lean/claims.tsv'))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true',help='regenerate the checked-in map')
    p.add_argument('--formal',type=Path,default=ROOT/'evidence/formal')
    args=p.parse_args()
    if args.write:
        (ROOT/'lean/CORRESPONDENCE.md').write_text(build(args.formal))
    print('PASS reviewed claims',verify(args.formal))
