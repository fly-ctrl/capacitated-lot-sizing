#!/usr/bin/env python3
"""Recreate the public results tables from the archived summaries, without plotting."""
from pathlib import Path
import argparse
import csv

ROOT=Path(__file__).resolve().parents[1]

def load(kind):
    with (ROOT/'evidence'/kind/'summary.csv').open(newline='') as fp:
        return list(csv.DictReader(fp))

def render():
    out=['# Measured results','',
         'See the [protocol](REPORT.md) for cost conventions and interpretation. '
         'Each single-seed cell shows median milliseconds and peak MiB, separated by a slash. '
         'The medians are computed separately over five processes. A dash means unmeasured.','']
    def basic(k,names,rows,title):
        lookup={(r['family'],int(r['n']),r['method']):r for r in load(k)}
        out.extend(['## '+title,'','| Family | Periods | '+' | '.join(names)+' |',
                    '|---|---:|'+'---:|'*len(names)])
        def cell(row,m):
            r=lookup.get((*row,m))
            if r is None: return '—'
            return f"{float(r['median_sec'])*1000:,.3f} / {float(r['median_MiB']):,.2f}"
        for row in rows:
            out.append(f'| {row[0]} | {row[1]:,} | '+
                       ' | '.join(cell(row,k) for k in names)+' |')
        out.append('')
    fam='unbounded warehouse stack var bulk tiny buffer shelf prices fan'.split()
    basic('ww',['mixed','narrow','grid','short'],[(f,10**6) for f in fam],
          'Lot sizing at the largest horizon')
    basic('ww',['mixed','intervals','margin','narrow','grid'],[(f,2048) for f in fam],
          'Lot sizing with independent interval solvers')
    basic('performance',['plain','list','avl','dense','short','direct'],
          [(f,65536) for f in ['triangle','compete','flat']]+
          [(f,10**6) for f in 'unit pulse mix drop packed thin shuttle'.split()],
          'Clocks with the certificate method in the last column')
    out.extend(['## Paired sensitivity analysis','',
                'For each seed, divide the median time of method B by the median time of A. '
                'Below 1 favors B. The interval is the minimum to maximum over 12 seeds. '
                'The two time columns are the medians across seeds, in milliseconds. '
                'Only direct emits prices.','',
                '| Family | Periods | A | B | A ms | B ms | Median B/A | Range | B faster |',
                '|---|---:|---|---|---:|---:|---:|---:|---:|'])
    for r in load('paired'):
        def num(k): return f"{float(r[k]):.3f}"
        out.append(f"| {r['family']} | {int(r['n']):,} | {r['ref']} | {r['method']} | "+
                   f"{num('ref_ms')} | {num('median_ms')} | {num('median_ratio')} | "+
                   f"{num('min_ratio')}–{num('max_ratio')} | {r['wins']}/{r['seeds']} |")
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--verify',action='store_true')
    args=ap.parse_args()
    if args.verify:
        if (ROOT/'experiments/RESULTS.md').read_text()!=render(): raise SystemExit('changed tables')
        print('PASS archived results tables')
    else: print(render(),end='')
