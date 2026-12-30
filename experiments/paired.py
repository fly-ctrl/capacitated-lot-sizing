#!/usr/bin/env python3
"""Predefined multi-seed checks. All measurements use one fresh process per cell."""
import argparse
from collections import defaultdict
import csv
from datetime import datetime, timezone
from io import StringIO
import json
import math
import os
from pathlib import Path
import platform
from random import Random
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
import run
import wwrun

ROOT=Path(__file__).resolve().parent
# These are random-input families. Deterministic constructions such as
# triangle are deliberately excluded from counts of distinct input seeds.
SPECS=[
    ('lot','unbounded',2048,'mixed intervals'),
    ('lot','warehouse',2048,'mixed intervals'),
    ('lot','var',2048,'mixed intervals'),
    ('lot','shelf',2048,'mixed intervals narrow'),
    ('lot','shelf',131072,'mixed narrow'),
    ('lot','near',131072,'mixed narrow'),
    ('lot','tiny',131072,'mixed narrow grid'),
    ('lot','bulk',131072,'mixed narrow grid'),
    ('clock','mix',131072,'plain list direct'),
    ('clock','unit',131072,'plain dense direct'),
    ('clock','pulse',131072,'plain list direct'),
    ('clock','compete',16384,'plain avl direct'),
]
SEEDS=[137+1009*i for i in range(12)]
REPS=3
ORDER=307951
COLUMNS='group family n seed method trial value digest plan terms seconds before_bytes peak_bytes'.split()

def demand(ok,cause):
    if not ok: raise ValueError(cause)

def ordered():
    rng=Random(ORDER)
    cells=[(g,f,n,s,k) for g,f,n,ms in SPECS for s in SEEDS for k in ms.split()]
    for i in range(1,REPS+1):
        rng.shuffle(cells)
        for cell in cells:
            yield (*cell,i)

def summary(path,write=False):
    with (path/'runs.csv').open(newline='') as fp:
        raw=list(csv.DictReader(fp))
    ident,agreement,plans={},{},{}
    times=defaultdict(list)
    memory=defaultdict(list)
    expected=list(ordered())
    demand(len(raw)==len(expected),'paired profile')
    for a,(g,f,n,s,k,i) in zip(raw,expected):
        cell=(g,f,n,s,k)
        family=cell[:4]
        demand([a[c] for c in COLUMNS[:6]]==list(map(str,(*cell,i))),'paired order')
        x=(a['value'],a['digest'])
        demand(agreement.setdefault(family,x)==x,('matched input',family))
        token=(*x,a['plan'],a['terms'])
        demand(ident.setdefault(cell,token)==token,('replica',cell))
        if g=='lot' and k!='intervals':
            demand(plans.setdefault(family,a['plan'])==a['plan'],('plan',family))
        if g=='clock':
            terms=int(a['terms'])
            demand(0<=terms<=2*n and (k=='direct' or terms==0),'terms')
        sec=float(a['seconds'])
        demand(0<sec and math.isfinite(sec) and int(a['peak_bytes'])>=int(a['before_bytes'])>0,cell)
        times[cell].append(sec)
        memory[cell].append(int(a['peak_bytes'])/2**20)
    table=StringIO()
    w=csv.writer(table,lineterminator='\n')
    w.writerow('group family n ref method seeds wins ties median_ratio min_ratio max_ratio median_ms ref_ms median_MiB ref_MiB'.split())
    for g,f,n,ms in SPECS:
        ref,*others=ms.split()
        def sample(d,m):
            return [median(d[g,f,n,s,m]) for s in SEEDS]
        base=sample(times,ref)
        for k in others:
            trial=sample(times,k)
            ratios=[a/b for a,b in zip(trial,base)]
            w.writerow([g,f,n,ref,k,len(ratios),sum(x<1 for x in ratios),sum(x==1 for x in ratios),
                        *[f'{v:.6f}' for v in [median(ratios),min(ratios),max(ratios),
                          1000*median(trial),1000*median(base),
                          median(sample(memory,k)),median(sample(memory,ref))]]])
    if write:
        (path/'summary.csv').write_text(table.getvalue())
    demand((path/'summary.csv').read_text()==table.getvalue(),'paired summary')
    env=json.loads((path/'environment.json').read_text())
    demand((env['seeds'],env['reps'],env['order_seed'],env['children'])==
           (SEEDS,REPS,ORDER,len(expected)),'paired environment')
    return ident

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--verify',action='store_true')
    args=parser.parse_args()
    dest=args.destination.resolve()
    if args.verify:
        print('PASS method/input pairs',len(summary(dest)))
        return
    dest.mkdir(parents=True,exist_ok=True)
    if any(dest.iterdir()): parser.error("choose a fresh directory")
    start=datetime.now(timezone.utc)
    cxx=os.environ.get('CXX','c++')
    flags=['-std=c++20','-O3','-DNDEBUG','-Wall','-Wextra','-Werror']
    with TemporaryDirectory() as tmp, (dest/'runs.csv').open('w',newline='') as fp:
        w=csv.writer(fp)
        w.writerow(COLUMNS)
        cmd={}
        for g,src in [('lot','wwbench.cpp'),('clock','bench.cpp')]:
            cmd[g]=Path(tmp)/g
            subprocess.run([cxx,*flags,ROOT/src,'-o',cmd[g]],check=True)
            subprocess.run([cmd[g],'--check'],check=True)
        children=0
        for g,f,n,s,k,i in ordered():
            line=subprocess.check_output([cmd[g],f,str(n),str(s),k],text=True).strip()
            row=dict(zip(wwrun.COLUMNS if g=='lot' else run.COLUMNS,line.split(','),strict=True))
            demand([row[key] for key in ('family','n','seed','method')]==[f,str(n),str(s),k],line)
            w.writerow([g,f,n,s,k,i,*[row.get(key,'') for key in COLUMNS[6:]]])
            children+=1
    data=dict(start_utc=start.isoformat(),end_utc=datetime.now(timezone.utc).isoformat(),
              seeds=SEEDS,reps=REPS,order_seed=ORDER,flags=flags,children=children,
              compiler=subprocess.check_output([cxx,'--version'],text=True).splitlines()[0],
              platform=platform.platform(),python=platform.python_version())
    (dest/'environment.json').write_text(json.dumps(data,indent=2)+'\n')
    print('PASS method/input pairs',len(summary(dest,True)), 'children',children)

if __name__=='__main__': main()
