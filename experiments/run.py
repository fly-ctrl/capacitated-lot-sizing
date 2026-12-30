#!/usr/bin/env python3
"""Single-process-at-a-time cross-benchmark. Never edits evidence by default."""
import argparse
import csv
from collections import defaultdict
from datetime import datetime, timezone
import json
from pathlib import Path
import os
import platform
import random
import statistics as st
import subprocess
import time

ROOT = Path(__file__).resolve().parent
CXX = os.environ.get('CXX','c++')
COLUMNS = ('family n seed q C H method seconds before_bytes peak_bytes value '
           'digest terms cells extra switched').split()

def cases(full):
    if not full:
        for fam in ['triangle','compete','flat','unit','pulse','mix','drop','packed','thin','shuttle']:
            yield fam,512
        return
    for fam in ['triangle','compete','flat']:
        for n in [512,2048,8192,32768,65536]:
            yield fam,n
    for fam in ['unit','pulse','mix','drop','packed','thin','shuttle']:
        for n in [8192,65536,262144,1000000]:
            yield fam,n

def methods(fam,n):
    yield from ['rank','direct','plain']
    if fam in ['packed','thin','shuttle']:
        yield 'short'
    if fam in ['unit','pulse','mix','triangle','compete','flat','packed','thin']:
        if fam not in ['packed','thin'] or n<=65536:
            yield 'avl'
        if fam in ['unit','pulse','mix','triangle','compete','flat']:
            yield 'adaptive'
            if n<=8192 or fam in ['unit','pulse','mix']:
                yield 'budget'
        if fam in ['unit','pulse','mix'] or n<=512 or (fam=='flat' and n<=8192):
            yield 'sparse'
        if fam in ['unit','pulse','mix'] or n<=8192:
            yield 'list'
        if fam=='unit' or (fam=='pulse' and n<=65536):
            yield 'dense'

def main():
    p = argparse.ArgumentParser()
    p.add_argument('destination',type=Path)
    p.add_argument('--full',action='store_true')
    p.add_argument('--reps',type=int)
    args = p.parse_args()
    count = args.reps or (5 if args.full else 1)
    if count<1:
        p.error('number of repetitions')
    out = args.destination.resolve()
    out.mkdir(parents=True,exist_ok=True)
    if (out/'runs.csv').exists():
        p.error('choose a fresh destination')
    start = datetime.now(timezone.utc)
    flags = ['-std=c++20','-O3','-DNDEBUG','-Wall','-Wextra','-Werror']
    # No instrumentation from the separate space study.
    from tempfile import TemporaryDirectory
    rnd = random.Random(729013)
    seed = 12289
    totals = defaultdict(list)
    reference = {}
    with TemporaryDirectory() as tmp, (out/'runs.csv').open('w',newline='') as f:
        exe = Path(tmp)/'bench'
        subprocess.run([CXX,*flags,ROOT/'bench.cpp','-o',exe],check=True)
        subprocess.run([exe,'--check'],check=True)
        wr = csv.writer(f)
        wr.writerow(COLUMNS+['trial'])
        tasks = [(fam,n,method) for fam,n in cases(args.full) for method in methods(fam,n)]
        for i in range(count):
            rnd.shuffle(tasks)
            tick = time.monotonic()
            for fam,n,method in tasks:
                line = subprocess.check_output([exe,fam,str(n),str(seed),method],text=True).strip()
                data = line.split(',')
                if len(data)!=len(COLUMNS):
                    raise ValueError(line)
                x = dict(zip(COLUMNS,data))
                ident = x['value'],x['digest']
                if ident!=reference.setdefault((fam,n),ident):
                    raise RuntimeError(f'prefix or plan mismatch {line}')
                totals[(fam,n,method)].append(x)
                wr.writerow(data+[i+1]); f.flush()
            print(f'trial {i+1}/{count} subprocesses {len(tasks)} elapsed {time.monotonic()-tick:.2f}',flush=True)
    with (out/'summary.csv').open('w',newline='') as f:
        wr=csv.writer(f)
        wr.writerow('family n method trials median_sec min_sec max_sec median_MiB max_MiB value terms cells extra switched'.split())
        for k,rows in sorted(totals.items()):
            times = [float(x['seconds']) for x in rows]
            rss = [int(x['peak_bytes'])/2**20 for x in rows]
            wr.writerow([*k,len(rows),f'{st.median(times):.9f}',min(times),max(times),
                         f'{st.median(rss):.4f}',f'{max(rss):.4f}',
                         *(rows[0][c] for c in 'value terms cells extra switched'.split())])
    cpu = platform.machine()
    if platform.system()=='Darwin':
        try:
            cpu = subprocess.check_output(['/usr/sbin/sysctl','-n','machdep.cpu.brand_string'],
                                          text=True,stderr=subprocess.DEVNULL).strip()
        except (OSError,subprocess.CalledProcessError):
            pass
    env = dict(start_utc=start.isoformat(),end_utc=datetime.now(timezone.utc).isoformat(),
               cpu=cpu,platform=platform.platform(),python=platform.python_version(),
               compiler=subprocess.check_output([CXX,'--version'],text=True).splitlines()[0],
               flags=flags,order_seed=729013,input_seed=seed,full=args.full,reps=count,
               cases=len(reference),methods_and_sizes=len(tasks),children=len(tasks)*count,
               seconds_sum=sum(float(x['seconds']) for a in totals.values() for x in a))
    (out/'environment.json').write_text(json.dumps(env,indent=2)+'\n')
    print(json.dumps(env))

if __name__=='__main__':
    main()
