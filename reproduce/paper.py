#!/usr/bin/env python3
"""Build the article in a fresh directory. No network or previous TeX output."""
import argparse
from pathlib import Path
import csv
import os
import re
import shutil
from subprocess import run, PIPE, STDOUT
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
P=ROOT/'paper'
STEM='lot-sizing'
FIGS=['update','pieces','boxes']

def table():
    with (ROOT/'evidence/ww/summary.csv').open(newline='') as fp:
        records={(r['family'],r['method']):r for r in csv.DictReader(fp) if r['n']=='1000000'}
    lines=[]
    for f in 'tiny buffer shelf fan prices warehouse unbounded stack var bulk'.split():
        def pair(k):
            r=records[(f,k)]
            if r['trials']!='5': raise ValueError(f)
            return f"{float(r['median_sec']):.5f} & {float(r['median_MiB']):.2f}"
        rivals=[k for k in ('grid','narrow','short') if (f,k) in records]
        for num,k in enumerate(rivals or ['']):
            head=f+' & '+pair('mixed') if num==0 else ' & & '
            other=k+' & '+pair(k) if k else '-- & -- & --'
            lines.append(head+' & '+other+r'\\')
    lines[-1]=lines[-1][:-2]
    return '\n'.join(lines)+'\n'

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('destination',type=Path)
    ap.add_argument('--regenerate',action='store_true',help='redraw ReportLab assets and compare them')
    ap.add_argument('--logs',type=Path,help='save final log and console output for inspection')
    ap.add_argument('--draft',action='store_true',help='print typesetting warnings during development')
    args=ap.parse_args()
    dest=args.destination.resolve()
    dest.mkdir(exist_ok=True,parents=True)
    if args.logs: args.logs.mkdir(exist_ok=True,parents=True)
    env=os.environ.copy()
    env['SOURCE_DATE_EPOCH']='1798588800'
    env['FORCE_SOURCE_DATE']='1'
    env['TZ']='UTC'
    with TemporaryDirectory(prefix='ww-paper-') as folder:
        tmp=Path(folder)
        for p in P.glob('*.tex'): shutil.copy(p,tmp/p.name)
        if (tmp/'measurements.tex').read_text()!=table():
            raise ValueError('measurements.tex differs from the archived WW summary')
        (tmp/'assets').mkdir()
        if args.regenerate:
            run([sys.executable,'-B',str(P/'figures.py'),str(tmp/'assets')],env=env,check=True)
        for k in FIGS:
            asset=P/'assets'/(k+'.pdf')
            if args.regenerate:
                if (tmp/'assets'/asset.name).read_bytes()!=asset.read_bytes():
                    raise ValueError(k+' differs from archived ReportLab 4.4.10 asset')
            else:
                shutil.copy(asset,tmp/'assets'/asset.name)
        for var in ('TEXMFVAR','TEXMFCONFIG','TEXMFHOME'):
            place=tmp/var.lower()
            place.mkdir()
            env[var]=str(place)
        for i in range(3):
            r=run(['pdflatex','-interaction=nonstopmode','-file-line-error','-no-shell-escape',
                 '-recorder','-halt-on-error',STEM+'.tex'],cwd=tmp,env=env,text=True,errors='replace',stdout=PIPE,stderr=STDOUT)
            log=tmp/(STEM+'.log')
            if args.logs:
                (args.logs/'console.txt').write_text(r.stdout)
                if log.exists(): shutil.copy(log,args.logs/log.name)
            if r.returncode:
                print(r.stdout[-1600:],file=sys.stderr)
                r.check_returncode()
        recording=(tmp/(STEM+'.fls')).read_text(errors='replace')
        required={p.name for p in tmp.glob('*.tex')} | {'assets/'+g+'.pdf' for g in FIGS}
        seen={line[6:].removeprefix('./') for line in recording.splitlines() if line.startswith('INPUT ')}
        if required - seen: raise ValueError('missing article inputs '+repr(sorted(required-seen)))
        if args.logs: (args.logs/'inputs.txt').write_text('\n'.join(sorted(required))+'\n')
        s=log.read_text(errors='replace')
        issues=re.findall(r'^.*(?:Overfull|Warning:|Missing character|undefined references|Rerun to get).*$',
                          s,flags=re.M)
        if issues:
            print('\n'.join(issues))
            if not args.draft: raise ValueError('review article typesetting')
        path=tmp/(STEM+'.pdf')
        shutil.copyfile(path,dest/path.name)
        print(re.search(r'Output written on [^\n]+',s).group())
        print('PASS',dest/path.name)
if __name__=='__main__': main()
