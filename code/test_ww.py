#!/usr/bin/env python3
"""Rational cross-checks between two tree organizations, pricing and physical oracles."""
from fractions import Fraction as F
from pathlib import Path
from random import Random
from subprocess import run
import sys
import json
from collections import Counter
import planww
from mixed import solve
from oracle import vertices, lattice

ROOT=Path(__file__).resolve().parents[1]
stats=Counter()
rng=Random(921075)

def compare(exe,items,narrow):
    if not items: return
    args=[exe,'--batch']+(['--narrow'] if narrow else [])
    answer=run(args,input=''.join(x[0] for x in items),text=True,check=True,capture_output=True)
    lines=answer.stdout.splitlines(keepends=True)
    assert len(lines)==3*len(items)
    for i,(raw,ref) in enumerate(items):
        sol=planww.parse_costs(''.join(lines[3*i:3*i+3]))
        assert sol==ref,(raw,sol,ref)
        q,rows=planww.parse(raw)
        assert planww.play(q,rows[:len(sol[0])],sol[1])==(sol[0][-1] if sol[0] else 0)
        stats['narrow' if narrow else 'general']+=1

def example(exe):
    for name in ('ww','rational'):
        s=(ROOT/'examples'/(name+'.in')).read_text()
        ans=(ROOT/'examples'/(name+'.sol')).read_text()
        q,rows=planww.parse(s)
        sol=solve(q,rows)
        assert planww.output(sol)==ans
        for method in ('permissions','vertices','stream'):
            planww.verify(q,rows,sol,method)
            stats['checks']+=1
        if name=='ww':
            compare(exe,[(s,sol)],True)
            compare(exe,[(s,sol)],False)
        for j in range(len(rows)):
            costs=sol[0][:]
            costs[j]+=1
            try: planww.verify(q,rows,(costs,sol[1]))
            except ValueError: stats['tampering_rejected']+=1
            else: raise AssertionError((j,sol))
        for plan in ([0]*len(rows),sol[1][1:],[-q]+sol[1][1:]):
            try: planww.verify(q,rows,(sol[0],plan))
            except ValueError: stats['tampering_rejected']+=1
            else: raise AssertionError((sol,plan))

def rejection(exe):
    good='1 3\n2 2 0 0 0 1\n'
    for args,s in [([],''),([],good+'13\n'),([],good*2),([],good.replace('1 3','1 0')),
         ([],'2 1\n1 1 0 0 0 1\n1 1 1 1 0 1\n'),([],good.replace('0 0 1','-1 0 1')),
         (['--narrow'],good.replace('1 3','1 2')),([],good.replace('1 3','1 1/5')),
         ([],good.replace('0 0 1','0 0 4000000000')),
         (['--narrow','--intervals'],good),(['--intervals'],good.replace('1 3','1 0')),
         (['--error'],good),([],'-1 0\n'),([],'1000001 50\n')]:
        res=run([exe,*args],text=True,input=s,capture_output=True)
        assert res.returncode!=0 and res.stderr,(s,args,res)
        stats['cpp_rejected']+=1
    for s in [good.replace('1 3','0 3'),good+'3',good.replace('1 3','1 0'),
              good.replace('0 0 1','0 0 -1'),'2 1\n1 1 0 0 0 1\n1 1 1 1 0 0']:
        try: planww.parse(s)
        except ValueError: stats['python_rejected']+=1
        else: raise AssertionError(s)

def main(exe,full):
    example(exe)
    rejection(exe)
    batch,narrow=[],[]
    for trial in range(4000 if full else 250):
        small=trial%4==0
        near=trial%2==1
        n=rng.randrange(6 if small else 22)
        q=rng.randint(1,20) if small else rng.randint(1,200000)
        L=rng.randint(1,159); P=rng.randint(1,81)
        z=0
        rows=[]
        raw=f'{n} {q}\n'
        for i in range(n):
            m=rng.randint(0,3 if small else 12)
            H=rng.randrange(q) if near else rng.randrange(4*q+1)
            f=rng.randrange(37*q)
            p=rng.randint(0,30); h=30-p+rng.randrange(6)
            d=rng.randrange(z+m*q+1) if trial%9 else rng.randrange(q*4+1)
            raw+=f'{d} {H} {f} {p} {h} {m}\n'
            z=max(0,min(H,z+m*q-d))
            rows.append((F(d,L),F(H,L),F(f,L*P),F(p,P),F(h,P),m))
        sol=solve(F(q,L),rows)
        expected=([v*L*P for v in sol[0]],[x*L for x in sol[1]])
        assert all(v.denominator==1 for part in expected for v in part)
        if small:
            planww.verify(F(q,L),rows,sol)
            assert vertices(F(q,L),rows)[0]==sol[0]
            assert [x[0] for x in lattice(F(q,L),rows)]==sol[0]
            stats['four_way']+=1
        stats['random_prefixes']+=len(sol[0])
        batch.append((raw,expected))
        if near: narrow.append((raw,expected))
        if len(batch)==100:
            compare(exe,batch,False); compare(exe,narrow,True)
            batch.clear(); narrow.clear()
    compare(exe,batch,False); compare(exe,narrow,True)
    raw='0 3\n'
    compare(exe,[(raw,([],[]))],True)
    print(json.dumps(dict(stats),sort_keys=True))

if __name__=='__main__':
    main(sys.argv[1],'--full' in sys.argv)
