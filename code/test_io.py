#!/usr/bin/env python3
"""End-to-end CLI and standalone proof checker qualification."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
from subprocess import run
import json
import sys
import checklots
import exact
import lots
import proofcheck
import prefixcheck

if not __debug__:
    raise RuntimeError('assertions required')
ROOT = Path(__file__).resolve().parents[1]
rng = Random(81307537)
counts = Counter()


def oracle(mode,q,start,events):
    histories = [(start,0,[])]
    out = []
    for a,b,w in events:
        nxt=[]
        for state,val,plan in histories:
            for bit in (0,1):
                counts['histories'] += 1
                if mode=='stock':
                    new = min(a,state+b)-q*bit
                    if new<0:
                        continue
                else:
                    new = (a if state is None else max(state,a))+q*bit
                    if new>b:
                        continue
                nxt.append((new,val+w*bit,plan+[bit]))
        if not nxt:
            break
        histories=nxt
        out.append(max(v for u,v,s in histories))
    return out,histories


def unordered(q,events):
    best = 0
    # Recursively considers all orders and all stopping points. For a
    # fixed order earliest starts are enough for feasibility.
    def visit(rem,end,total):
        nonlocal best
        counts['physical_orders'] += 1
        best=max(best,total)
        for i,(r,d,w) in enumerate(rem):
            new=(r if end is None else max(r,end))+q
            if new<=d:
                visit(rem[:i]+rem[i+1:],new,total+w)
    visit(events,None,0)
    return best


def draw(rational):
    def small(a,b):
        x=rng.randint(a,b)
        return F(x,rng.randrange(1,9)) if rational else x
    mode=rng.choice(['stock','jobs','clock'])
    n=rng.randrange(10)
    q=small(1,8)
    x=small(0,24) if mode=='stock' else None
    r=small(-10,0)
    d=r
    events=[]
    for i in range(n):
        if mode=='stock':
            a=small(0,30)
            b=small(-8,15)
        else:
            r+=small(0,5)
            d=max(r,d)+small(0,6) if mode=='jobs' else r+small(-1,17)
            a,b=r,d
        events.append((a,b,small(-3,16)))
    return mode,q,x,events


def text_of(mode,q,x,events):
    return f'{mode} {len(events)} {q}'+('' if x is None else f' {x}')+'\n'+''.join(
        f'{a} {b} {w}\n' for a,b,w in events)


def qualifies(data,raw,rational):
    mode,q,x,events=data
    best,history=oracle(*data)
    counts[mode] += 1
    counts['actual_prefixes'] += len(best)
    counts['infeasible_horizons'] += len(best)<len(events)
    counts['rational_inputs'] += int(rational)
    val=best[-1] if best else 0
    dp=exact.solve(raw)
    proof=dp.output()
    assert dp.values==best
    assert prefixcheck.clock_values(raw)==best
    counts['independent_prefix_checks']+=1
    k,V,m=proofcheck.verify(raw,proof)
    assert k==len(best) and val==V and m<=2*k
    if mode=='jobs' and len(events)<=7:
        assert unordered(q,events)==val
        counts['any_order_checks'] += 1
    if mode!='stock' and k:
        r,d,_=events[k-1]
        for end in {r,d,(r+d)*F(1,2), *(state for state,_,_ in history)}:
            ev=max(z for st,z,_ in history if st<=end)
            bits,times=dp.plan(end)
            assert dp.at(end)==ev
            assert any(bits==s and ev==z and u<=end for u,z,s in history)
            e=None
            for j,t in enumerate(times):
                if t is not None:
                    a,b,_=events[j]
                    assert a<=t and t+q<=b and (e is None or e<=t)
                    e=t+q
            counts['endpoint_checks']+=1
    return best


def batch(exe,cases):
    joined=''.join(x for x,_ in cases)
    for mode in ([],['--direct']):
        out=run([exe,'--batch',*mode],input=joined,text=True,capture_output=True,check=True)
        lines=iter(out.stdout.splitlines())
        for text,ref in cases:
            head=next(lines)
            k,_,m=map(int,head.split())
            response=[next(lines) for _ in range(2+m)]
            assert k==len(ref) and list(map(int,response[0].split()))==ref and m<=2*k
            proofcheck.verify(text,'\n'.join([head,*response]))
            counts['cpp_proofs']+=1
        assert next(lines,None) is None


def bad_cases(exe,short):
    tests = ['','stock 1 2 0\n1 2','jobs 1 1\n1 0 1\n',
             'clock 2 1\n1 2 3\n0 1 2','jobs 2 1\n0 4 1\n1 2 3',
             'stock 1 2 3\n-1 5 3','clock 2 0','stock 0 1 -1',
             'jobs 0 1 3','clock 1 1\n0 1 1000000000001',
             'jobs 2000001 1','clock 1 1\n0 1 1 extra']
    for data in tests:
        assert run([exe],input=data,text=True,capture_output=True).returncode==1
        counts['rejections']+=1
    for data in ['clock 1 3 3 0 3 7','lots 1 5 3 0 4 7','lots 1 3 2 0 2 -1',
                 'clock 2 6 2\n0 30 7\n1 50 1']:
        assert run([short],input=data,text=True,capture_output=True).returncode==1
        counts['rejections']+=1
    proof='clock 2 2\n0 2 5\n0 2 6'
    for bad in ['2 6 1\n5 6\n0 1\n0 1 5',
                '2 5 1\n5 5\n1 0\n0 1 6',
                '2 6 1\n5 6\n0 1\n1 1 6',
                '2 6 2\n5 6\n0 1\n0 1 7\n0 1 -1',
                '2 11 1\n5 11\n1 1\n0 1 6']:
        try:
            proofcheck.verify(proof,bad)
            raise AssertionError('forged proof accepted')
        except ValueError:
            counts['rejections']+=1
    sample = (ROOT/'examples'/'lots.in').read_text()
    reply=json.loads((ROOT/'examples'/'lots.json').read_text())
    for key in ['production','cover','setup','k']:
        bad=dict(reply); bad[key]=[] if key!='k' else 0
        try:
            checklots.verify(sample,json.dumps(bad))
            raise AssertionError('forged lot proof accepted')
        except ValueError:
            counts['rejections']+=1


def main(exe,short,full):
    bad_cases(exe,short)
    items=[]
    big=10**12
    for ins in [('stock',big,big,[(big,big,big),(0,big,big),(big,-1,2)]),
                ('clock',big,None,[(-big,big,big),(-big,big,big),(big,big,big)]),
                ('clock',1,None,[(0,500,2),(0,500,3),(0,0,10)]),
                ('jobs',2,None,[(0,2,2),(1,3,3),(2,4,2)]),
                ('stock',1,1,[(1,0,1),(1,-1,1)])]:
        raw=text_of(*ins); items.append((raw,qualifies(ins,raw,False)))
    for frac in [False,True]:
        for i in range((4000 if full else 400)//(2 if frac else 1)):
            ins=draw(frac)
            raw=text_of(*ins); ref=qualifies(ins,raw,frac)
            if not frac: items.append((raw,ref))
    batch(exe,items)
    for name in ['signed','lots']:
        raw=(ROOT/'examples'/(name+'.in')).read_text()
        if name=='signed':
            actual=run([exe],input=raw,capture_output=True,text=True,check=True).stdout
            python_example=(ROOT/'examples'/'signed.sol').read_text()
            assert exact.solve(raw).output()==python_example
            assert actual.split()==(ROOT/'examples'/'signed-cpp.sol').read_text().split()
            for out in [actual,python_example]:
                proofcheck.verify(raw,out)
            assert actual.splitlines()[1].split()==python_example.splitlines()[1].split()
            assert actual.splitlines()[2].split()==python_example.splitlines()[2].split()
        else:
            actual=lots.render(lots.produce(*lots.parse(raw)))
            assert actual==(ROOT/'examples'/'lots.json').read_text()
            checklots.verify(raw,actual)
    print(json.dumps(dict(sorted(counts.items())),indent=2))


if __name__=='__main__':
    main(sys.argv[1],sys.argv[2],'--full' in sys.argv)
