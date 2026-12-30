#!/usr/bin/env python3
"""Independent endpoint checks for the paper's examples and width reduction."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random
from subprocess import check_output
import sys
import planww
from mixed import Stream
import proofcheck

ROOT=Path(__file__).resolve().parents[1]
counts=Counter()

def check_mixed():
    q,rows=planww.parse((ROOT/'examples/figure.in').read_text())
    stream=Stream(q)
    values=[]
    for row in rows:
        values.append(stream.add(*row))
    assert values==[0,0,F(11,2)] and stream.trace[-1][1]==F(5,2)
    assert stream.recover()==[1,0,4]
    assert values[0]==planww.play(q,rows[:1],[0]) and rows[0][0]==0
    stream.close()
    for method in ['vertices','intervals','permissions','stream']:
        planww.verify(q,rows,(values,[1,0,4]),method)
        counts['figure_oracles']+=1
    # In this family the only atom is at zero. At equality, the entire
    # mass plateau up to the old stock limit remains affordable.
    for gap in [F(1,2),F(3),F(4),F(9,2),F(8)]:
        for cap in [F(0),F(1),F(3),F(4)]:
            rows=[(0,gap,1,0,0,3),(0,8,cap,0,0,1)]
            dp=Stream(q)
            for row in rows: dp.add(*row)
            expected=F(0) if not cap else gap
            assert dp.trace[-1][1]==expected,(gap,cap,dp.trace)
            dp.close()
            counts['plateau_conventions']+=1
    # Independent prefix optima cannot generally come from one prefix-closed plan.
    q,rows=planww.parse("2 1\n0 1 2 0 0 1\n1 0 7 0 0 1")
    planww.verify(q,rows,([0,2],[1,0]))
    assert rows[0][0]==0 and planww.play(q,rows[:1],[0])==0
    # DLS has no partial production. Both versions can end empty.
    rows=[(F(1,2),F(1),1,0,4,1),(F(1,2),F(1),1,0,0,1)]
    assert planww.play(q,rows,[1,0])==3
    planww.verify(q,rows,([F(1),F(2)],[F(1,2)]*2),'vertices')
    # Outside WW the least predecessor is suboptimal even with one opening.
    rows=[(0,F(1,2),0,0,0,1),(1,0,0,2,0,1)]
    assert planww.play(q,rows,[F(1,2)]*2)==1 and planww.play(q,rows,[0,1])==2
    counts['model_distinctions']+=3

def call(z,beta,gap):
    # z/2 is the coordinate before scaling. Scale so even all middle gaps are integers.
    d=len(z)
    scale=4*beta
    alpha=2*(4*d+4)*scale
    eta=alpha//8
    q=alpha+gap
    C=beta*q+alpha
    x=[u*scale for u in z]
    y=[(4*j-1)*scale for j in range(1,d+1)]
    assert eta%beta==0 and beta==(C-1)//q
    r=[]; w=[]; bits=[]
    for i,a in enumerate(x):
        r.extend((i*q+a,i*q+a+eta,(i+1)*q-eta))
        w.extend([i+1]*3)
        bits.extend([0,1,0])
    for j in reversed(range(1,beta)):
        r.append(d*q-j*eta//beta); w.append(d); bits.append(1)
    for j,b in enumerate(y):
        r.extend(((d+j)*q,(d+j+1)*q+b-alpha))
        w.extend([d-j]*2)
        bits.extend([1,0])
    n=len(r)
    assert 5*d+beta-1==n and all(u<v for u,v in zip(r,r[1:]))
    def score(pattern):
        finish=reward=0
        for t,v,b in zip(r,w,pattern):
            assert b in (0,1)
            finish=max(finish,t)+q*b
            assert finish<=t+C
            reward+=b*v
        return reward
    baseline=score(bits)
    for t in set(x+y+[0,alpha//2]):
        marks=[0]*(n+1)
        for i in range(d):
            marks[3*i]=int(x[i]<=t)
            marks[3*i+2]=1
            end=n-2*(d-1-i)
            marks[end-1]=1
            marks[end]=int(y[i]<t)
        raised=[b+v-u for b,v,u in zip(bits,marks,marks[1:])]
        gain=sum(u<=t for u in x)-sum(v<t for v in y)
        assert score(raised)==baseline+gain
        counts['marked_witnesses']+=1
    # By reward, retain earliest completion. Skipping imposes no deadline
    # on a previous job under agreeable windows.
    best={0:0}
    prefix=[]
    for t,v in zip(r,w):
        nxt=best.copy()
        for a,e in best.items():
            end=max(t,e)+q
            if end<=t+C:
                nxt[a+v]=min(nxt.get(a+v,t+C+1),end)
        best=nxt
        prefix.append(max(best))
    aligned=all(u>v for u,v in zip(sorted(x),y))
    assert (prefix[-1]==baseline)==aligned
    counts['instances']+=1
    counts['divisible_width']+=not gap
    counts['prefixes']+=n
    return (f'jobs {n} {q}\n'+''.join(f'{t} {t+C} {v}\n' for t,v in zip(r,w)),prefix,aligned)

def run(exe,full):
    check_mixed()
    rng=Random(754781)
    cases=[]
    def pair(z,b,gap):
        d=len(z)
        a=call(z,b,gap); c=call([4*d+4-v for v in z],b,gap)
        accepted=all(4*j-1<u<4*j+1 for j,u in enumerate(sorted(z),1))
        assert (a[-1] and c[-1])==accepted
        counts['paired_inside']+=accepted
        counts['paired_outside']+=not accepted
        cases.extend((a,c))
    for d in range(1,3):
        for z in product(range(4*d+5),repeat=d):
            for b in ([1,2,6] if full else [1]):
                for g in [0,1,500000]:
                    pair(z,b,g)
    for trial in range(512 if full else 32):
        d=rng.randint(3,10)
        z=[rng.randint(0,4*d+4) for _ in range(d)] if trial%3 else list(range(4,4*d+1,4))
        rng.shuffle(z)
        pair(z,rng.randint(1,10),rng.choice([0,1,100000]))
    for flags in ([],['--direct']):
        lines=iter(check_output([exe,'--batch',*flags],text=True,input=''.join(a for a,b,c in cases)).splitlines())
        for raw,values,_ in cases:
            h=next(lines)
            k,opt,m=map(int,h.split())
            assert len(values)==k and values[-1]==opt
            answer=[h]+[next(lines) for _ in range(m+2)]
            assert list(map(int,answer[1].split()))==values
            proofcheck.verify(raw,'\n'.join(answer)+'\n')
            counts['certificates']+=1
        assert next(lines,None) is None
    print(json.dumps(counts,sort_keys=True,indent=2))
if __name__=='__main__':
    if not __debug__: raise RuntimeError("assertions must be enabled")
    run(sys.argv[1],'--full' in sys.argv[2:])
