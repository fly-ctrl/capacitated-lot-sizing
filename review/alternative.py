"""Independent comparisons for two conditional extensions of the stock model.

The extensions are defined in paper/comparison.tex and review/ORIGINS.md. They are hypotheses to
test mathematical inclusion, not reproductions of any other author's code.
Standard library plus the read-only candidate modules. No external calls.
"""
from pathlib import Path
from fractions import Fraction as F
import json, sys, random
from collections import Counter
BASE=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(BASE/'independent/mixed'),str(BASE/'code')]
import mixed, oracle, intervals

def grid(q,rows,extension):
    K=1+sum(f+q*p+i*q*h for i,(_,_,f,p,h,_) in enumerate(rows,1))
    old={(0,False):0}
    frontier=[]
    for D,H,f,p,h,m in rows:
        assert m==1
        new={}
        for (s,used),value in old.items():
            for a in range(q+1):
                for z in range(max(0,D-s-a),D+H-s-a+1):
                    if extension=='capped' and (a>0)+2*a+(z>0)+z>1+2*q:
                        continue
                    if extension=='off' and z: continue
                    t=s+a+z-D
                    assert 0<=t<=H
                    flag=used or z>0
                    cost=value+f*(a>0)+p*a+h*t+K*(z if extension=='unit' else (z>0))
                    if (t,flag) not in new or new[t,flag]>cost:
                        new[t,flag]=cost
        if not new: break
        frontier.append([new.get((0,False)),new.get((0,True))])
        old=new
    return frontier
def main():
    if not __debug__: raise RuntimeError('Keep assertions enabled')
    # The whole-lot postponement inequality can fail even with strict WW.
    example=[(0,1,1,1,1,1),(1,0,3,1,1,1)]
    assert oracle.plan_cost(1,example,[1,0])==3
    assert oracle.plan_cost(1,example,[0,1])==4
    for solver in (mixed,intervals):
        costs,plan=solver.solve(1,example)
        assert costs==[0,3] and list(plan)==[1,0]
    assert oracle.vertices(1,example)==([0,3],3)
    # Even a huge uniform unit price cannot rule out a tiny outsourced lot.
    rates=[1,100,10**6,10**30,10**120]
    for K in rates:
        D=F(1,2*K)
        assert K*D==F(1,2)<1
        assert oracle.vertices(1,[(D,0,1,0,0,1)])==([1],1)
    rng=random.Random(20261230)
    counts=Counter()
    for j in range(6000):
        n=rng.randrange(1,9)
        q=rng.randrange(1,6)
        rows=[]
        for i in range(n):
            p=rng.randrange(5)
            cap=rng.randrange(8)
            D=rng.randrange(q+1+int(j%3==2))
            rows.append((D,cap,rng.randrange(10),p,4-p+rng.randrange(2),1))
        target=[v for v,_ in grid(q,rows,'off')]
        assert oracle.vertices(q,rows)[0]==target
        for solver in (mixed,intervals):
            values,plan=solver.solve(q,rows)
            assert values==target and len(plan)==len(target)
            assert oracle.plan_cost(q,rows[:len(plan)],plan)==(target[-1] if target else 0)
        counts['inputs']+=1
        counts['feasible_prefixes']+=len(target)
        if len(target)<n: counts['infeasible_inputs']+=1
        for k in ['capped','fixed','unit']:
            vals=grid(q,rows,k)
            assert len(vals)>=len(target)
            for (a,b),u in zip(vals,target):
                assert a==u and (b is None or a<b)
                counts[k+'_prefix_checks']+=1
                counts[k+'_alternative_available']+=int(b is not None)
            if len(target)<n:
                counts[k+'_rescues']+=int(len(vals)>len(target))
                if len(vals)>len(target): assert vals[len(target)][0] is None
    print(json.dumps({'counts':dict(counts),'uniform_rates':len(rates),
                      'WW_postponement':[3,4],'seed':20261230},indent=2,sort_keys=True))
if __name__=='__main__': main()
