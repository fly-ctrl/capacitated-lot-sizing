"""Reproduce the simultaneous strictly-positive restrictions in the weak hardness example.
Use small instances only. Independence comes from enumerating all original stock cells.
"""
from itertools import combinations_with_replacement
import argparse
import json

def construct(weights, target, ratio=4096):
    assert weights and min(weights)>0 and 0<target<=sum(weights) and ratio>1
    A=max(len(weights),max(weights))
    capacities=[A]+sorted(weights,reverse=True)
    Q=A+target
    N=len(capacities)
    penalty=(N+1)*Q
    F=A*(penalty+1)
    C=ratio*F
    rows=[(1 if i<N-1 else Q+1-N,a,C-F//a) for i,a in enumerate(capacities)]
    return rows,F,(C+1)*Q+penalty

def optimize(rows,F):
    # q=1. The time-expanded integer DP is exact also for real production
    # by backward minimization of stock for a fixed number of paid batches.
    Q=sum(d for d,_,_ in rows)
    v=[0]
    for d,a,fee in rows:
        w=[None]*(min(Q,len(v)-1+a-d)+1)
        for b,c in enumerate(v):
            for u in range(a+1):
                z=b+u-d
                if 0<=z<len(w):
                    bill=c+z+u+u*fee+F*(u!=0)
                    w[z]=bill if w[z] is None else min(w[z],bill)
        assert all(x is not None for x in w)
        v=w
    return v[0]

def check(full):
    yes=no=0
    for n in range(1,7 if full else 5):
        for a in combinations_with_replacement(range(1,8 if full else 5),n):
            sums={0}
            for x in a:
                sums|={y+x for y in sums}
            for d in range(1,sum(a)+1):
                rows,F,T=construct(a,d)
                assert all(v>0 for row in rows for v in row)
                assert all(x[1]>=y[1] and x[2]>=y[2] for x,y in zip(rows,rows[1:]))
                assert all(4095*F<=v for _,_,v in rows)
                assert (optimize(rows,F)<=T)==(d in sums)
                if d in sums: yes+=1
                else: no+=1
    return {'ok':True,'yes':yes,'no':no,'instances':yes+no,
            'max_surcharge_fraction':'1/4095'}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--full',action='store_true')
    print(json.dumps(check(parser.parse_args().full)))
