#!/usr/bin/env python3
"""Check high-range C++ arithmetic by an independent small physical stock table.

Write all demands and the batch size in units A, with integer fee and unit
prices. A real optimum exists on that grid: fix permissions, then take
minimum stocks backwards, which never increases a WW cost. Inventory caps
need not be grid multiples. In a period whose demand is at least the previous
stock ceiling, add L*q to demand and L to the batch limit. Every feasible
production then increases by L*q (the inverse remains nonnegative).
So each such transformation adds exactly L*(q*p+f) to any later empty bill.
There is no DP over a large machine capacity or mandatory multiplicity.
"""
import argparse
from collections import Counter
from itertools import islice
import json
from random import Random
import subprocess

MAX=10**9
TOTAL=10**15

def grid(q,rows,unit):
    v={0:0}
    bills=[]
    for d,cap,f,p,h,m in rows:
        nxt={}
        for s in range(cap//unit+1):
            opts=[]
            for a,bill in v.items():
                u=d+s-a
                if 0<=u<=m*q:
                    opts.append(bill+(u*p+s*h)*unit+((u+q-1)//q)*f)
            if opts:
                nxt[s]=min(opts)
        if not nxt: break
        bills.append(nxt[0])
        v=nxt
    return bills

def generate(rng,num,counts):
    for k in range(num):
        q=rng.choice([1,2,3,5,7,9])
        unit=rng.choice([1,MAX//q,max(1,10**6//q),rng.randint(1,MAX//q)])
        Q=unit*q
        n=rng.randint(4,18)
        # Period-dependent WW prices, including equality and total tilt 10^9.
        split=sorted([rng.randrange(MAX+1) for _ in range(n-2)])
        marks=[0]+split+[MAX]
        slopes=[b-a for a,b in zip(marks,marks[1:])]
        if k%5==0: slopes=[0]*(n-1)
        elif k%5==1: slopes=[0]*(n-1); slopes[k%(n-1)]=MAX
        p=rng.choice([0,MAX,MAX-1,rng.randrange(MAX+1)])
        base=[]
        for i in range(n):
            m=rng.choice([0,1,2,3,5]) if i else 5
            d=rng.choice([0,m*q,max(0,m*q-1),rng.randrange(m*q+1)])
            if i==n-1 and k%7==0: d=m*q+5*q
            if i==0 and k%3==0: d=0
            H=rng.choice([0,Q-1,rng.randrange(Q)]) if k%2 else rng.choice(
                [Q,Q+1,3*Q+unit-1,4*Q-1,0,rng.randrange(4*Q+1)])
            f=rng.choice([0,1,MAX-1,MAX,rng.randrange(MAX+1)])
            h=rng.choice([0,MAX])
            if i<n-1:
                bound=slopes[i]
                h=bound if k%3 else rng.randint(max(0,bound-p),min(MAX,MAX+bound-p))
            base.append((d,H,f,p,h,m))
            if i<n-1: p=p+h-slopes[i]
        small=grid(q,base,unit)
        left=TOTAL//Q-sum(r[5] for r in base)
        assert left>=0
        Hprev=0
        extra=0
        bills=[]
        rows=[]
        for i,(d,H,f,p,h,m) in enumerate(base):
            L=0
            if d*unit>=Hprev:
                room=min(MAX-m,left)
                L=rng.choice([0,room,rng.randint(0,room)]) if i else room
            left-=L
            rows.append((d*unit+L*Q,H,f,p,h,m+L))
            extra+=L*(Q*p+f)
            if i<len(small): bills.append(small[i]+extra)
            Hprev=H
            counts['shifted_periods']+=int(L>0)
            counts['off_grid_caps']+=int(H%unit!=0)
            counts['max_count_rows']+=int(m+L==MAX)
        assert all(0<=r[0]<=TOTAL for r in rows)
        counts['instances']+=1
        counts['prefixes']+=len(bills)
        counts['truncated']+=int(len(bills)<n)
        counts['over_int64']+=int(any(v>2**63-1 for v in bills))
        counts['exact_total_cap']+=int(left==0 and TOTAL%Q==0)
        counts['max_bill']=max(counts['max_bill'],max(bills,default=0))
        yield Q,rows,bills

def check(binary,mode,items,counts):
    while True:
        cases=list(islice(items,128))
        if not cases: return
        payload=''.join(f'{len(rows)} {q}\n'+''.join(' '.join(map(str,r))+'\n' for r in rows)
                        for q,rows,bills in cases)
        cmd=[binary,'--batch']+(['--'+mode] if mode!='mixed' else [])
        proc=subprocess.run(cmd,input=payload,text=True,stdout=subprocess.PIPE,check=True)
        lines=proc.stdout.splitlines()
        assert len(lines)==3*len(cases)
        for i,(q,rows,bills) in enumerate(cases):
            k=int(lines[3*i])
            values=list(map(int,lines[3*i+1].split()))
            plan=list(map(int,lines[3*i+2].split()))
            assert k==len(plan)==len(bills) and values==bills,(mode,q,rows,bills,values)
            s=total=0
            for u,(d,H,f,p,h,m) in zip(plan,rows):
                s+=u-d
                assert 0<=s<=H and 0<=u<=m*q
                total+=p*u+h*s+f*((u+q-1)//q)
            assert s==0 and total==(bills[-1] if bills else 0)
            counts[mode]+=1

if __name__=='__main__':
    if not __debug__: raise SystemExit('keep Python assertions enabled')
    ap=argparse.ArgumentParser()
    ap.add_argument('binary')
    ap.add_argument('--full',action='store_true')
    a=ap.parse_args()
    counts=Counter()
    cases=list(generate(Random(314159265),8192 if a.full else 192,counts))
    check(a.binary,'mixed',iter(cases),counts)
    check(a.binary,'narrow',((q,r,b) for q,r,b in cases if all(x[1]<q for x in r)),counts)
    check(a.binary,'intervals',iter(cases),counts)
    assert counts['max_count_rows']>0 and counts['over_int64']>0 and counts['exact_total_cap']>0
    print(json.dumps(dict(counts),sort_keys=True))
