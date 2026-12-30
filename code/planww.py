#!/usr/bin/env python3
"""Solve a WW instance on exact rationals or check a proposed solution.

With no positional files, solve stdin. With INPUT OUTPUT, verify the three
lines of the C++ or Python answer. By default the small-instance verifier
uses enumeration of batch permissions, allowing arbitrary rationals.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'independent'/'mixed'))


def require(test, message):
    if not test:
        raise ValueError(message)


def parse(s):
    a=s.split()
    require(len(a)>=2,'expected n q')
    n,q=int(a[0]),F(a[1])
    require(q>0 and n>=0 and len(a)==6*n+2,'expected n periods and positive batch size')
    rows=[]
    rate=None
    for k in range(2,len(a),6):
        d,H,f,p,h=map(F,a[k:k+5])
        m=int(a[k+5])
        require(min(d,H,f,m)>=0,'negative quantity or batch fee')
        require(rate is None or rate>=p,'speculative unit costs')
        rows.append((d,H,f,p,h,m))
        rate=p+h
    return q,rows


def output(sol):
    prefixes,plan=sol
    return str(len(prefixes))+'\n'+' '.join(map(str,prefixes))+'\n'+' '.join(map(str,plan))+'\n'


def parse_costs(text):
    lines=text.splitlines()
    require(len(lines)==3,'expected three lines')
    k=int(lines[0])
    prefixes,plan=(list(map(F,t.split())) for t in lines[1:])
    require(k==len(prefixes)==len(plan),'output lengths')
    return prefixes,plan


def play(q,rows,plan):
    require(len(rows)==len(plan),'wrong horizon')
    amount=stock=0
    for i,((d,H,f,p,h,m),u) in enumerate(zip(rows,plan)):
        require(0<=u<=m*q,'capacity at '+str(i))
        stock+=u-d
        require(0<=stock<=H,'negative or excessive stock at '+str(i))
        amount+=p*u+f*(-((-u)//q))+h*stock
    require(stock==0,'ending inventory')
    return amount


def enumerate_opt(q,rows):
    # For each permission vector, the minimum feasible stock trajectory
    # follows by backward induction from zero. Smaller stocks cost weakly
    # less after telescoping by the WW condition. This uses no cutoffs.
    best=None
    for permissions in product(*(range(r[5]+1) for r in rows)):
        stock=bill=0
        for i in range(len(rows)-1,-1,-1):
            d,H,f,p,h,m=rows[i]
            if stock>H: break
            before=max(0,d+stock-permissions[i]*q)
            bill+=permissions[i]*f+p*(d+stock-before)+h*stock
            stock=before
        else:
            if stock==0 and (best is None or bill<best):
                best=bill
    return best


def verify(q,rows,sol,method='permissions',limit=2000000):
    costs,plan=sol
    k=len(plan)
    require(k==len(costs) and k<=len(rows),'length')
    require(play(q,rows[:k],plan)==(costs[-1] if k else 0),'bill')
    z=0
    for i,(d,H,f,p,h,m) in enumerate(rows):
        z=min(H,z+q*m-d)
        if z<0:
            require(i==k,'first infeasible prefix')
            break
    else:
        require(k==len(rows),'premature end')
    if method=='permissions':
        size=1
        work=0
        for i in range(k):
            size*=rows[i][5]+1
            work+=(i+1)*size
            require(work<=limit,'permission limit exceeded, use --method stream for large inputs')
            require(enumerate_opt(q,rows[:i+1])==costs[i],'prefix '+str(i))
    elif method=='intervals':
        from intervals import solve
        require(len(rows)**2<=limit,'interval-pair limit exceeded')
        require(solve(q, rows)[0]==costs,'independent interval optimum')
    elif method=='stream':
        from mixed import solve
        require(solve(q,rows)[0]==costs,'recomputed optimum')
    elif method=='vertices':
        # Keep this cross-check small. The vertex oracle expands a coordinate set.
        weight=(2*sum(r[5] for r in rows)+1)*(2*len(rows)+2)
        require(weight*weight*len(rows)<=limit,'vertex-pair limit exceeded')
        from oracle import vertices
        require(vertices(q,rows)[0]==costs,'vertex oracle')
    else:
        raise ValueError(method)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('files',type=Path,nargs='*')
    ap.add_argument('--method',choices=['permissions','stream','vertices','intervals'],default='permissions')
    ap.add_argument('--limit',type=int,default=2000000)
    args=ap.parse_args()
    if not args.files:
        from mixed import solve
        q,periods=parse(sys.stdin.read())
        sys.stdout.write(output(solve(q,periods)))
    elif len(args.files)==2:
        inst=parse(args.files[0].read_text())
        sol=parse_costs(args.files[1].read_text())
        verify(*inst,sol,args.method,args.limit)
        print('OK',args.method,'prefixes',len(sol[0]),'final',sol[0][-1] if sol[0] else 0)
    else:
        ap.error('expected INPUT OUTPUT or stdin')

if __name__=='__main__':
    try:
        main()
    except (ValueError,ZeroDivisionError,OSError) as e:
        sys.exit(str(e))
