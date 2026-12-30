#!/usr/bin/env python3
"""Test the exact accepted-set formula on the whole small-stock frame, including ties."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import random
from subprocess import check_output
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'independent'/'paired'))
from paired import oracle

def instance(d,groups,spare,count):
    # sigma = delta = 2, so the half-grid in the scaled variables stays integral.
    B=len(groups)
    n=(8*d+4)*B+spare
    assert d==min(n//16,d) and 0<=spare<8*d+4
    S=2
    H=8*d*S
    q=H+S
    extra=4*B+spare
    factor=1+extra+n*H
    rows=[]
    in_boxes=True
    cuts=0
    for group in groups:
        assert len(group)==d and all(2*S<=x<=(4*d+2)*S for x in group)
        inside=all(abs(x-4*j*S)<S for j,x in enumerate(sorted(group),1))
        count['groups_with_ties']+=len(set(group))<d
        in_boxes &= inside
        for flip in (False,True):
            X=[4*(d+1)*S-x if flip else x for x in group]
            Y=[(4*j-1)*S for j in range(1,d+1)]
            v=[u for x in X for u in (x,0)]+[(4*d+2)*S]+[u for y in Y for u in (0,y+S)]
            weights=[min(i//2+1,d,(4*d-i+1)//2) for i in range(4*d)]
            ds=[q*int(x<y)+x-y for x,y in zip(v,v[1:])]
            assert all(0<x<q for x in ds)
            baseline=[int(x>y) for x,y in zip(v,v[1:])]
            assert sum(z*w for z,w in zip(baseline,weights))==d*(d+1)
            bad=[j for j,x in enumerate(sorted(X)) if x<=Y[j]]
            if bad:
                cuts+=1
                j=bad[-1]
                t=Y[j]
                labels=[int(y<=t) for y in v[:2*d]]+[0]+[z for y in Y for z in (1,int(y<t))]
                assert all((z<=t if a else z>=t+S) for z,a in zip(v,labels))
                alt=[x+a-b for x,a,b in zip(baseline,labels,labels[1:])]
                assert all(z in (0,1) for z in alt)
                assert sum(z*w for z,w in zip(alt,weights))==d*(d+1)+1
                stock=0
                for x,z in reversed(list(zip(ds,alt))):
                    stock=max(0,stock+x-q*(1-z))
                    assert stock<=H
                count['improving_cuts']+=1
                count['multiple_violations']+=len(bad)>1
            rows.extend([(q-H//2,1)]*2)
            rows.extend((u,w*factor) for u,w in zip(ds,weights))
    rows.extend([(q//2,1)]*spare)
    assert len(rows)==n and in_boxes==(cuts==0)
    D,fees=zip(*rows)
    value,_=oracle(F(q),F(H),1,D,fees)
    excess=sum(D)+sum(fees)-value-factor*2*B*d*(d+1)-extra
    assert (excess<=0)==in_boxes and value.denominator==1
    count['accepted']+=in_boxes
    count['rejected']+=not in_boxes
    count['instances']+=1
    return f'{n} {q}\n'+''.join(f'{x} {H} {f} 1 1 1\n' for x,f in rows),int(value)

def cases():
    for digit in product(range(4,21),repeat=2):
        yield 2,[digit],12
    for digit in product(range(4,29,2),repeat=3):
        yield 3,[digit],20
    rnd=random.Random(190509)
    for i in range(360):
        d=rnd.randint(2,5)
        groups=[]
        for _ in range(rnd.randint(2,3)):
            if i%3==0:
                x=[8*j+rnd.randint(-1,1) for j in range(1,d+1)]
                rnd.shuffle(x)
            else:
                x=[rnd.randint(4,8*d+4) for _ in range(d)]
            groups.append(x)
        yield d,groups,rnd.randrange(8*d+4)

if __name__=='__main__':
    if not __debug__: sys.exit('assertions disabled')
    count=Counter()
    text,answers=zip(*(instance(d,g,s,count) for d,g,s in cases()))
    assert count['accepted']==18+6+120 and count['instances']==289+2197+360
    assert count['multiple_violations']>0 and count['groups_with_ties']>0
    if len(sys.argv)==2:
        for flags in ([],['--narrow']):
            lines=check_output([sys.argv[1],'--batch',*flags],input=''.join(text),text=True).splitlines()
            assert len(lines)==3*len(text)
            for i,entry in enumerate(text):
                assert int(lines[3*i])==int(entry.split()[0])
                assert int(lines[3*i+1].split()[-1])==answers[i]
                count['cpp_values']+=1
    print(json.dumps(dict(count),sort_keys=True))
