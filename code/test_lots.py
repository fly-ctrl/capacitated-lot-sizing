#!/usr/bin/env python3
"""Exact production oracles, raw schedules and the lower-bound bridge."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from random import Random
from subprocess import run
import json
import sys
from lots import produce, render
from checklots import verify
import prefixcheck

if not __debug__:
    raise RuntimeError('assertions required')
rng = Random(152003)
count = Counter()


def dense(q, periods):
    # With integral data the backward rule can realize integral quantities
    # for any feasible opening mask. This oracle tries all quantities.
    costs, best = {0: 0}, []
    for d, cap, fee in periods:
        nxt = {}
        for stock, v in costs.items():
            for u in range(q+1):
                after = stock+u-d
                if 0 <= after <= cap:
                    z = v + (fee if u else 0)
                    nxt[after] = min(nxt.get(after, z), z)
        if not nxt:
            break
        costs = nxt
        best.append(nxt[0])
    count['dense_prefixes'] += len(best)
    return best


def masks(q, periods):
    a = [(0, 0)]
    best = []
    for d, cap, fee in periods:
        b = []
        for v, stock in a:
            for bit in [0,1]:
                count['decisions_tested'] += 1
                after = min(cap, stock+q*bit-d)
                if after >= 0:
                    b.append((v+fee*bit, after))
        if not b:
            break
        a = b
        best.append(min(a)[0])
    count['mask_prefixes'] += len(best)
    return best


def physical(q, periods, bill, units):
    assert len(bill) == len(units)
    b = paid = 0
    for u, (d, cap, w) in zip(units, periods):
        assert 0 <= u <= q
        b += u-d
        assert 0 <= b <= cap
        paid += w * (u > 0)
    assert b == 0 and paid == (bill[-1] if bill else 0)
    count['physical_plans'] += 1


def check(q, p, integral, kind):
    p = list(p)
    answer = produce(q, iter(p))
    best, units, cover = answer
    count[kind] += 1
    assert best == masks(q, p)
    if integral:
        assert best == dense(q, p)
    assert len(cover) <= 2*len(best)
    physical(q, p, best, units)
    text = f'{len(p)} {q}\n'+''.join(f'{d} {h} {f}\n' for d,h,f in p)
    assert verify(text, render(answer)) == (len(best), best[-1] if best else 0)
    if len(p)<=20:
        assert prefixcheck.verify(text, render(answer)) == (len(best), best[-1] if best else 0)
        count['independent_prefix_checks'] += 1
    count['cover_checked'] += 1


def short_test(exe, many):
    cases = []
    for i in range(4000 if many else 300):
        q = rng.randrange(1, 17)
        H = rng.randrange(q)
        p = [(rng.randrange(q+1+(j%5==0)*3), rng.randrange(H+1), rng.randrange(10))
             for j in range(rng.randrange(2, 50))]
        cases.append((q,H,p))
    text = ''.join(f'lots {len(p)} {q} {H}\n'+''.join('%d %d %d\n'%r for r in p)
                   for q,H,p in cases)
    result = run([exe, '--batch'],input=text,capture_output=True,text=True,check=True)
    out = iter(result.stdout.splitlines())
    for q,H,p in cases:
        k = int(next(out))
        prefix = list(map(int,next(out).split()))
        units = list(map(int,next(out).split()))
        assert len(prefix) == k and prefix == dense(q,p)
        physical(q,p,prefix,units)
        count['short_cli'] += 1
    assert next(out,None) is None


def bridge(q,H,x,sig,scale):
    h = len(x)
    dx = q-H
    offset = [*x, (4*h+2)*sig, *(dx+(4*j-1)*sig for j in range(1,h+1))]
    assert 0 <= dx <= sig and all(0 < z < H for z in offset)
    p = [(q-F(H,2),H,1)]*2
    for i,(u,v) in enumerate(zip(offset,offset[1:])):
        price = min(i+1,2*h-i) * scale
        p.extend([(u,H,price), (q-v,H,price)])
    assert len(p) == 4*h+2 and all(0 < d < q and w > 0 for d,_,w in p)
    return p


def decision(q,H,groups,sig):
    scale = 2*len(groups)+1
    total = sum(len(x)*(len(x)+1) for x in groups)
    accept = True
    for reflect in (False,True):
        items = []
        for x in groups:
            if reflect:
                x = [4*(len(x)+1)*sig-z for z in x]
            items += bridge(q,H,x,sig,scale)
        result = produce(q,items)
        price = sum(w for _,_,w in items if w>1)
        val = result[0][-1]
        physical(q,items,*result[:2])
        if len(items) <= 18:
            price2 = dense(2*q, [(int(2*d),2*cap,fee) for d,cap,fee in items])
            assert result[0] == price2
        assert len(result[0]) == len(items)
        accept &= (val >= price - total*scale)
        count['bridge_calls'] += 1
    return accept


def barriers(full):
    for h in range(1,6 if full else 4):
        for sig,delta in [(1,1),(1,0),(2,1)]:
            H = (4*h+4)*sig
            q = H+delta
            for perm in permutations(range(1,h+1)):
                x = [4*j*sig for j in perm]
                assert decision(q,H,[x],sig)
                count['centers'] += 1
                for index in range(h):
                    for dz in [sig,-sig]:
                        other = [z+rng.randint(-sig,sig) for z in x]
                        other[index] = x[index]+dz
                        assert not decision(q,H,[other],sig)
                        count['boundary_points'] += 1
    for iteration in range(350 if full else 25):
        h = rng.randrange(2,16)
        delta = rng.randrange(3)
        H = 8*h+8
        q = H+delta
        sets = [rng.sample(range(8,8*h+1,8),h) for _ in range(rng.randrange(2,6))]
        assert decision(q,H,sets,2)
        i = rng.randrange(len(sets))
        j = rng.randrange(h)
        v = sets[i][j]
        sets = [[a+F(rng.randrange(-4,5),2) for a in z] for z in sets]
        sets[i][j] = v+rng.choice([-2,2])
        assert not decision(q,H,sets,2)
        count['multiple_blocks'] += 1


def reverse(full):
    # Fixed H>q. This oracle operates on the physical quota account.
    for _ in range(2000 if full else 100):
        n,q = rng.randrange(1,20),rng.randrange(1,9)
        H = rng.randrange(q+1,6*q+1)
        refills = [rng.randrange(q+1) for _ in range(n)]
        w = [rng.randrange(1,8) for _ in range(n)]
        a = {H:0}
        v = []
        for fee,s in zip(w,refills):
            b = {}
            for stock,revenue in a.items():
                for bit in [0,1]:
                    t = min(H,stock+s)-q*bit
                    if t>=0:
                        b[t] = max(b.get(t,0),revenue+fee*bit)
            a = b
            v.append(max(a.values()))
        pad = (H+q-1)//q
        p = [(0,H,0)]*(pad-1)+[(pad*q-H,H,0)]
        for fee,s in zip(w,refills):
            p += [(q-s,H,0), (q,H,fee)]
        prefix,units,_ = produce(q,p)
        expected = [sum(w[:i+1])-v[i] for i in range(n)]
        assert prefix[pad+1::2] == expected and prefix == dense(q,p)
        physical(q,p,prefix,units)
        count['fixed_large_cap_embedding'] += 1


def main(full,exe):
    for q in range(1,4):
        kinds = list(product(range(q+2), [0,1,q+1], [0,1,3]))
        for steps in product(kinds,repeat=(3 if full else 2)):
            check(q,steps,True,'exhaustive')
    for _ in range(2500 if full else 100):
        q = F(rng.randrange(1,11),rng.randrange(1,6))
        p = [(q*F(rng.randrange(13),10), q*F(rng.randrange(18),9), F(rng.randrange(40),11))
             for _ in range(rng.randrange(12))]
        check(q,p,False,'rational')
    for q in [F(10**110+67),F(2**105+1,10**80+7),F(1,10**120)]:
        p = [(q/3,q,11),(q,q,0),(q*F(3,2),q/2,1),(q/2,0,4),(q*2,1,0)]
        check(q,p,False,'extreme')
    if exe:
        short_test(exe,full)
    barriers(full)
    reverse(full)
    print(json.dumps(dict(sorted(count.items())),indent=2))


if __name__=='__main__':
    main('--full' in sys.argv,sys.argv[1] if len(sys.argv)>1 and sys.argv[1]!='--full' else None)
