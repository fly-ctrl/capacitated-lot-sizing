"""Full state grids as independent checks of two exact transformations."""
from collections import Counter
from fractions import Fraction as F
from random import Random
import json
import sys
import transforms


def update(table, key, price):
    if key not in table or price < table[key]:
        table[key] = price


def direct_windows(q, rows):
    table = {0: 0}
    result = []
    end = 0
    for lo, hi, ref, fee, p, h, m in rows:
        nxt = {}
        end = max(end, lo)
        for old, c in table.items():
            for u in range(m*q+1):
                x = old+u
                if lo <= x <= hi:
                    update(nxt, x, c+fee*((u+q-1)//q)+p*u+h*(x-ref))
        if end not in nxt:
            assert not nxt
            break
        result.append(nxt[end])
        table = nxt
    return result


def direct_orders(q, rows, relax=False):
    table = {0: 0}
    for d, H, p, r, h in rows:
        nxt = {}
        for old, c in table.items():
            for v in range((H+d if relax else q)+1):
                b = old+v-d
                if 0 <= b <= H:
                    update(nxt, b, c+(r if v >= q else p)*v+h*b)
        table = nxt
    return table[0]


def all_windows(q, rows, z):
    # Rescale the quantity grid and unit costs, leaving bills unchanged.
    a = [(F(l,z), F(u,z), F(r,z), f, p*z, h*z, m) for l,u,r,f,p,h,m in rows]
    costs, plan = transforms.windows(F(q,z), a)
    assert costs == direct_windows(q, rows)
    x = v = B = 0
    for (l,u,r,f,p,h,m), y in zip(rows, plan):
        w = y*z
        assert 0 <= w <= q*m and int(w) == w
        x += w
        assert l <= x <= u
        B = max(B,l)
        v += f*((w+q-1)//q)+p*w+h*(x-r)
    assert x == B and len(costs) == len(plan) and v == (costs[-1] if costs else 0)
    return len(costs)


def all_orders(q, rows, z):
    a = [(F(d,z), F(H,z), p*z, r*z, h*z) for d,H,p,r,h in rows]
    cost, orders = transforms.discount(F(q,z), a)
    assert cost == direct_orders(q, rows)
    assert len(rows) == len(orders)
    x = v = 0
    for (d,H,p,r,h), y in zip(rows, orders):
        w = y*z
        assert 0 <= w <= q and int(w) == w
        x += w-d
        assert 0 <= x <= H
        v += (r if w == q else p)*w+h*x
    assert x == 0 and v == cost


def main():
    rng = Random(220610)
    result = Counter()
    for i in range(4096 if '--full' in sys.argv else 160):
        n, q, z = rng.randint(0,10), rng.randint(1,6), rng.randint(1,5)
        p, lower, W, R = rng.randint(-2,8), 0, [], []
        for j in range(n):
            d = rng.randint(0,q)
            h, part = rng.randint(-2,5), rng.randint(0,5)
            R.append((d,rng.randint(0,2*q),p,p-part,h))
            lower += rng.randint(-q,2*q) if i%2 else d
            l = max(-q,lower)
            u = rng.randint(l-int(i%3==0),l+4*q)
            W.append((l,u,rng.randint(-1,n*q),part,p,h,rng.randint(0,3) if i%2 else 1))
            p += h-rng.randint(0,4)
        k = all_windows(q, W, z)
        result['window_instances'] += 1
        result['window_bills'] += k
        result['window_stops'] += int(k<n)
        all_orders(q, R, z)
        result['discount_instances'] += 1
    # q=1, three demands 1/2, end stocks at most 1 and prices 2 and 1.
    # Work on twice the stock grid. Relaxing just v<=q changes the value.
    rows = [(1, 2, 2, 1, 0)]*3
    assert F(direct_orders(2, rows),2) == 2
    assert F(direct_orders(2, rows, True),2) == F(3,2)
    assert transforms.discount(1,[(F(1,2),1,2,1,0)]*3)[0] == 2
    result['strict_cap_separation'] = 1
    for func, q, rows in [
        (transforms.discount, 1, [(2,0,1,0,0)]),
        (transforms.discount, 1, [(0,0,1,2,0)]),
        (transforms.discount, 1, [(1,1,2,1,0),(1,0,3,1,0)]),
        (transforms.windows, 1, [(0,1,0,0,1,0,-1)]),
        (transforms.windows, 1, [(0,1,0,0,1,0,1),(1,1,0,0,2,0,1)]),
        (transforms.windows, 0, []),
        (transforms.discount, 1.0, [])]:
        try:
            func(q,rows)
        except ValueError:
            result['rejected'] += 1
        else:
            raise AssertionError((q,rows))
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('keep assertions enabled')
    main()
