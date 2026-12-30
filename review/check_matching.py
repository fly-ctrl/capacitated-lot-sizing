from functools import lru_cache
from itertools import product

def plus(a,b):
    return (a[0]+b[0], a[1]+b[1])

def B(t):
    return (t,-t)

def sparse(N,q,H):
    residues = sorted({x%q for x in H})
    ix = {r:i+1 for i,r in enumerate(residues)}
    u = len(ix)
    neg = (-4*(N+1),0)
    lo, hi = [neg]*(u+1), [neg]*(u+1)
    def insert(T,i,value):
        while i<=u:
            T[i] = max(T[i],value)
            i += i & -i
    def query(T,i):
        best = neg
        while i>0:
            best = max(best,T[i])
            i -= i & -i
        return best
    D = {}
    p = 0
    ans = B((N+q-1)//q)
    for x in H:
        while H[p] <= x-q:
            y = H[p]
            idx = ix[y%q]
            val = plus(D[y], B(-(y//q)))
            insert(lo,idx,val)
            insert(hi,u+1-idx,val)
            p += 1
        i,z = ix[x%q],x//q
        best = max(B(z),plus(query(lo,i),B(z-1)),plus(query(hi,u-i),B(z-2)))
        D[x] = plus((2,-1),best)
        ans = max(ans,plus(D[x],B((N-1-x)//q)))
    return ans

cases = caps = 0
for N in range(1,12):
    for q in range(1,N+3):
        feasible = [(a,a.bit_count()) for a in range(1<<N)
                    if all(a & (a>>d) == 0 for d in range(1,q))]
        for pref in range(1<<N):
            H = [i for i in range(N) if (pref>>i)&1]
            f = [0]*(N+1)
            for a,k in feasible:
                f[k] = max(f[k],k+(a&pref).bit_count())
            W = max(f)
            K = f.index(W)
            R = max(i for i,v in enumerate(f) if v==2*i)
            assert K+R==W and sparse(N,q,H)==(W,-K)
            for m in range(N+1):
                assert max(f[:m+1])==min(W,m+min(m,R))
                caps += 1
            cases += 1
print("high sets",cases,"caps",caps)

def colors(c,t):
    if len(c)==t:
        yield c
    else:
        for i in range(max(c,default=-1)+2):
            if c.count(i)<2:
                yield from colors(c+[i],t)

def full_graph(N,q,m,fav):
    @lru_cache(None)
    def solve(pos,mask):
        if pos>=N or mask==0:
            return 0
        v = solve(pos+1,mask)
        for j in range(m):
            if mask & (1<<j):
                v = max(v,1+(fav.get(pos)==j)+solve(pos+q,mask^(1<<j)))
        return v
    return solve(0,(1<<m)-1)

forests = 0
for t in range(1,6):
    for path in product((0,1),repeat=t-1):
        if '111' in ''.join(map(str,path)):
            continue
        for c in colors([],t):
            if any(path[j] and c[j]==c[j+1] for j in range(t-1)):
                continue
            R,m = 0,len(set(c))
            for a in range(1<<t):
                if any(path[j] and ((a>>j)&3)==3 for j in range(t-1)):
                    continue
                if len({c[j] for j in range(t) if a & (1<<j)})==a.bit_count():
                    R = max(R,a.bit_count())
            for s in (1,2,3):
                seats = [0]
                for adjacent in path:
                    seats.append(seats[-1]+s+1-adjacent)
                N = seats[-1]+1+m*(s+1)
                opt = full_graph(N,s+1,m,dict(zip(seats,c)))
                assert opt==m+R and m+R<=5*R
                forests += 1
print("forest cases",forests)
