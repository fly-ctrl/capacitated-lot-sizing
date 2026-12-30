"""Exact reference solver for agreeable equal-processing-time jobs.

Usage: python3 -B machines.py < example.in
Input: n m q, then n records r d w. Times are integers or rational numbers.
Weights are nonnegative integers. Job and machine IDs in JSON start at 1.

The implementation uses successive shortest paths and elementary forest paths.
These two routines are for validation. They do not implement the fast external
flow and dynamic-tree bounds in MACHINES.md.
"""
from collections import deque
from fractions import Fraction
from heapq import heappop, heappush
import json
import sys


def validate(jobs, m, q):
    if type(m) is not int or m < 1 or not isinstance(q, (int, Fraction)) or q <= 0:
        raise ValueError("m must be a positive integer and q a positive rational")
    for i, (r, d, w) in enumerate(jobs):
        if not isinstance(r, (int, Fraction)) or not isinstance(d, (int, Fraction)):
            raise ValueError("times must be exact integers or fractions")
        if r > d or (i and (r < jobs[i-1][0] or d < jobs[i-1][1])):
            raise ValueError("require r <= d and both columns nondecreasing")
        if type(w) is not int or w < 0:
            raise ValueError("weights must be nonnegative integers")


def strip_positions(jobs, m, q):
    """Clip adjacent gaps, then divide exactly by q using only +, -, compare."""
    n = len(jobs)
    h = (n + m - 1) // m
    # Each division below has quotient < 2 n h.
    powers = [(1, q)]
    while powers[-1][0] < 2*n*h:
        k, t = powers[-1]
        powers.append((k+k, t+t))

    def split(t):
        k = 0
        for step, span in reversed(powers):
            if span <= t:
                k += step
                t -= span
        assert 0 <= t < q
        return k, t

    rpos, dpos = [None]*n, [None]*n
    if n:
        prev, z = jobs[0][0], 0
        cap = h*q
        for a, col, i in sorted((row[c], c, i)
                                for i, row in enumerate(jobs) for c in (0, 1)):
            z += min(a-prev, cap)
            (rpos if col == 0 else dpos)[i] = split(z)
            prev = a
    return rpos, dpos


def compressed_graph(jobs, m, q):
    """A graph arc (u,v,c) represents P[v] <= P[u]+c.

    Each new auxiliary vertex has one entering edge from an original vertex
    and at most one previous version. Auxiliary arcs follow creation order.
    """
    n = len(jobs)
    rpos, dpos = strip_positions(jobs, m, q)
    edges = [(i, i+1, 1) for i in range(n)] + [(i+1, i, 0) for i in range(n)]
    size = n+1
    for discount in (0, 1):
        # Ascending sweep inserts before querying at a tie. Descending sweep
        # queries before inserting at a tie, so it handles strict inequalities.
        events = [(rho, 0, i) for i, (a, rho) in enumerate(rpos)]
        events += [(delta, 1, i) for i, (b, delta) in enumerate(dpos)]
        events.sort(reverse=bool(discount))
        heads = [None]*(n+1)
        for rem, kind, i in events:
            k = i+1
            if kind == 0:
                cost = -m*rpos[i][0]
                while k <= n:
                    edges.append((i, size, cost))
                    if heads[k] is not None:
                        edges.append((heads[k], size, 0))
                    heads[k] = size
                    size += 1
                    k += k & -k
            else:
                cost = m*(dpos[i][0]-discount)
                while k:
                    if heads[k] is not None:
                        edges.append((heads[k], i+1, cost))
                    k -= k & -k
    return size, edges


def extend(size, edges, prefix):
    """Least-upper-bound propagation into the two activation DAGs."""
    val = list(prefix) + [None]*(size-len(prefix))
    for u, v, c in edges:
        if v >= len(prefix):
            z = val[u]+c
            if val[v] is None or z < val[v]:
                val[v] = z
    assert all(c+val[u]-val[v] >= 0 for u, v, c in edges)
    return val


def net_supply(weights):
    """Net outflow h, with h_0=w_1, h_n=-w_n."""
    return [a-b for a, b in zip(weights+[0], [0]+weights)]


def mincost_reference(size, edges, h):
    """Successive shortest paths, integral capacities.

    The number of pushes may depend on the magnitude of h. A feasible
    potential comes from the zero schedule, also when some arc costs are
    negative. Residual reverse arcs are stored separately for every edge.
    """
    src, dst = size, size+1
    adj = [[] for _ in range(size+2)]

    def add(u, v, cap, cost):
        adj[u].append([v, len(adj[v]), cap, cost])
        adj[v].append([u, len(adj[u])-1, 0, -cost])

    total = sum(x for x in h if x > 0)
    cap = total+1
    pos = []
    for u, v, c in edges:
        pos.append((u, len(adj[u])))
        add(u, v, cap, c)
    for i, x in enumerate(h):
        if x > 0:
            add(src, i, x, 0)
        elif x < 0:
            add(i, dst, -x, 0)
    p = extend(size, edges, [0]*len(h)) + [0, 0]
    count, sent = 0, 0
    while sent < total:
        dist, pred = [None]*(size+2), [None]*(size+2)
        dist[src] = 0
        heap = [(0, src)]
        while heap:
            d, u = heappop(heap)
            if d != dist[u]:
                continue
            if u == dst:
                break
            for idx, (v, rev, available, c) in enumerate(adj[u]):
                if not available:
                    continue
                length = c+p[u]-p[v]
                assert length >= 0
                z = d+length
                if dist[v] is None or z < dist[v]:
                    dist[v], pred[v] = z, (u, idx)
                    heappush(heap, (z, v))
        assert dist[dst] is not None
        for v, d in enumerate(dist):
            p[v] += dist[dst] if d is None else min(d, dist[dst])
        v, change = dst, total-sent
        while v != src:
            u, k = pred[v]
            change = min(change, adj[u][k][2])
            v = u
        v = dst
        while v != src:
            u, k = pred[v]
            back = adj[u][k][1]
            adj[u][k][2] -= change
            adj[v][back][2] += change
            v = u
        sent += change
        count += 1
    flow = [cap-adj[u][k][2] for u, k in pos]
    bal = [0]*size
    for f, (u, v, c) in zip(flow, edges):
        assert 0 <= f < cap and (c+p[u]-p[v] == 0 if f else c+p[u]-p[v] >= 0)
        bal[u] += f
        bal[v] -= f
    assert bal == h + [0]*(size-len(h))
    return flow, count


def project(n, size, edges, flow):
    """Convert each activation chain to original arcs by FIFO splitting."""
    output = []
    incoming = [None]*size
    nxt = [None]*size
    emit = [[] for _ in range(size)]
    for (u, v, c), f in zip(edges, flow):
        if not f:
            continue
        if u <= n and v <= n:
            output.append((u, v, c, f))
        elif u <= n:
            assert incoming[v] is None
            incoming[v] = (u, c, f)
        elif v <= n:
            emit[u].append((v, c, f))
        else:
            assert c == 0 and u < v and nxt[u] is None
            nxt[u] = (v, f)
    queues = [None]*size
    for mid in range(n+1, size):
        queue = queues[mid]
        if queue is None:
            queue, amount = deque(), 0
        else:
            queue, amount = queue
        if incoming[mid] is not None:
            queue.append(incoming[mid])
            amount += incoming[mid][2]
        for v, c, demand in emit[mid]:
            while demand:
                u, cost, supply = queue.popleft()
                f = min(demand, supply)
                output.append((u, v, cost+c, f))
                if f < supply:
                    queue.appendleft((u, cost, supply-f))
                amount -= f
                demand -= f
        if nxt[mid] is not None:
            v, remaining = nxt[mid]
            assert amount == remaining and queues[v] is None
            queues[v] = (queue, amount)
        else:
            assert amount == 0 and not queue
        queues[mid] = None
    assert len(output) <= len(edges)
    return output


def forest_reference(n, arcs):
    """Cancel undirected support cycles with a plain path search."""
    graph = [[] for _ in range(n+1)]
    cycles = 0
    for a, b, cost, amount in arcs:
        assert amount > 0 and a != b
        parent = [None]*(n+1)
        parent[a] = (a, None)
        stack = [a]
        while stack and parent[b] is None:
            s = stack.pop()
            for v, e in graph[s]:
                if parent[v] is None:
                    parent[v] = (s, e)
                    stack.append(v)
        if parent[b] is not None:
            cycles += 1
            # Decrease the new a->b flow and send the same amount on the
            # old forest path from a to b, using signs from edge orientation.
            todo, delta, testcost = [], amount, 0
            v = b
            while v != a:
                s, e = parent[v]
                sign = 1 if e[0] == s else -1
                if sign < 0:
                    delta = min(delta, e[3])
                todo.append((s, v, sign, e))
                testcost += sign*e[2]
                v = s
            assert testcost == cost
            for s, v, sign, e in todo:
                e[3] += sign*delta
                if not e[3]:
                    graph[s].remove((v, e))
                    graph[v].remove((s, e))
            amount -= delta
        if amount:
            e = [a, b, cost, amount]
            graph[a].append((b, e))
            graph[b].append((a, e))
    return graph, cycles


def unperturb(weights, graph):
    """Read primal potential on a tree and recover an exact original flow."""
    n = len(weights)
    parent = [None]*(n+1)
    links = [None]*(n+1)
    p = [0]*(n+1)
    order = [0]
    for v in order:
        for u, e in graph[v]:
            if u != parent[v]:
                assert u != 0 and parent[u] is None
                parent[u] = v
                links[u] = e
                a, b, c, f = e
                p[u] = p[v]+(c if v == a else -c)
                order.append(u)
    assert len(order) == n+1
    balance, size = net_supply(weights), [1]*(n+1)
    support = []
    for v in reversed(order[1:]):
        u = parent[v]
        a, b, c, f = links[v]
        sign = 1 if a == v else -1
        val = sign*balance[v]
        assert val >= 0 and f == (n+1)*val-sign*size[v]
        if val:
            support.append((a, b, c, val))
        balance[u] += balance[v]
        size[u] += size[v]
    assert balance[0] == 0
    return p, support


def optimal_graph(size, edges, p, support):
    z = extend(size, edges, p)
    adj = [[] for _ in range(size)]
    for u, v, c in edges:
        slack = c+z[u]-z[v]
        assert slack >= 0
        adj[u].append((v, slack))
    for u, v, c, f in support:
        assert z[u]+c == z[v] and f > 0
        adj[v].append((u, 0))
    rev = [[] for _ in range(size)]
    for u, out in enumerate(adj):
        for v, c in out:
            rev[v].append((u, c))
    return adj, rev


def tight_components(adj, rev):
    """Iterative Kosaraju, keeping only zero slack arcs."""
    seen, order = bytearray(len(adj)), []
    for i in range(len(adj)):
        if seen[i]:
            continue
        seen[i] = 1
        stack = [(i, iter(adj[i]))]
        while stack:
            s, it = stack[-1]
            for v, c in it:
                if c == 0 and not seen[v]:
                    seen[v] = 1
                    stack.append((v, iter(adj[v])))
                    break
            else:
                order.append(s)
                stack.pop()
    comp = [-1]*len(adj)
    for s in reversed(order):
        if comp[s] >= 0:
            continue
        comp[s] = s
        stack = [s]
        while stack:
            for u, c in rev[stack.pop()]:
                if not c and comp[u] < 0:
                    comp[u] = s
                    stack.append(u)
    return comp


def distances(adj, anchor, n):
    """Only original vertices matter. Their distances never exceed n."""
    d = [n+1]*len(adj)
    buckets = [[] for _ in range(n+1)]
    d[anchor] = 0
    buckets[0].append(anchor)
    for a, bucket in enumerate(buckets):
        while bucket:
            u = bucket.pop()
            if d[u] != a:
                continue
            for v, length in adj[u]:
                y = a+length
                if y < d[v]:
                    d[v] = y
                    buckets[y].append(v)
    assert max(d[:n+1]) <= n
    return d[:n+1]


def ranges(p, adj, rev, anchor=0):
    n = len(p)-1
    if not (0 <= anchor <= n):
        raise ValueError("anchor must be between zero and n")
    to, back = distances(adj, anchor, n), distances(rev, anchor, n)
    return [[z-p[anchor]-b, z-p[anchor]+a] for z, a, b in zip(p, to, back)]


def flip(p, adj, i):
    """Find another optimum flipping flexible zero-based job i, or None."""
    head, tail = (i+1, i) if p[i+1] > p[i] else (i, i+1)
    reach, stack = bytearray(len(adj)), [head]
    reach[head] = 1
    while stack:
        for v, c in adj[stack.pop()]:
            if not c and not reach[v]:
                reach[v] = 1
                stack.append(v)
    if reach[tail]:
        return None
    return [z-reach[j]+reach[0] for j, z in enumerate(p)]


def schedule(jobs, m, q, p):
    finish = [None]*m
    out = []
    for i, (r, d, w) in enumerate(jobs):
        if p[i+1] == p[i]:
            continue
        assert p[i+1] == p[i]+1
        a = p[i] % m
        t = r if finish[a] is None else max(r, finish[a])
        finish[a] = t+q
        assert finish[a] <= d
        out.append([i+1, a+1, str(t), str(t+q)])
    return out


def solve(jobs, m, q, details=False):
    """Compute one primal schedule, one dual cover and optimal-face data."""
    validate(jobs, m, q)
    n = len(jobs)
    m = min(m, max(n, 1))
    weights = [w for r, d, w in jobs]
    pert = [(n+1)*w+n-i for i, w in enumerate(weights)]
    h = net_supply(pert)
    size, edges = compressed_graph(jobs, m, q)
    flow, steps = mincost_reference(size, edges, h)
    projected = project(n, size, edges, flow)
    tree, cycles = forest_reference(n, projected)
    p, support = unperturb(weights, tree)
    adj, rev = optimal_graph(size, edges, p, support)
    comp = tight_components(adj, rev)
    face = ranges(p, adj, rev)
    assert [b for a, b in face] == p
    classes = [('optional' if comp[i] != comp[i+1] else
                'required' if p[i+1] > p[i] else 'excluded') for i in range(n)]
    value = sum(w*(p[i+1]-p[i]) for i, w in enumerate(weights))
    cover = [[u+1, v, f] for u, v, c, f in support if u < v]
    assert value == sum(c*f for u, v, c, f in support)
    result = dict(value=value, assignment=schedule(jobs, m, q, p),
                  certificate=cover, prefix_count_ranges=face, status=classes,
                  stats=dict(vertices=size, edges=len(edges),
                             ssp_paths=steps, projected_arcs=len(projected),
                             support_cycles=cycles))
    return (result, p, adj, rev) if details else result


def read_instance(src):
    n, m, q = src.readline().split()
    n, m, q = int(n), int(m), Fraction(q)
    if n < 0:
        raise ValueError("negative job count")
    rows = []
    for i in range(n):
        r, d, w = src.readline().split()
        rows.append((Fraction(r), Fraction(d), int(w)))
    if src.read().strip():
        raise ValueError("extra input")
    return rows, m, q


if __name__ == '__main__':
    print(json.dumps(solve(*read_instance(sys.stdin)), indent=2))
