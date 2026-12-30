"""An exhaustive small scheduler and a counterexample to scalar thresholds.

The scheduler tries every unused job on each machine, at the earliest
possible time after the jobs already there. The machine tails are sorted
to identify equivalent schedules. No interval inequalities are used.
"""


def schedules(jobs, m, q):
    n = len(jobs)
    tails = [set() for _ in range(1 << n)]
    empty = jobs[0][0] if jobs else 0
    tails[0].add((empty,)*m)
    for mask, clocks in enumerate(tails):
        for i, (r, d, w) in enumerate(jobs):
            if mask >> i & 1:
                continue
            for v in clocks:
                for j in range(m):
                    if j > 0 and v[j] == v[j-1]:
                        continue
                    t = max(v[j], r)+q
                    if t <= d:
                        suffix = tuple(sorted(v[:j]+(t,)+v[j+1:]))
                        tails[mask | (1 << i)].add(suffix)
    return tails


def scores(jobs):
    return [sum(w for i, (r, d, w) in enumerate(jobs) if (mask >> i) & 1)
            for mask in range(1 << len(jobs))]


def feasible_at(tails, y):
    return {mask for mask, states in enumerate(tails)
            if any(all(a <= b for a, b in zip(v, y)) for v in states)}


def rotate(y, q):
    return (y[-1]-q,)+y[:-1]


def example():
    jobs, m, q = [(1, 3, 3), (1, 4, 4), (2, 4, 5)], 2, 2
    tab, value = schedules(jobs, m, q), scores(jobs)
    print("jobs", jobs, "machines", m, "duration", q)
    for y, want in [((3, 5), 2), ((4, 4), 4), ((3, 4), 5)]:
        f = max(value[i] for i in feasible_at(tab, y))
        g = max(value[i] for i in feasible_at(tab, rotate(y, q)))
        print("y", y, "F", f, "F(rot)", g, "A", f-g)
        assert f-g == want
    print("A < 5 holds at both incomparable points but fails at their meet")


def sharpness():
    for n in range(2, 11):
        for free, multiplier in ((True, n), (False, n-1)):
            jobs = ([(0, n, -1)]+[(0, n, 0)]*(n-1) if free
                    else [(0, 1, 0)]*(n-1)+[(0, 1, 1)])
            # In the first family all subsets are feasible, in the second only
            # the empty set and the n singletons are.
            masks = range(1 << n) if free else [0]+[1 << i for i in range(n)]
            profit = scores(jobs)
            bonus = scores([(r, d, n-i) for i, (r, d, w) in enumerate(jobs)])
            val = {z: multiplier*profit[z]+bonus[z] for z in masks}
            best = max(val.values())
            assert min(profit[z] for z in masks if val[z] == best) < max(profit[z] for z in masks)
    print("sharpness witnesses", 18)


if __name__ == '__main__':
    example()
    sharpness()
