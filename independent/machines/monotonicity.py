"""Cross-check the vector terminal conditions, recurrence and diminishing gain."""
from itertools import combinations_with_replacement
from random import Random
from exploration import schedules, scores, rotate, feasible_at


def check(jobs, m, q, rng):
    n = len(jobs)
    tails, vals = schedules(jobs, m, q), scores(jobs)
    short, above = schedules(jobs[:-1], m, q), scores(jobs[:-1])
    # Empty predecessor sets may have clocks before zero.
    if n == 1:
        short = [{(jobs[0][0],)*m}]
    r, d, w = jobs[-1]
    possible = [x for x, ys in enumerate(tails) if ys]
    counts = {x: tuple((x >> a).bit_count() for a in range(n)) for x in possible}

    def feasible(k):
        return {x for x in possible if all(s <= t for s, t in zip(counts[x], k))}

    def value(k):
        return max(vals[x] for x in feasible(k))

    values, gains = {}, {}
    checked_sets = 0
    for y in combinations_with_replacement(range(r, d+q+1), m):
        if y[-1]-y[0] > q:
            continue
        k = [sum((t-a)//q for t in y) for a, b, v in jobs]
        actual = feasible_at(tails, y)
        assert actual == feasible(k)
        checked_sets += len(possible)
        answer = max(vals[x] for x in actual)
        z = tuple(min(t, d) for t in y)
        skip = max(above[x] for x in feasible_at(short, z))
        take = 0
        if z[-1] >= r+q:
            take = w+max(above[x] for x in feasible_at(short, rotate(z, q)))
        assert answer == max(skip, take)
        values[y] = answer
    for y, v in values.items():
        if y[-1] >= r+q:
            gains[y] = v-values[rotate(y, q)]
    pairs = 0
    for y, gain in gains.items():
        for i in range(m):
            neighbour = y[:i]+(y[i]+1,)+y[i+1:]
            if neighbour in gains:
                assert gain >= gains[neighbour]
                pairs += 1
    for _ in range(12):
        k = [rng.randrange(n+1) for i in range(n)]
        l = [rng.randrange(n+1) for i in range(n)]
        meet = list(map(min, k, l))
        join = list(map(max, k, l))
        assert value(k)+value(l) <= value(meet)+value(join)
        assert value([a+1 for a in k])-value(k) >= value([a+1 for a in join])-value(join)
    return len(values), checked_sets, pairs


def run():
    rng = Random(15103)
    totals = [0, 0, 0]
    instances = 0
    for m in range(1, 4):
        for n in range(1, 6):
            for q in range(1, 5):
                for trial in range(10):
                    jobs = []
                    r = d = -4
                    for i in range(n):
                        r += rng.randrange(3)
                        d = max(d, r)+rng.randrange(4)
                        jobs.append((r, d, rng.randrange(9)))
                    totals = list(map(sum, zip(totals, check(jobs, m, q, rng))))
                    instances += 1
    print("vector instances", instances, "recurrences", totals[0],
          "suffix subset tests", totals[1], "gain comparisons", totals[2],
          "box pairs", 12*instances)


if __name__ == "__main__":
    run()
