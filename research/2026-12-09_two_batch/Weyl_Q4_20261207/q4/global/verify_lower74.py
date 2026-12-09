"""Replay the q=k=4, budget-74 lower bound. Python standard library only."""
import json
import math
from functools import lru_cache
from itertools import combinations
from pathlib import Path

BUDGET = 74
MAP_COUNT = 322560
MAPS_PER_CELL = 20160
MAPS_PER_PAIR = 1344
MAPS_PER_TRIPLE = 96
C = math.comb
HITS = tuple(range(17))


def strata():
    # Number of first negatives, lower bound on terminal excess over four,
    # can the direction contain a difference of two first diagonal hits?
    types = [(4, 0, 0), (3, 3, 1), (5, 1, 1), (6, 2, 1), (7, 3, 1)]
    states = {(0, 0, 0)}
    for _ in range(15):
        states = {(n + e, slack + cost, special + marker)
                  for n, slack, special in states for e, cost, marker in types
                  if slack + cost <= BUDGET - 71}
    min_differences = [min(len({x ^ y for x, y in combinations(points, 2)})
                           for points in combinations(range(16), h)) for h in range(5)]
    return sorted({(n + h, h) for n, slack, special in states for h in range(5)
                   if 16 * h <= n + h and min_differences[h] <= special})


@lru_cache(None)
def fiber_cap(total_useful, first_hits):
    """Upper bound on multiplicity of a first occupied-address signature."""
    if total_useful < 11:
        return 0
    if total_useful < 15:
        return 1
    if total_useful == 15:
        return 2
    if first_hits == 0:
        return MAP_COUNT
    if total_useful >= 18 and first_hits <= 4:
        if total_useful != 18 or first_hits < 3:
            return MAP_COUNT
    # Families with a common rank-one affine factor have disjoint exclusive parts.
    best = (total_useful - 7) // 4
    # Common output displacement. Move one shared input to zero and identify
    # the quotient by its input displacement with F_2^3. Form 0 is the reference.
    for family in range(1, 256, 2):
        forms = [a for a in range(8) if (family >> a) & 1]
        counts = []
        shared_inputs = 0
        for x in range(8):
            on = sum((a & x).bit_count() % 2 for a in forms)
            off = len(forms) - on
            counts.extend((on, on, off, off))
            if on == 0:
                shared_inputs += 2
        if shared_inputs >= first_hits and sum(sorted(counts, reverse=True)[:total_useful]) >= 11 * len(forms):
            best = max(best, len(forms))
    return best


def matching_upper(j, pair_count, p):
    if j == 0:
        return 1
    if j == 1:
        return p
    # Newton inequalities for normalized rook coefficients, including zeros.
    return C(16, j) * pair_count ** (j-1) * 16 ** (j-2) // (120 ** (j-1) * p ** (j-2))


def parameters(p, h):
    mixed_bound = 2 * (BUDGET - 39) - p
    largest_hit = min(16, (p + 15 * mixed_bound) // 16)
    floor_mean, rem = divmod(p, 16)
    degrees_squared = max(2*((16-rem)*floor_mean**2 + rem*(floor_mean+1)**2),
                          (p*p + 256*p - 225*mixed_bound**2 + 15)//16)
    pair_max = C(p,2) - (degrees_squared - 2*p + 1)//2
    # Sum of convex binomial(j,2), minimized at floor/ceiling of the mean.
    total_second_min = MAP_COUNT*C(floor_mean,2) + rem*MAPS_PER_CELL*floor_mean
    pair_min = (total_second_min + MAPS_PER_PAIR - 1)//MAPS_PER_PAIR
    return largest_hit, pair_min, pair_max


def constraints(p, h, pair_count, largest_hit):
    caps = [min(MAP_COUNT, fiber_cap(BUDGET-p+j, j)*matching_upper(j,pair_count,p))
            if h <= j <= largest_hit else 0 for j in HITS]
    choose = [[C(j,t) for j in HITS] for t in range(5)]
    rows = choose[:3]
    values = [MAP_COUNT, MAPS_PER_CELL*p, MAPS_PER_PAIR*pair_count]
    triple_min = max(0, C(p,3) - (C(p,2)-pair_count)*(p-2))
    rows.extend((choose[3], [-v for v in choose[3]]))
    values.extend((MAPS_PER_TRIPLE*matching_upper(3,pair_count,p), -MAPS_PER_TRIPLE*triple_min))
    for t, extensions in ((1,20160),(2,1344),(3,96),(4,8)):
        cap = fiber_cap(BUDGET-p+t, t)
        if cap > 100:
            cap = MAP_COUNT
        row = [-cap*v for v in choose[t]]
        row[t] += extensions
        rows.append(row)
        values.append(0)
    return rows, values, caps


def separates(weights, rows, values, caps):
    if len(weights) != len(rows) or any(w > 0 for w in weights[3:]):
        return False
    lower = sum(w*y for w,y in zip(weights, values))
    upper = sum(c*max(0,sum(w*x for w,x in zip(weights,col)))
                for col,c in zip(zip(*rows),caps))
    return lower > upper


def main():
    certificates = json.loads(Path(__file__).with_name('separators74.json').read_text())
    report = []
    for p,h in strata():
        top, low, high = parameters(p,h)
        witnesses = certificates[f'{p},{h}']
        covered = set()
        for pair_count in range(low,high+1):
            rows,values,caps = constraints(p,h,pair_count,top)
            for i,w in enumerate(witnesses):
                if separates(w,rows,values,caps):
                    covered.add(i)
                    break
            else:
                raise AssertionError((p,h,pair_count))
        report.append(dict(first=p, minimum_hits=h, maximum_hits=top, pair_min=low,
                           pair_max=high, excluded_pair_counts=high-low+1,
                           separators_used=len(covered)))
    print(json.dumps(dict(budget=BUDGET, stratum_count=len(report),
                          excluded_integer_strata=sum(r['excluded_pair_counts'] for r in report),
                          surviving_strata=0, strata=report),indent=2))

if __name__ == '__main__':
    main()
