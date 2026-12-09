#!/usr/bin/env python3
"""Exact decision-tree depth and fixed-query optimum on two wires, k=1.
Only integer and bitset operations; re-run from the command line (stdlib).
"""
from functools import lru_cache
from itertools import combinations, product
import json

def parity(i):
    return i.bit_count() & 1

def make_charts():
    """Two rectangles per support; each corrected sign rectangle has odd parity."""
    charts = []
    for a, b, c in product(range(1, 4), range(1, 4), range(2)):
        blocks = []
        for s in range(2):
            points = [4*u+x for u, x in product(range(4), repeat=2)
                      if parity(a & u) == s and parity(b & x) == (s ^ c)]
            blocks.append(points)
        for mask0, mask1 in product(range(8), repeat=2):
            values = [0] * 16
            for points, mask in zip(blocks, (mask0, mask1)):
                signs = [(mask >> j) & 1 for j in range(3)] + [1 ^ parity(mask)]
                for p, sign in zip(points, signs):
                    values[p] = 1 + sign
            charts.append(tuple(values))
    assert len(set(charts)) == len(charts) == 1152
    return charts

def solve():
    charts = make_charts()
    obs = [[sum(1 << i for i, chart in enumerate(charts) if chart[p] == v)
            for v in range(3)] for p in range(16)]
    all_ids = (1 << len(charts)) - 1
    widths = []
    # Memoize the exact feasibility recurrence with generic cardinality bound.
    @lru_cache(maxsize=None)
    def possible(pool, depth):
        size = pool.bit_count()
        if size <= 1:
            return True
        if size > 3 ** depth:
            return False
        choices = []
        for p, point in enumerate(obs):
            branches = tuple(sorted((pool & hit for hit in point),
                                    key=int.bit_count, reverse=True))
            largest = branches[0].bit_count()
            if largest == size or largest > 3 ** (depth-1):
                continue
            choices.append((largest, sum(bi.bit_count()**2 for bi in branches), p, branches))
        return any(all(possible(bi, depth-1) for bi in branches)
                   for _, _, _, branches in sorted(choices))
    # All possible first points are equivalent under independent translations.
    # The symmetry is unnecessary; the recurrence tries all first points.
    for depth in range(7, 17):
        result = possible(all_ids, depth)
        widths.append({'depth':depth,'possible':result})
        if result:
            break
    fixed = {}
    for omit_count in (1, 2):
        separates = 0
        for omit in combinations(range(16), omit_count):
            keep = [p for p in range(16) if p not in omit]
            count = len({tuple(row[p] for p in keep) for row in charts})
            separates += int(count == len(charts))
        fixed[str(omit_count)] = separates
    return dict(q=2,k=1,d=1,charts=len(charts),supports=18,
                adaptive_depths=widths,memo_states=possible.cache_info().currsize,
                separating_designs_by_number_of_omitted_points=fixed)
if __name__ == '__main__':
    print(json.dumps(solve(), indent=2))
