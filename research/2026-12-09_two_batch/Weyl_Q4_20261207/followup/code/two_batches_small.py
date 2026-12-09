#!/usr/bin/env python3
"""Two-batch exact decision over all first probes modulo row/column relabeling.
A feasible second batch hits every disagreement set in its remaining fiber.
"""
import json
from functools import lru_cache
from itertools import combinations, permutations, product
from small_unknown import make_charts

N = 16

def submasks_of_size(points, count):
    for selected in combinations(points, count):
        yield sum(1 << p for p in selected)

def indices(bits):
    return [p for p in range(N) if bits >> p & 1]

def relabel_maps():
    for r, c, trans in product(permutations(range(4)), permutations(range(4)), (False,True)):
        yield tuple(1 << (4 * c[j] + r[i] if trans else 4 * r[i] + c[j])
                    for i in range(4) for j in range(4))

def representatives(limit):
    maps = list(relabel_maps())
    seen = set()
    by_size = [[] for _ in range(limit+1)]
    for b in range(limit+1):
        for mask in submasks_of_size(range(N),b):
            if mask in seen:
                continue
            pos = indices(mask)
            seen.update(sum(g[p] for p in pos) for g in maps)
            by_size[b].append(mask)
    return by_size

def solve():
    charts = make_charts()
    pair_bits = []
    enc = []
    for row in charts:
        enc.append(tuple(sum((v == i) << p for p, v in enumerate(row)) for i in (1,2)))
    for (a,b) in enc:
        pair_bits.append([(a ^ c) | (b ^ d) for c,d in enc])

    def second_batch(fiber, budget):
        if len(fiber) <= 1:
            return 0
        diffs = sorted({pair_bits[j][i] for j,i in combinations(fiber,2)},key=int.bit_count)
        # Superset constraints are redundant in a hitting-set problem.
        minimal = []
        for diff in diffs:
            if not any(old & diff == old for old in minimal):
                minimal.append(diff)
        @lru_cache(maxsize=None)
        def hit(rest, left):
            if not rest:
                return 0
            if left == 0:
                return None
            for p in indices(rest[0]):
                bit = 1 << p
                new = tuple(d for d in rest if not d & bit)
                ans = hit(new, left-1)
                if ans is not None:
                    return ans | bit
            return None
        return hit(tuple(minimal),budget)

    def plan(first, total):
        groups = {}
        for i, (a,b) in enumerate(enc):
            groups.setdefault((a & first, b & first), []).append(i)
        branches = {}
        for obs, fiber in sorted(groups.items(),key=lambda i: -len(i[1])):
            second = second_batch(fiber, total-first.bit_count())
            if second is None:
                return None, obs
            # Verify all responses unique on second under that first transcript.
            assert len({(enc[i][0]&second,enc[i][1]&second) for i in fiber}) == len(fiber)
            branches[obs]=second
        return branches, None

    reps = representatives(10)
    outcomes = []
    denied = []
    for total in range(9,11):
        for size in range(1,total): # one-batch optimum already proven to be 15
            checked = 0
            for mask in reps[size]:
                checked += 1
                branches, obstruction = plan(mask,total)
                if total == 9 and obstruction is not None:
                    denied.append([mask, *obstruction])
                if branches is not None:
                    break
            else:
                branches = None
            outcomes.append(dict(total_budget=total,first_size=size,
                                 representatives_tested=checked,feasible=branches is not None))
            if branches is not None:
                return dict(first_batch=indices(mask),total=total,branches=len(branches),
                            run=outcomes,lower_witnesses_first_positive_negative=denied,second_batch_by_transcript=[
                                dict(positive=indices(a),negative=indices(b),query=indices(s))
                                for (a,b),s in sorted(branches.items())],
                            encoding="positions 4*u+x, known chirp removed")
    raise RuntimeError("Expand two-batch budget range")

if __name__ == "__main__":
    print(json.dumps(solve(),indent=2))
