"""Exact last-batch criterion for signed affine graphs on F_2^4.

Pure integer arithmetic; no optimizer or floating point is used.
"""
from collections import Counter
from itertools import combinations
import json

def rank(rows):
    pivots = {}
    for value in rows:
        while value:
            bit = value.bit_length() - 1
            if bit in pivots:
                value ^= pivots[bit]
            else:
                pivots[bit] = value
                break
    return len(pivots)

def feature(x):
    bits = [1] + [(x >> i) & 1 for i in range(4)]
    bits += [((x >> i) & (x >> j)) & 1 for i, j in combinations(range(4), 2)]
    return sum(b << i for i, b in enumerate(bits))

FEATURES = tuple(feature(x) for x in range(16))

def evaluation_rank(points):
    return rank(FEATURES[x] for x in points)

def affine_independent(points):
    points = list(points)
    return rank(16 | x for x in points) == len(points)

def affine_circuits():
    answer = []
    for size in (4, 6):
        for points in combinations(range(16), size):
            if rank(16 | x for x in points) != size - 1:
                continue
            if all(affine_independent(points[:i] + points[i+1:]) for i in range(size)):
                answer.append(frozenset(points))
    return tuple(answer)

CIRCUITS = affine_circuits()

def final_succeeds(graphs, known_inputs, query):
    """Necessary and sufficient for every phase compatible with the prefix."""
    known = set(known_inputs)
    query = set(map(tuple, query))
    return all(evaluation_rank(known | {x for x in range(16) if (x, g[x]) in query}) == 11
               for g in graphs)

def final_circuit_succeeds(graphs, known_inputs, query):
    known = set(known_inputs)
    query = set(map(tuple, query))
    return all(all(any((x, g[x]) in query for x in circuit)
                   for circuit in CIRCUITS if not circuit & known)
               for g in graphs)

def greedy_completion(points, allowed):
    points = set(points)
    before = evaluation_rank(points)
    added = []
    for x in allowed:
        after = evaluation_rank(points | {x})
        if after > before:
            points.add(x)
            added.append(x)
            before = after
    return added

def pair_final(g, h, known):
    """An optimum final batch for two compatible distinct affine supports."""
    known = set(known)
    common = {x for x in range(16) if g[x] == h[x]}
    assert known <= common and g != h
    shared = greedy_completion(known, sorted(common))
    read = known | set(shared)
    query = [(x, g[x]) for x in shared]
    query += [(x, g[x]) for x in greedy_completion(read, range(16))]
    query += [(x, h[x]) for x in greedy_completion(read, range(16))]
    r, c = evaluation_rank(known), evaluation_rank(common)
    assert len(set(query)) == len(query) == 22 - r - c
    assert final_succeeds((g, h), known, query)
    return query

def family48(u, v):
    image = [4]
    for direction in (12, 4 ^ u, 4 ^ v):
        image += [y ^ direction for y in image]
    return [tuple(image + [y ^ 4 ^ last for y in image])
            for last in range(16) if last not in image]

def verify():
    rows_quad = [sum(((FEATURES[x] >> j) & 1) << x for x in range(16)) for j in range(11)]
    rows_affine = [sum((((16 | x) >> j) & 1) << x for x in range(16)) for j in range(5)]
    assert rank(rows_quad) == 11 and rank(rows_affine) == 5
    assert all((a & b).bit_count() % 2 == 0 for a in rows_quad for b in rows_affine)
    counts = Counter(len(c) for c in CIRCUITS)
    assert counts == {4: 140, 6: 448}
    good = 0
    circuit_masks = [sum(1 << x for x in c) for c in CIRCUITS]
    for omitted in range(65536):
        missing = [x for x in range(16) if (omitted >> x) & 1]
        observed = [x for x in range(16) if not (omitted >> x) & 1]
        a = evaluation_rank(observed) == 11
        b = affine_independent(missing)
        c = not any(omitted & mask == mask for mask in circuit_masks)
        assert a == b == c
        good += a
    graphs = [g for u in range(4) for v in range(4) if u != v for g in family48(u, v)]
    assert len(set(graphs)) == 96
    pair_costs = Counter()
    for g, h in combinations(graphs, 2):
        q = pair_final(g, h, (0, 1))
        assert final_circuit_succeeds((g, h), (0, 1), q)
        pair_costs[len(q)] += 1
    return dict(affine_check_rank=5, quadratic_evaluation_rank=11,
                minimal_missing_circuits=dict(sorted(counts.items())),
                missing_patterns_checked=65536, full_rank_patterns=good,
                support_pairs_checked=4560, optimum_pair_query_histogram=dict(sorted(pair_costs.items())),
                arithmetic='integer and GF(2) only',
                final_criterion='rank 11 on every candidate graph; binary support separation follows automatically')

if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
