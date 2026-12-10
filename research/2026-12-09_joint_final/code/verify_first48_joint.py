"""Remaining first48 cases for the unconditional joint-final 71 lower bound.

The exterior-count and low-weight uniqueness lemmas are established in
LOW_OUTSIDE_KO.md and PROOF_JOINT_KO.md and audited by the companion scripts.
No support-resolved-after-middle assumption is used here.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
import json

ASSIGNMENTS = [(u, v, u ^ v) for u in range(4) for v in range(4) if u != v]

def maps_for(u, v):
    directions = [12, 4 ^ u, 4 ^ v]
    image = [4]
    for a in directions:
        image += [x ^ a for x in image]
    result = []
    for last in range(16):
        if last in image:
            continue
        result.append(tuple(image + [x ^ 4 ^ last for x in image]))
    assert len(result) == 8
    assert all(sorted(g) == list(range(16)) for g in result)
    return result

def pair_components(left, right):
    edges = [{8 + j for j, b in enumerate(right)
              if any(a[x] == b[x] for x in range(8, 16))} for a in left]
    edges += [{i for i in range(8) if 8 + j in edges[i]} for j in range(8)]
    seen = set()
    sizes = []
    for start in range(16):
        if start in seen:
            continue
        pending = [start]
        part = set()
        while pending:
            vertex = pending.pop()
            if vertex in part:
                continue
            part.add(vertex)
            pending.extend(edges[vertex] - part)
        seen.update(part)
        sizes.append(len(part))
    result = tuple(sorted(sizes))
    expected_degree = 1 if result == (2,) * 8 else 2
    assert all(len(neighbors) == expected_degree for neighbors in edges)
    return result

def main():
    families = [maps_for(u, v) for u, v, delta in ASSIGNMENTS]
    all_maps = [g for family in families for g in family]
    assert len(set(all_maps)) == 96
    inside = [(x, y) for x in range(8) for y in range(16)
              if x not in (0, 1) and any(g[x] == y for g in all_maps)]
    outside = [(x, y) for x in range(8, 16) for y in range(16)
               if any(g[x] == y for g in all_maps)]
    assert len(inside) == 22 and len(outside) == 112
    assert max(sum(g[x] == y for g in all_maps) for x, y in inside) == 32
    assert max(sum(g[x] == y for g in all_maps) for x, y in outside) == 8
    components = {(i, j): pair_components(families[i], families[j])
                  for i, j in combinations(range(12), 2)}
    component_histogram = Counter(components.values())
    assert component_histogram == {(2,) * 8: 36, (4,) * 4: 30}
    cases = []
    survivors = []
    for inside_count in range(23):
        for outside_count in range(113):
            if outside_count < 11:
                continue
            if 8 * inside_count + 11 * outside_count > 168:
                continue
            if 33 * inside_count + 9 * outside_count < 190:
                continue
            cases.append((inside_count, outside_count))
    assert cases == [(3, 11), (3, 12), (3, 13), (4, 11), (4, 12), (5, 11)]
    results = []
    for a, b in cases:
        tested = 0
        reasons = Counter()
        for chosen in combinations_with_replacement(range(11), a):
            multiplicity = Counter(chosen)
            if max(multiplicity.values()) > 2:
                continue
            tested += 1
            counts = [multiplicity[i] for i in range(11)]
            need = a + b - 14
            groups = defaultdict(list)
            hit_counts = []
            for i, (u, v, delta) in enumerate(ASSIGNMENTS):
                active = tuple(k for k in (u, 4 + v, 7 + delta) if counts[k])
                groups[active].append(i)
                hit_counts.append(sum(counts[k] for k in active))
            # Every family has eight disjoint exterior graphs. With b <= 13,
            # some extension has at most one exterior hit.
            if any(n < need - 1 for n in hit_counts):
                reasons['insufficient_positive_answers'] += 1
                continue
            reason = None
            for active, ids in groups.items():
                n = sum(counts[k] for k in active)
                lower_hits = max(0, need - n)
                if len(ids)>1:
                    assert n<=2
                    assert 15-(2+n+1)>23-a-b  # Exterior 0/1 collisions are impossible.
                if any(components[min(i, j), max(i, j)] == (2,) * 8
                       for i, j in combinations(ids, 2)) and b < 15:
                    reason = 'eight_disjoint_pairs_need_fifteen'
                    break
                if len(ids) > 1 and lower_hits >= 1 and b < 12:
                    reason = 'four_squares_need_twelve_with_no_zero'
                    break
            if reason:
                reasons[reason] += 1
            else:
                survivors.append(dict(inside=a, outside=b, multiplicities=counts))
        results.append(dict(inside=a, outside=b,patterns=tested,rejections=dict(sorted(reasons.items()))))
    assert not survivors
    return dict(candidate_supports=96,inside_addresses=22,outside_addresses=112,
                pair_components={'eight_pairs':36,'four_squares':30},cases=results,
                surviving_patterns=survivors,
                conclusion='This opening requires total at least 72 even with joint final support and phase recovery.',
                final_joint_support_phase_recovery='included in the proved lower bound')

if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
