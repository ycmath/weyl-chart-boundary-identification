"""Unconditional first50 remaining cases, using the proved joint-final lemmas."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
import json

ASSIGNMENTS = [(u, v, u ^ v) for u in range(5) for v in range(3) if u != v]

def family(u, v):
    images = [u]
    for direction in (u ^ 5, u ^ 8, u ^ v):
        images += [y ^ direction for y in images]
    return [tuple(images + [y ^ u ^ last for y in images])
            for last in range(16) if last not in images]

def components(left, right):
    neighbors = [{8+j for j, h in enumerate(right)
                  if any(g[x] == h[x] for x in range(8, 16))} for g in left]
    neighbors += [{i for i in range(8) if 8+j in neighbors[i]} for j in range(8)]
    remaining = set(range(16))
    sizes = []
    while remaining:
        part = set()
        stack = [min(remaining)]
        while stack:
            x = stack.pop()
            if x in part:
                continue
            part.add(x)
            stack.extend(neighbors[x] - part)
        remaining -= part
        sizes.append(len(part))
    return tuple(sorted(sizes))

def main():
    groups = [family(u, v) for u, v, delta in ASSIGNMENTS]
    maps = [g for group in groups for g in group]
    assert len(set(maps)) == 96
    assert all(sorted(g) == list(range(16)) for g in maps)
    maximum = []
    for inputs in (range(8), range(8, 16)):
        counts = [sum(g[x] == y for g in maps) for x in inputs for y in range(16)]
        maximum.append(max(n for n in counts if n < 96))
    assert maximum == [32, 9]
    pairs = {(i, j): components(groups[i], groups[j]) for i, j in combinations(range(12), 2)}
    histogram = Counter(pairs.values())
    assert histogram == {(2,)*8:29, (4,)*4:35, (8,8):2}
    cases = [(a, b) for a in range(29) for b in range(113)
             if 9*b >= 84 and 64*a+87*b <= 1152 and 33*a+10*b >= 190]
    assert cases == [(3,10),(3,11),(4,10)]
    results = []
    for a, b in cases:
        count = 0
        rejections = Counter()
        for selected in combinations_with_replacement(range(14), a):
            multiplicity = Counter(selected)
            if max(multiplicity.values()) > 2:
                continue
            count += 1
            signatures = defaultdict(list)
            hits = []
            for i, (u, v, delta) in enumerate(ASSIGNMENTS):
                signature = tuple(j for j in (u,5+v,7+delta) if multiplicity[j])
                signatures[signature].append(i)
                hits.append(sum(multiplicity[j] for j in signature))
            if any(h < a+b-13 for h in hits):
                rejections['insufficient_positive_answers'] += 1
                continue
            # For n vertices in one component, at least ceil(2n/3)
            # queries are needed when all signatures are nonzero and weight-one
            # signatures are unique; higher-weight collisions are allowed. At most one vertex
            # across all components may have the zero signature.
            for active,ids in signatures.items():
                if len(ids)>1:
                    inside_hits=sum(multiplicity[j] for j in active)
                    assert inside_hits<=2
                    assert 15-(2+inside_hits+1)>21-a-b
            bad = any(sum((2*n+2)//3 for n in pairs[min(i,j),max(i,j)])-1 > b
                      for ids in signatures.values() for i,j in combinations(ids,2))
            assert bad, (a,b,list(selected))
            rejections['extension_pair_components'] += 1
        results.append(dict(inside=a,outside=b,patterns=count,rejections=dict(sorted(rejections.items()))))
    return dict(first_cells=50,first_positive={'1':5,'2':8},candidate_supports=96,
                query_incidence_maxima=maximum,
                compatibility_components={'eight_pairs':29,'four_squares':35,'two_size8_components':2},
                cases=results,survivors=0,
                conclusion='Total 71 is impossible even with joint final support and phase recovery.',
                final_joint_support_phase_recovery='included in the proved lower bound')

if __name__ == '__main__':
    print(json.dumps(main(),indent=2))
