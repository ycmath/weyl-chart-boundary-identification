"""Recount all circuit witnesses directly in affine-frame coordinates; audit all dependent hole profiles."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json
import numpy as np
from audit_frame82 import read_rows


def prediction_table(P, d):
    plane = [i for i in range(16) if P >> i & 1]
    first, second = plane[0], plane[0] ^ d
    assert second != first and second in plane
    third = next(k for k in plane if k not in (first, second))
    index, predictions = [], []
    for u, v in product(range(16), repeat=2):
        frame = (u, v, first, second, third)
        images = [0]
        for y in frame:
            images += [val ^ y for val in images]
        odd = [b for b in range(32) if b.bit_count() % 2]
        if len({images[b] for b in odd}) != 16:
            continue
        assert images[1 ^ 4 ^ 8] == u ^ d
        index.append(u)
        predictions.append([16*j + images[b] for j, b in enumerate(odd) if b & 3])
    return np.array(index), np.array(predictions)


def main():
    table = read_rows('dependent.tsv')
    cache, counts, least, mass = {}, Counter(), {}, Counter()
    witness = read_rows('dependent_witnesses.tsv')
    for r in witness:
        A, B, P, d = (r[k] for k in ('A', 'B', 'plane', 'd'))
        key = A.bit_count(), B.bit_count()
        counts[key] += 1
        mass[key] += r['mass']
        if not P:
            assert r['needed'] == 0
            least[key] = 0
            continue
        if (P, d) not in cache:
            cache[P, d] = prediction_table(P, d)
        u, truth = cache[P, d]
        cand = truth[((A >> u) & (B >> (u ^ d)) & 1).astype(bool)]
        assert len(cand) > 0 and len(cand) % 8 == 0
        totals = np.sort(np.bincount(cand.ravel(), minlength=256))[::-1].cumsum()
        width = max(32, int(np.searchsorted(totals, 7*len(cand))) + 1)
        assert width == r['needed']
        least[key] = min(width, least.get(key, 257))
    for r in table:
        key = r['a'], r['b']
        assert (least[key], counts[key], mass[key]) == (r['pair_bound'], r['orbits'], r['labelled_pairs'])
        assert mass[key] == comb(16, r['a'])*comb(16, r['b'])
    independent = {(r['a'], r['b']): r['pair_bound'] for r in read_rows('frame82.tsv')}
    covered = 0
    for c in range(17):
        for h in combinations_with_replacement(range(17), 4):
            s = c + sum(h)
            cap = max(32, independent.get((16, c), 0)-1, least.get((h[3], h[2]), 0))
            assert cap > s+1, (c, h)
            covered += 1
    support_shapes = Counter()
    for columns in combinations(range(16), 5):
        four_cycles = sum((a ^ b ^ c ^ d) == 0 for a, b, c, d in combinations(columns, 4))
        support_shapes[four_cycles] += 1
    assert support_shapes == {0: 2688, 1: 1680}
    print(json.dumps(dict(witnesses=len(witness), size_pairs=len(least),
                          normalized_hole_profiles=covered, empty_exceptions=0,
                          five_column_shapes={'affine_frame': 2688, 'four_circuit_plus_one': 1680}),
                     indent=2))


if __name__ == '__main__':
    main()
