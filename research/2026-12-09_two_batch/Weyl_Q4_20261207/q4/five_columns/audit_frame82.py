"""Independent CPU audit of every incidence witness using the full coordinate truth tables.
Requires NumPy. No orbit reduction or the three-marginal formula is used for this check.
"""
import csv
from collections import Counter
from itertools import product
import json
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent


def read_rows(name):
    with (HERE / name).open() as f:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f, delimiter='\t')]


def prediction_table(P):
    # Fix one output affine basis of P. The last three fixed signs are free.
    fixed = [i for i in range(16) if P >> i & 1][:3]
    index, predictions = [], []
    for u, v in product(range(16), repeat=2):
        frame = (u, v, *fixed)
        images = [0]
        for t in frame:
            images += [y ^ t for y in images]
        idx = [b for b in range(32) if b.bit_count() % 2]
        if len({images[b] for b in idx}) != 16:
            continue
        index.append((u, v))
        predictions.append([16*k + images[b] for k, b in enumerate(idx) if b not in (4, 8, 16)])
    return np.array(index).T, np.array(predictions)


def main():
    table = read_rows('frame82.tsv')
    witnesses = read_rows('frame82_witnesses.tsv')
    cache, least = {}, {}
    counts, mass = Counter(), Counter()
    for r in witnesses:
        A, B, P = r['A'], r['B'], r['plane']
        key = A.bit_count(), B.bit_count()
        counts[key] += 1
        mass[key] += r['mass']
        if P == 0:
            # A zero bound is valid without choosing a graph.
            assert r['needed'] == 0
            least[key] = 0
            continue
        if P not in cache:
            cache[P] = prediction_table(P)
        (u, v), pred = cache[P]
        cand = pred[((A >> u) & 1).astype(bool) & ((B >> v) & 1).astype(bool)]
        assert len(cand) > 0
        freq = np.bincount(cand.ravel(), minlength=256)
        partial = np.sort(freq)[::-1].cumsum()
        width = int(np.searchsorted(partial, 8*len(cand))) + 1
        assert width == r['needed'], r
        least[key] = min(least.get(key, 257), width)
    for row in table:
        key = row['a'], row['b']
        assert (least[key], counts[key], mass[key]) == (
            row['pair_bound'], row['orbits'], row['labelled_pairs'])
    print(json.dumps(dict(independently_audited_witnesses=len(witnesses),
                          size_pairs=len(table), zero_width=sum(r['needed']==0 for r in witnesses),
                          used_output_planes=len(cache)), indent=2))


if __name__ == '__main__':
    main()
