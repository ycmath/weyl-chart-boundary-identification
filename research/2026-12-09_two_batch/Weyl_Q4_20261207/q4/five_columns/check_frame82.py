"""Audit the tabulated incidence bounds and the one-hole-column inequalities."""
import csv
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
with (HERE / 'frame82.tsv').open() as f:
    rows = list(csv.DictReader(f, delimiter='\t'))
rows = [{key: int(val) for key, val in row.items()} for row in rows]
cross = {(r['a'], r['b']): r['pair_bound'] for r in rows}
assert len(rows) == len(cross) == 136
assert all(r['labelled_pairs'] == comb(16, r['a']) * comb(16, r['b']) for r in rows)

hyperplanes = [sum(1 << x for x in range(16) if (x & z).bit_count() % 2 == u)
               for z in range(1, 16) for u in (0, 1)]
min_load = [16]*17
for H in range(1 << 16):
    a = H.bit_count()
    min_load[a] = min(min_load[a], max((H & T).bit_count() for T in hyperplanes))
uncovered = []
for sizes in combinations_with_replacement(range(17), 5):
    s = sum(sizes)
    a, b = sizes[-1], sizes[-2]
    avg = max(0, 11 - (80 - s)//16)
    star = 3 + 4*min_load[a] if a else 0
    pair = cross.get((a, b), 0)
    if max(avg, star, pair) <= s + 1:
        uncovered.append(sizes)
assert uncovered == [(2, 2, 2, 2, 2)]
print(json.dumps(dict(orbit_total=sum(r['orbits'] for r in rows),
                      labelled_mask_pairs=sum(r['labelled_pairs'] for r in rows),
                      positive_size_pairs=len(rows), hole_profiles=comb(21, 5),
                      min_max_hyperplane=min_load, manual_case=uncovered), indent=2))
