"""Verify the six-map coset bound by exact enumeration of the last cell."""
from collections import Counter
from itertools import combinations, permutations
import json

frame = [0, 1, 2, 4, 8]
triangle = (0, 1, 2)
common = (4, 8)

def affine(frame_map, x):
    z = frame_map[0]
    for i in range(4):
        if x & (1 << i):
            z ^= frame_map[0] ^ frame_map[i+1]
    return z

def evaluation(x):
    row = 1 | (x << 1)
    for k, (i, j) in enumerate(combinations(range(4), 2), 5):
        row |= ((x >> i) & (x >> j) & 1) << k
    return row

def rank(points):
    basis = {}
    for x in points:
        v = evaluation(x)
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)

graphs = [tuple(affine(ys + common, x) for x in range(16)) for ys in permutations(triangle)]
fixed = {x for x in range(16) if len({g[x] for g in graphs}) == 1}
assert len(fixed) == 4 and rank(fixed) == 4
for x in set(range(16)) - fixed:
    assert sorted(Counter(g[x] for g in graphs).values()) == [2,2,2]

hist = Counter()
for x in set(range(16)) - set(frame):
    for y in range(16):
        if x in fixed:
            live = graphs
            hits = {4,8} | ({x} if graphs[0][x] == y else set())
        else:
            live = [g for g in graphs if g[x] != y]
            hits = {4,8}
        r = rank(hits)
        deficit = 11-r
        shared = 4-r
        # All maps need deficit independent measurements; common locations
        # contribute at most shared to each, others reach at most two maps.
        n = shared + (len(live)*(deficit-shared)+1)//2
        assert n >= 16
        hist[n] += 1
print(json.dumps({'cases':sum(hist.values()),'lower_bound_histogram':dict(sorted(hist.items()))}))
