"""Replay all marked-incidence rows on actual 82-query two-batch protocols."""
from collections import Counter
from pathlib import Path
import json
import sys

import numpy as np

# Supports both the development tree and the archival layout.
here = Path(__file__).resolve()
sources = [a / sub for a in here.parents for sub in ('.', 'global', 'dec7_main/global', 'followup/global', 'q4/global', 'latest/global')]
module_dir = next(p for p in sources if (p / 'point_lp.py').exists())
sys.path.insert(0, str(module_dir))
from point_lp import make, orbit_reps, representatives
from rank_oracle import permutations


def outside_type_table(G):
    group = G[G[:, 0] == 0]
    bit = 1 << group.astype(np.int64)
    types = np.full(65536, -1, dtype=int)
    for i, z in enumerate(representatives(0)):
        pts = [x for x in range(1, 16) if z >> x & 1]
        types[bit[:, pts].sum(axis=1)] = i
    assert np.all(types[::2] >= 0)
    return types


def all_type_table():
    masks = np.arange(65536, dtype=np.int64)
    perms = [[x ^ 1 for x in range(16)],
             [(x >> 1) | ((x & 1) << 3) for x in range(16)],
             [x ^ int(bool(x & 2)) for x in range(16)],
             [(x & 12) | ((x & 1) << 1) | ((x & 2) >> 1) for x in range(16)]]
    moves = np.array([sum(((masks >> i) & 1) << p[i] for i in range(16)) for p in perms])
    types = np.full(65536, -1, dtype=int)
    for z in map(int, orbit_reps()):
        todo = {z}
        while todo:
            nodes = np.array(sorted(todo))
            types[nodes] = z
            next_nodes = np.unique(moves[:, nodes])
            todo = set(next_nodes[types[next_nodes] < 0])
    assert np.all(types >= 0)
    return types


def verify(omits, G, all_types, outside_types):
    board = np.zeros((16, 16), dtype=bool)
    board[[0, 1, 2, 4, 8], omits:] = True
    p = int(board.sum())
    N = len(G)
    hit = board[np.arange(16), G]
    Z = hit.astype(np.int64) @ (1 << np.arange(16))
    entries = Counter()
    for z, n in zip(*np.unique(all_types[Z], return_counts=True)):
        entries['u', int(z)] = int(n)
    row, col = board.sum(axis=1), board.sum(axis=0)
    for x in range(16):
        for y in range(16):
            a, c = sorted((int(row[x]), int(col[y])))
            entries['e', int(board[x, y]), a, c] += N
        zvals, inverse = np.unique(Z, return_inverse=True)
        converted = [sum(1 << (t ^ x) for t in range(16) if t != x and int(z) >> t & 1) for z in zvals]
        ii = outside_types[converted][inverse]
        s = row[x] + col[G[:, x]]
        encoded = 65536 * hit[:, x].astype(np.int64) + 256*s + ii
        for k, n in zip(*np.unique(encoded, return_counts=True)):
            d, rem = divmod(int(k), 65536)
            degree, t = divmod(rem, 256)
            entries['w', d, degree, t] += 16*int(n)
    A, rhs, labels, keys = make(p, 82)
    allowed = set(keys)
    assert all(v == 0 or k in allowed for k, v in entries.items())
    vec = np.array([entries[k] for k in keys], dtype=np.int64)
    slack = N * rhs - A @ vec
    assert np.all(slack >= 0), [labels[i] for i in np.flatnonzero(slack < 0)[:5]]
    for t, expected in [('u',N),('e',256*N),('w',256*N)]:
        assert sum(v for k,v in entries.items() if k[0] == t) == expected
    return dict(first=p, second=82-p, maps=N, rows=A.shape[0], variables=A.shape[1],
                negative_slacks=int(np.sum(slack < 0)), tight=int(np.sum(slack == 0)))


if __name__ == '__main__':
    G = permutations()
    all_types = all_type_table()
    outside_types = outside_type_table(G)
    print(json.dumps([verify(i, G, all_types, outside_types) for i in (2, 1)], indent=2))
