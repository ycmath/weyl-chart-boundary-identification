"""Exact replay of the geometric constructions in SIX_COLUMNS.md, Python 3.10+."""
from collections import Counter
from itertools import combinations
import json
import random

V = tuple(range(16))
RNG = random.Random(2026120542)


def parity(x):
    return x.bit_count() & 1


def span(basis):
    s = [0]
    for v in basis:
        s += [x ^ v for x in s]
    return s


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def quadratic_row(x):
    return (1 | (x << 1) |
            sum((1 << (5 + i)) for i, (a, b) in enumerate(combinations(range(4), 2))
                if (x >> a) & (x >> b) & 1))


def circuit(columns):
    if rank([16 | x for x in columns]) < 5:
        return ()
    for k in (4, 6):
        for c in combinations(columns, k):
            if rank([16 | x for x in c]) < k:
                return c
    raise AssertionError


def basis_with_first(pool, first):
    basis = [] if first is None else [first]
    for x in sorted(pool):
        if x not in span(basis):
            basis.append(x)
    assert len(basis) == 3
    return basis


def extensions(columns, pivots, targets, shift=None, anchor=None):
    """Interpolate all maps from their common hyperplane and pivot targets."""
    others = sorted(set(columns) - set(pivots))
    source_normal = next(n for n in V[1:] if len({parity(n & x) for x in others}) == 1
                         and parity(n & (pivots[0] ^ others[0])))
    x0 = others[0] if anchor is None else anchor[0]
    assert all(parity(source_normal & (p ^ x0)) == 1 for p in pivots)
    differences = [u ^ targets[0] for u in targets[1:]]
    if shift is not None:
        differences.append(shift)
    normal = next(n for n in V[1:] if all(not parity(n & v) for v in differences)
                  and (anchor is None or parity(n & (anchor[1] ^ targets[0]))))
    y0 = (next(y for y in V if parity(normal & (y ^ targets[0]))) if anchor is None
          else anchor[1])
    src = basis_with_first((v for v in V if not parity(source_normal & v)),
                           None if shift is None else pivots[0] ^ pivots[1])
    dst = basis_with_first((v for v in V if not parity(normal & v)), shift)
    linear = dict(zip(span(src), span(dst)))
    maps = [tuple((u ^ linear[x ^ pivots[0]]) if parity(source_normal & (x ^ x0))
                  else y0 ^ linear[x ^ x0] for x in V) for u in targets]
    for g in maps:
        assert len(set(g)) == 16
        assert all(g[x] ^ g[y] ^ g[0] == g[x ^ y] for x in V for y in V)
        if anchor:
            assert g[anchor[0]] == anchor[1]
    return maps


def check_family(first, maps):
    hits = [frozenset((x, y) for x, y in enumerate(g) if (x, y) in first) for g in maps]
    assert len(set(hits)) == 1
    common = [x for x in V if all(f[x] == maps[0][x] for f in maps)]
    assert len(common) == 8
    assert all(x in common or len({f[x] for f in maps}) == len(maps) for x in V)
    shared_rank = rank(quadratic_row(x) for x in common)
    hit_rank = rank(quadratic_row(x) for x, _ in hits[0])
    assert shared_rank == 7
    return shared_rank - hit_rank + (11 - shared_rank) * len(maps)


def witnesses(first, columns):
    p = len(first)
    holes = {i: set(V) - {y for x, y in first if x == i} for i in columns}
    c = circuit(columns)
    if not c:
        # All six lie in a hyperplane. Adjoin an external frame point to use the
        # same extension routine, with eight targets in an arbitrary halfspace.
        i = next(x for x in V if rank([16 | y for y in (*columns, x)]) == 5)
        fam = extensions((*columns, i), [i], list(range(8)))
        return "contained-in-hyperplane", check_family(first, fam)
    for i in set(columns) - set(c):
        for m in (3, 2):
            if len(holes[i]) >= m:
                fam = extensions(columns, [i], sorted(holes[i])[:m])
                n = check_family(first, fam)
                if p + n >= 82:
                    return "coloop-" + str(m), n
    for i, j in combinations(c, 2):
        for w in V[1:]:
            targets = sorted(u for u in holes[i] if u ^ w in holes[j])
            if len(targets) >= 3:
                fam = extensions(columns, [i, j], targets[:3], w)
                n = check_family(first, fam)
                assert n + p >= 82
                return "aligned-three", n
            for u, v in combinations(targets, 2):
                d = u ^ v
                plane = {u, v, u ^ w, v ^ w}
                anchor = next(((x, y) for x in sorted(set(columns) - {i, j})
                               for y in sorted(holes[x] - plane)), None)
                fam = extensions(columns, [i, j], [u, u ^ d], w, anchor)
                n = check_family(first, fam)
                if n + p >= 82:
                    return "aligned-two", n
    raise AssertionError((first, columns))


def six_types():
    counts = Counter()
    for cols in combinations(V, 6):
        c = circuit(cols)
        counts[len(c)] += 1
        if not c:
            assert rank([16 | x for x in cols]) == 4
        for i, j in combinations(c, 2):
            rest = set(cols) - {i, j}
            assert rank([16 | x for x in rest]) == 4
            assert rank([16 | x for x in rest | {i}]) == 5
            assert rank([16 | x for x in rest | {j}]) == 5
    return dict(sorted(counts.items()))


def check_orbit_templates():
    # After independent affine changes fix pivot input to 8, second input to 9,
    # common halfspace to {0,...,7}, first output to 0 and second target to 1.
    # Exhaust every output displacement w, every admissible common hole y,
    # every allowable 3rd target, and output sign ranks. Every possible missing
    # set or first mask is covered by the algebraic arguments, not enumerated here.
    count = Counter()
    cols = (0, 1, 2, 4, 8, 9)
    for w in V[1:]:
        fam = extensions(cols, [8, 9], [0, 1], w)
        assert all(g[9] == (g[8] ^ w) for g in fam)
        assert check_family(set(), fam) == 15
        count["pair"] += 1
        for y in set(V) - {0, 1, w, 1 ^ w}:
            f = extensions(cols, [8, 9], [0, 1], w, (2, y))
            assert all(g[2] == y and g[9] == (g[8] ^ w) for g in f)
            count["common_extra_hole"] += 1
        for u in V[2:]:
            f = extensions(cols, [8, 9], [0, 1, u], w)
            assert all(g[9] == (g[8] ^ w) for g in f)
            assert check_family(set(), f) == 19
            count["triple"] += 1
    return count


def probabilities():
    # Affine symmetry fixes 0,1 as the two pivot outputs. For a moving
    # nonpivot input, the equally weighted pairs (normal, nonzero offset)
    # take 49 values. In the shared half, (normal, common output) gives 56.
    normals = [n for n in V[1:] if not n & 1]
    moving = [sum(y in (a, a ^ 1) for n in normals for a in V[1:]
                  if not parity(n & a)) for y in V]
    common = [sum(y == z for n in normals for z in V if parity(n & z)) for y in V]
    assert moving == [7, 7] + [6] * 14 and common == [0, 0] + [4] * 14
    return dict(moving_counts_out_of_49=moving, common_counts_out_of_56=common)


def seeds():
    out = {}
    samples = 80
    for p in range(70, 75):
        hist = Counter()
        for cols in ((0, 1, 2, 3, 4, 5), (0, 1, 2, 3, 4, 8), (0, 1, 2, 4, 8, 15)):
            board = [(x, y) for x in cols for y in V]
            for _ in range(samples):
                kind, cost = witnesses(set(RNG.sample(board, p)), cols)
                assert p + cost >= 82
                hist[kind] += 1
        out[p] = dict(hist)
    return out


def main():
    for a in range(17):
        for b in range(a + 1):
            if a + b >= 19 or (a + b >= 17 and b >= 3):
                assert a * b - b > 30
    print(json.dumps(dict(six_column_counts_by_relation_size=six_types(),
                          normalized_geometry_checks=check_orbit_templates(),
                          near_frame_incidence=probabilities(),
                          seeded_board_witnesses=seeds(),
                          seed=2026120542), indent=2))


if __name__ == "__main__":
    main()
