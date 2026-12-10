"""Exact finite certificates for the fixed-first46 no-71 theorem.

Python 3 standard library only.  The mathematical inequalities and their
observation-closed scope are proved in ../theory/FIRST46_KO.md.
No optimiser, floating point arithmetic, or search timeout is used.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb
import json


def affine(frame):
    offset = frame[0]
    columns = [offset ^ y for y in frame[1:]]
    return tuple(offset ^ xor_columns(columns, x) for x in range(16))


def xor_columns(columns, x):
    result = 0
    for bit, column in enumerate(columns):
        if (x >> bit) & 1:
            result ^= column
    return result


def hamming_mass(m, population=384):
    left = population
    total = 0
    profile = []
    for t in range(m + 1):
        cap = (0 if t < m - 15 else
               1 if t < m - 11 else
               2 if t < m - 8 else population)
        take = min(left, comb(m, t) * cap)
        total += t * take
        left -= take
        if take:
            profile.append([t, take])
        if left == 0:
            return total, profile
    raise AssertionError("Insufficient signature capacity")


def run():
    first = {(x, y) for x in (0, 1, 2, 4) for y in range(4, 16)}
    first -= {(0, 4), (1, 4)}
    assert len(first) == 46
    families = []
    for u, v, w in product(range(5), range(5), range(4)):
        extensions = [affine((u, v, 8, w, z)) for z in range(16)]
        extensions = [g for g in extensions if len(set(g)) == 16]
        if extensions:
            families.append(extensions)
    assert len(families) == 48
    assert all(len(family) == 8 for family in families)
    graphs = [g for family in families for g in family]
    assert len(set(graphs)) == 384
    assert all({(x, y) for x, y in first if g[x] == y} == {(2, 8)}
               for g in graphs)

    inside = [(x, y) for x in range(8) for y in range(16)
              if (x, y) not in first and any(g[x] == y for g in graphs)]
    outside = [(x, y) for x in range(8, 16) for y in range(16)
               if any(g[x] == y for g in graphs)]
    assert len(inside) == 42 and len(outside) == 120
    assert max(sum(g[x] == y for g in graphs) for x, y in inside) == 96
    assert max(sum(g[x] == y for g in graphs) for x, y in outside) == 40

    by_image = defaultdict(list)
    for index, family in enumerate(families):
        by_image[tuple(sorted(family[0][:8]))].append(index)
    hyperplanes = []
    for v in (1, 2, 3):
        output_h = tuple(sorted({a ^ b ^ c for a in (0, 4)
                                for b in (0, 8) for c in (0, v)}))
        indices = by_image[output_h]
        assert len(indices) == 4
        degrees = [sum(families[i][0][x] == y for i in indices)
                   for x, y in inside]
        histogram = dict(sorted(Counter(degrees).items()))
        assert histogram == {0: 25, 1: 8, 2: 8, 4: 1}
        # For every number a of inside queries, the best possible total
        # incidence on these four restrictions is at most 2*a + 2.
        ordered = sorted(degrees, reverse=True)
        for a in range(1, len(inside) + 1):
            assert sum(ordered[:a]) <= 2 * a + 2
        hyperplanes.append(dict(output_hyperplane=output_h,
                                restrictions=indices,
                                degree_histogram=histogram))
    assert set().union(*(set(h['output_hyperplane']) for h in hyperplanes)) == set(range(16))
    assert max(sum(y not in h['output_hyperplane'] for h in hyperplanes)
               for y in range(16)) == 2

    feasible = []
    for a in range(43):
        for b in range(121):
            phase_ok = 36 * a + 43 * b <= 720
            cover_ok = 3 * ((13 + b + a // 2 + 3) // 4) <= 2 * b
            if phase_ok and cover_ok:
                feasible.append((a, b))
    assert len(feasible) == 36
    assert min(b for a, b in feasible) == 9
    assert {a + b for a, b in feasible} == set(range(9, 18))
    expected_mass = [382, 744, 992, 969, 967, 1030, 1014, 1000, 1016]
    expected_capacity = [360, 456, 552, 648, 744, 840, 824, 920, 1016]
    table = []
    survivors = []
    for m in range(9, 18):
        minimum, profile = hamming_mass(m)
        maximum, best_a, best_b = max((96 * a + 40 * b, a, b)
                                    for a, b in feasible if a + b == m)
        assert minimum == expected_mass[m - 9]
        assert maximum == expected_capacity[m - 9]
        table.append(dict(middle_queries=m, minimum_hits=minimum,
                          maximum_hits=maximum, maximizing_pair=[best_a, best_b],
                          minimum_weight_profile=profile))
        survivors.extend((a, b) for a, b in feasible
                         if a + b == m and 96 * a + 40 * b >= minimum)
    assert survivors == [(6, 11)]
    assert hamming_mass(17) == (1016, [[2, 136], [3, 248]])
    assert comb(17, 2) == 136
    assert 11 > len({x for x, y in outside}) == 8
    return dict(status='passed', first_cells=46, first_positive=[2, 8],
                compatible_supports=384, restrictions=48,
                extensions_per_restriction=8,
                useful_inside_cells=len(inside), useful_outside_cells=len(outside),
                max_inside_cell_incidence=96, max_outside_cell_incidence=40,
                covering_hyperplanes=hyperplanes,
                necessary_inequalities=['36*a + 43*b <= 720',
                    '3*ceil((13+b+floor(a/2))/4) <= 2*b'],
                feasible_integer_pairs=feasible, feasible_integer_pair_count=len(feasible),
                hamming_table=table, remaining_pair=[6, 11],
                final_contradiction='All 136 weight-two signatures would be required, but 11 outside queries use only eight inputs.',
                theorem='This fixed first46 mask cannot achieve total71 in three batches, even with joint final recovery.',
                scope='The 18-r triple bound is used only for actual observation-closed support families.',
                global_three_batch_interval=[71, 72])


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
