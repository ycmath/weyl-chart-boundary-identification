#!/usr/bin/env python3
"""Finite proof of the two-batch lower bound 32 for three-bit affine graphs.

Usage: python3 endpoint_lower32.py [--output lower32.json]
Python standard library plus a C++17 compiler. The separate search engine
checks positive clauses on seven finite domains. All arithmetic is integral.
"""
from __future__ import annotations
import argparse
import itertools
import json
import os
import subprocess
import tempfile
from pathlib import Path

N = 8
BUDGET = 31
DIRECTIONS = range(1, N)
GRID = (1 << 64) - 1


def cell(x, y):
    return 1 << (N * x + y)


RINGS = [sum(cell(x, x ^ a) for x in range(N)) for a in range(N)]
DIAGONAL = RINGS[0]


def affine_maps():
    for a, b, c in itertools.permutations(DIRECTIONS, 3):
        if c == a ^ b:
            continue
        for shift in range(N):
            yield tuple(shift ^ (a if x & 1 else 0) ^ (b if x & 2 else 0)
                        ^ (c if x & 4 else 0) for x in range(N))


MAPS = list(affine_maps())
GRAPHS = [sum(cell(x, y) for x, y in enumerate(g)) for g in MAPS]
assert len(set(GRAPHS)) == 1344


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def first_hits(h):
    return sum(cell(x, x) for x in range(h))


def directional_options(budget):
    for touched in range(5):
        for edges in range(touched, 2*touched+1):
            # A transvection on two untouched pairs stays in the minimum fiber.
            extra = 7-2*touched if touched <= 2 else 0
            excess = edges + extra - 3
            if excess <= budget-28:
                yield edges, touched, excess


def normalized_profiles(p, h, budget):
    """Quotient by affine relabeling preserving the diagonal hits as a set."""
    hit_set = set(range(h))
    group = {tuple(g[a] ^ g[0] for a in DIRECTIONS)
             for g in MAPS if {g[x] for x in hit_set} == hit_set}
    diffs = {x ^ y for x, y in itertools.combinations(hit_set, 2)}
    options = list(directional_options(budget))
    seen = set()
    result = []

    def extend(chosen, available_excess, edges):
        if len(chosen) < 7:
            for opt in options:
                if opt[2] <= available_excess:
                    extend(chosen+[opt], available_excess-opt[2], edges+opt[0])
            return
        if edges != p-h or tuple(chosen) in seen:
            return
        for perm in group:
            transformed = [None]*7
            for a in DIRECTIONS:
                transformed[perm[a-1]-1] = chosen[a-1]
            seen.add(tuple(transformed))
        # Two diagonal hits on the same regular pair can be removed
        # by a transvection at a net loss of at least one first hit.
        if all(chosen[a-1][2] > 0 for a in diffs):
            result.append(tuple(chosen))

    extend([], budget-28, 0)
    return result


def directional_domain(h, a, opt):
    edges, touched, _ = opt
    hits = set(range(h))
    pairs = [x for x in range(N) if x < (x ^ a)]
    result = []
    for starts in itertools.combinations(range(N), edges):
        marked = set(starts)
        if len({min(x, x ^ a) for x in marked}) != touched:
            continue
        for u, v in itertools.combinations(pairs, 2):
            switched = {u, u ^ a, v, v ^ a}
            if len(marked & switched) < len(hits & switched):
                break
        else:
            result.append(sum(cell(x, x ^ a) for x in marked))
    return result


def witnesses():
    """Return (varying cells, common cells, required measured cells) triples."""
    for normal in DIRECTIONS:
        for offset in range(2):
            plane = sum(255 << (8*x) for x in range(N)
                        if (normal & x).bit_count() % 2 == offset)
            groups = {}
            for graph in GRAPHS:
                groups.setdefault(graph & plane, []).append(graph)
            for common, group in groups.items():
                assert len(group) == 4 and common.bit_count() == 4
                for count in (2, 3, 4):
                    for sample in itertools.combinations(group, count):
                        varying = 0
                        for graph in sample:
                            varying |= graph ^ common
                        assert varying.bit_count() == 4*count
                        yield varying, common, 4+3*count
    # This restricted list of additional pairs is sufficient for UNSAT.
    # Using more pairs only adds valid constraints.
    for i, left in enumerate(GRAPHS):
        for right in GRAPHS[:i]:
            common = left & right
            if common.bit_count() == 4:
                continue
            union = left | right
            if sum(bool(union & RINGS[a]) for a in DIRECTIONS) <= 4:
                yield left ^ right, common, 14-common.bit_count()


def require_at_least(clauses, alternative, pool, count):
    """If alternative is missed, at least count bits of pool must be selected."""
    if count <= 0:
        return
    size = pool.bit_count()
    if size < count:
        clauses.add(alternative)
        return
    for subset in itertools.combinations(bits(pool), size-count+1):
        clauses.add(alternative | sum(subset))


def make_clauses(p, h, budget, families):
    hits = first_hits(h)
    clauses = set()
    for varying, common, need_total in families:
        if varying & hits:
            continue
        require_at_least(clauses, varying & ~DIAGONAL, common & ~DIAGONAL,
                         p+need_total-budget-(common & hits).bit_count())
    for g in GRAPHS:
        seen = (g & hits).bit_count()
        require_at_least(clauses, 0, g & ~DIAGONAL, h-seen)
        if seen == h and 7-(g & DIAGONAL).bit_count() > budget-(p-h)-7:
            # If g had identical first answers to the diagonal, it would
            # require too many extra true negatives relative to the diagonal.
            clauses.add(g & ~DIAGONAL)
    return sorted(clauses)


def positive_control(families):
    # A known four-column basis, omitting the same single output in each.
    occupied = sum(cell(x,y) for x in (0,1,2,4) for y in range(8) if y != 4)
    p, h, budget = 28, 3, 32
    assert occupied & DIAGONAL == first_hits(h)
    assert min((occupied & g).bit_count() for g in GRAPHS) == h
    rings = occupied & ~DIAGONAL
    labels = []
    for a in DIRECTIONS:
        component = occupied & RINGS[a]
        starts = [x for x in range(N) if component & cell(x,x^a)]
        touched = len({min(x, x ^ a) for x in starts})
        edges = len(starts)
        excess = edges + (7-2*touched if touched <= 2 else 0) - 3
        opt = edges, touched, excess
        assert component in directional_domain(h, a, opt)
        labels.append(opt)
    assert sum(x[2] for x in labels) <= budget-28
    canonical = normalized_profiles(p,h,budget)
    stabilizer = [g for g in MAPS if {g[x] for x in range(h)} == set(range(h))]
    assert any(all(prof[(g[a]^g[0])-1] == labels[a-1] for a in DIRECTIONS)
               for prof in canonical for g in stabilizer)
    clauses = make_clauses(p, h, budget, families)
    assert all(clause & rings for clause in clauses)
    return dict(budget=budget, first=p, min_hits=h, checked_clauses=len(clauses),
                all_clauses_pass=True, all_domains_pass=True, profile_covered=True)


def call_engine(exe, path, domains, clauses):
    with path.open('w') as out:
        print(len(clauses), *clauses, file=out)
        print(len(domains), file=out)
        for profile in domains:
            for component in profile:
                print(len(component), *component, file=out)
    raw = subprocess.check_output([str(exe), str(path)], text=True).strip()
    return json.loads(raw)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    families = list(witnesses())
    records = []
    with tempfile.TemporaryDirectory(prefix='endpoint32_') as name:
        temp = Path(name)
        exe = temp / 'proof_search'
        source = Path(__file__).with_name('endpoint_domain_search.cpp')
        subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',str(source),
                        '-o',str(exe)],check=True)
        for h in range(5):
            for p in range(19, 29):
                profiles = normalized_profiles(p,h,BUDGET)
                domains = []
                for profile in profiles:
                    parts = [directional_domain(h,a,profile[a-1]) for a in DIRECTIONS]
                    if all(parts):
                        domains.append(parts)
                if not domains:
                    continue
                clauses = make_clauses(p,h,BUDGET,families)
                receipt = call_engine(exe,temp/'input.txt',domains,clauses)
                assert receipt['surviving_leaves'] == 0
                records.append(dict(first=p, min_hits=h, profiles=len(domains),
                                    clauses=len(clauses), **receipt))
    result = dict(assumed_budget=BUDGET, maps=len(MAPS), chart_count=len(MAPS)*128,
                  obstructions_enumerated=len(families), positive_control=positive_control(families),
                  strata=records, nonempty_strata=len(records),
                  profiles=sum(r['profiles'] for r in records),
                  dfs_nodes=sum(sum(r['nodes_by_level']) for r in records),
                  feasible_leaves=sum(r['surviving_leaves'] for r in records))
    assert result['profiles'] == 88 and result['nonempty_strata'] == 17
    encoded = json.dumps(result,indent=2)+'\n'
    if args.output:
        args.output.write_text(encoded)
    else:
        print(encoded,end='')

if __name__=='__main__':
    main()
