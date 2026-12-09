#!/usr/bin/env python3
"""Exact deterministic partial-Hadamard recovery and validation, Python stdlib."""
from __future__ import annotations

import argparse
import itertools
import json
import random
from collections import Counter
from pathlib import Path


def ball(n, t):
    return [x for x in range(1 << n) if x.bit_count() <= t]


def transform(values):
    """Unnormalized Walsh-Hadamard transform of an integer vector."""
    values = list(values)
    half = 1
    while half < len(values):
        for block in range(0, len(values), 2 * half):
            for i in range(block, block + half):
                low, high = values[i], values[i + half]
                values[i], values[i + half] = low + high, low - high
        half *= 2
    return values


def interpolate(n, t, samples):
    coeff = [0] * (1 << n)
    for mask in ball(n, t):
        sub = mask
        while True:
            coeff[mask] ^= samples[sub]
            if sub == 0:
                break
            sub = (sub - 1) & mask
    for i in range(n):
        for mask in range(1 << n):
            if (1 << i) & mask:
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    return coeff


def direct_entry(m, a, phase, u, x):
    """Apply the integer H columns and signed translation, then use Weyl chart definition."""
    mixed_mask = (1 << m) - 1
    total = 0
    for s in range(1 << m):
        before_translation = (x & ~mixed_mask) | s
        after_translation = before_translation ^ a
        parity = (s & x).bit_count() + phase[before_translation]
        parity += (u & (x ^ after_translation)).bit_count()
        total += 1 - 2 * (parity % 2)
    return total


def read_batch(plan, oracle):
    assert len(plan) == len(set(plan))
    return {key: oracle(*key) for key in plan}


def first_nonzero(spectrum):
    return next(i for i, value in enumerate(spectrum) if value)


def shift_bits(q, m, values, lam, baseline):
    a = 0
    for i in range(q):
        u = 1 << i
        x = lam ^ (u & ((1 << m) - 1))
        observed = values[u, x]
        assert abs(observed) == abs(baseline)
        known = (u & x & ((1 << m) - 1)).bit_count() % 2
        bit = int(observed * baseline < 0) ^ known
        a |= bit << i
    return a


def recover(q, m, t, oracle, fixed=False):
    """Only oracle access; returns shift, phase truth table, per-batch sizes."""
    assert 0 <= m <= q and t >= 1
    p, width = q - m, 1 << m
    initial = ball(p, t if fixed else t - 1)
    plan = [(0, (z << m) | lam) for z in initial for lam in range(width)]
    if fixed:
        for i in range(q):
            u = 1 << i
            plan.extend((u, lam ^ (u & (width - 1))) for lam in range(width))
    first = read_batch(plan, oracle)
    phase_samples = {}
    spectra = {}
    for z in initial:
        spectra[z] = [first[0, (z << m) | lam] for lam in range(width)]
        inverse = transform(spectra[z])
        assert all(abs(entry) == width for entry in inverse)
        phase_samples[z] = [int(entry < 0) for entry in inverse]
    anchor = first_nonzero(spectra[0])
    baseline = spectra[0][anchor]
    if fixed:
        phases = [interpolate(p, t, {z: phase_samples[z][s] for z in initial})
                  for s in range(width)]
        truth = [phases[x % width][x >> m] for x in range(1 << q)]
        return shift_bits(q, m, first, anchor, baseline), truth, [len(plan)]
    relative = [interpolate(p, t - 1, {z: phase_samples[z][s] ^ phase_samples[z][0]
                                       for z in initial}) for s in range(width)]
    c_samples = {z: phase_samples[z][0] for z in initial}
    second_plan = []
    signs = {}
    for z in ball(p, t):
        if z in c_samples:
            continue
        relative_spectrum = transform([1 - 2 * relative[s][z] for s in range(width)])
        lam = first_nonzero(relative_spectrum)
        key = (0, (z << m) | lam)
        second_plan.append(key)
        signs[z] = key, relative_spectrum[lam]
    for i in range(q):
        u = 1 << i
        second_plan.append((u, anchor ^ (u & (width - 1))))
    assert set(plan).isdisjoint(second_plan)
    second = read_batch(second_plan, oracle)
    for z, (key, reference) in signs.items():
        assert abs(second[key]) == abs(reference)
        c_samples[z] = int(second[key] * reference < 0)
    c = interpolate(p, t, c_samples)
    truth = [relative[x % width][x >> m] ^ c[x >> m] for x in range(1 << q)]
    return shift_bits(q, m, second, anchor, baseline), truth, [len(plan), len(second_plan)]


def truth_from_packed(q, monomials, packed):
    active = [mask for i, mask in enumerate(monomials) if (packed >> i) & 1]
    return [sum(x & mask == mask for mask in active) % 2 for x in range(1 << q)]


def run_group(q, m, t, cases, mode):
    d_low, d_high = len(ball(q - m, t - 1)), len(ball(q - m, t))
    ad = ((1 << m) - 1) * d_low + d_high + q
    fixed_count = (1 << m) * (d_high + q)
    total = 0
    nonspike = 0
    batches = None
    for a, phase in cases:
        cache = {}
        def oracle(u, x):
            if (u, x) not in cache:
                cache[u, x] = direct_entry(m, a, phase, u, x)
            return cache[u, x]
        a1, phase1, batches = recover(q, m, t, oracle)
        a2, phase2, fixed = recover(q, m, t, oracle, fixed=True)
        assert (a1, phase1) == (a, phase) == (a2, phase2)
        assert sum(batches) == ad and fixed == [fixed_count]
        section0 = [oracle(0, j) for j in range(1 << m)]
        nonspike += sum(bool(v) for v in section0) > 1
        total += 1
    return dict(q=q, m=m, t=t, mode=mode, cases=total,
                adaptive=ad, fixed=fixed_count, two_batch_sizes=batches,
                cases_with_multiple_nonzero_frequencies_at_z0=nonspike)


def punctured_cover(m, p, t):
    """Enumerate equality probes; verify no cut of size L-1 covers all nonzero coefficients."""
    monomials = ball(p, t - 1)
    width = 1 << m
    assert len(monomials) * m <= 10
    end = width ** len(monomials)
    target = (1 << end) - 2
    supports = []
    for z in range(1 << p):
        values = [0] * width
        for coeff in range(end):
            value = 0
            for i, mask in enumerate(monomials):
                if mask & z == mask:
                    value ^= (coeff >> (m * i)) & (width - 1)
            values[value] |= 1 << coeff
        supports.extend(values[1:])
    supports = sorted(set(supports))
    lower = (width - 1) * len(monomials)
    no_cover_count = 0
    for family in itertools.combinations(supports, lower - 1):
        union = 0
        for h in family:
            union |= h
        assert union != target
        no_cover_count += 1
    witness = None
    for i, family in enumerate(itertools.combinations(supports, lower)):
        union = 0
        for h in family:
            union |= h
        if union == target:
            witness = i
            break
    assert witness is not None
    return dict(m=m, p=p, t=t, coefficient_vectors=end, distinct_avoiding_probes=len(supports),
                sharp_minimum=lower, all_size_L_minus_1_families=no_cover_count,
                first_size_L_witness_zero_index=witness)


def check_q2_k1():
    cells = range(16)
    rectangles = []
    for rows in itertools.combinations(range(4), 2):
        for cols in itertools.combinations(range(4), 2):
            rectangles.append(sum(1 << (4 * u + x) for u in rows for x in cols))
    def separates(queried):
        return all((queried & rect).bit_count() >= 3 for rect in rectangles)
    counts = Counter()
    for queried in range(1 << 16):
        if separates(queried):
            counts[queried.bit_count()] += 1
    assert counts == {15: 16, 16: 1}
    # Independent direct signatures of both active K2,2 blocks and their row/column signs.
    support_pairs = set()
    for rect in rectangles:
        rowset = {i // 4 for i in cells if rect & (1 << i)}
        colset = {i % 4 for i in cells if rect & (1 << i)}
        other = sum(1 << i for i in cells if i // 4 not in rowset and i % 4 not in colset)
        support_pairs.add(tuple(sorted((rect, other))))
    charts = set()
    for block_pair in support_pairs:
        phases = []
        for rect in block_pair:
            indices = [i for i in cells if rect & (1 << i)]
            phases.append([sum(1 << idx for j, idx in enumerate(indices) if (bits >> j) & 1)
                           for bits in range(16) if bits.bit_count() % 2 == 1])
        supp = block_pair[0] | block_pair[1]
        for left, right in itertools.product(*phases):
            charts.add((supp, left | right))
    assert len(charts) == 18 * 64
    for omitted_size in (1, 2):
        for missed in itertools.combinations(cells, omitted_size):
            Q = ((1 << 16) - 1) ^ sum(1 << i for i in missed)
            restriction = {(s & Q, p & Q) for s, p in charts}
            assert (len(restriction) == len(charts)) == (omitted_size == 1)
    return dict(supports=len(support_pairs), charts=len(charts), rectangles=len(rectangles),
                exact_fixed_optimum=15, passing_query_sets_by_size=dict(counts),
                query_sets_examined=1 << 16, top_level_sets_cross_checked_on_all_charts=136)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    rng = random.Random(2026120521)
    records = []
    for q in range(1, 4):
        for t in range(1, q + 1):
            masks = ball(q, t)
            tables = [truth_from_packed(q, masks, packed) for packed in range(1 << len(masks))]
            for m in range(q + 1):
                records.append(run_group(q, m, t, itertools.product(range(1 << q), tables),
                                         'exhaustive_all_shift_phase_pairs'))
    for q, m, t, samples in [(4,2,2,96),(5,2,2,256),(5,2,3,96),(6,3,2,128),
                              (6,2,3,96),(7,3,2,72),(7,3,3,48),(7,2,4,48),(8,4,3,24)]:
        masks = ball(q, t)
        cases = ((rng.randrange(1 << q), truth_from_packed(q, masks, rng.getrandbits(len(masks))))
                 for _ in range(samples))
        records.append(run_group(q, m, t, cases, 'seeded_uniform_anf_and_shift'))
    covers = [punctured_cover(*case) for case in [(1,3,2),(2,1,2),(2,2,2),(2,2,3),(3,1,2)]]
    result = dict(seed=2026120521, arithmetic='exact Python integers', groups=records,
                  total_shift_phase_instances=sum(r['cases'] for r in records),
                  recovery_protocols_per_instance=2, punctured_cover_exhaustions=covers,
                  unknown_support_q2_k1=check_q2_k1())
    data = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(data)
    else:
        print(data, end='')


if __name__ == '__main__':
    main()
