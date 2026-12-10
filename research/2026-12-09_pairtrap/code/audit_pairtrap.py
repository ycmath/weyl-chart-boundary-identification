"""Independent exact reproduction of the first46 pairwise-feasibility trap.

Python standard library only; regenerates all 322,560 affine bijections.
Coordinates are hexadecimal xy, with input x and output y.
"""
from itertools import combinations, permutations
import json


def cell(word):
    return divmod(int(word, 16), 16)


def word(address):
    return '%x%x' % address


def quadratic_row(x):
    value = 1
    for i in range(4):
        value |= ((x >> i) & 1) << (1 + i)
    for index, (i, j) in enumerate(combinations(range(4), 2), start=5):
        value |= (((x >> i) & 1) & ((x >> j) & 1)) << index
    return value


ROWS = [quadratic_row(x) for x in range(16)]


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot in pivots:
                row ^= pivots[pivot]
            else:
                pivots[pivot] = row
                break
    return len(pivots)


def interpolate(inputs, values):
    pivots = [0] * 11
    for x, value in zip(inputs, values):
        augmented = ROWS[x] | (value << 11)
        for pivot in range(10, -1, -1):
            if (augmented >> pivot) & 1:
                if pivots[pivot]:
                    augmented ^= pivots[pivot]
                else:
                    pivots[pivot] = augmented
                    break
        else:
            assert augmented == 0
    assert all(pivots)
    result = 0
    for pivot, row in enumerate(pivots):
        value = ((row >> 11) & 1) ^ ((row & result).bit_count() & 1)
        result |= value << pivot
    return result


def phase_values(phase):
    return tuple((phase & row).bit_count() & 1 for row in ROWS)


def response_signature(g, values, queries):
    support = 0
    negative = 0
    for bit, (x, y) in enumerate(queries):
        if g[x] == y:
            support |= 1 << bit
            negative |= values[x] << bit
    return support, negative


def run():
    first = {(x, y) for x in (0, 1, 2, 4) for y in range(4, 16)}
    first -= {(0, 4), (1, 4)}
    first_hits = {cell(w) for w in ('05', '18')}
    middle_words = 'f7 3f d6 66 a7 bb e7 20 67 23 21 79'.split()
    middle = [cell(w) for w in middle_words]
    middle_hits = {cell(w) for w in ('20', '79')}
    assert len(first) == 46 and len(set(middle)) == 12
    assert not first.intersection(middle)

    first_candidates = []
    final_candidates = []
    invertible_linear_count = 0
    affine_count = 0
    for columns in permutations(range(1, 16), 4):
        linear = [0] * 16
        for x in range(1, 16):
            bit = x & -x
            linear[x] = linear[x ^ bit] ^ columns[bit.bit_length() - 1]
        if len(set(linear)) != 16:
            continue
        invertible_linear_count += 1
        for offset in range(16):
            affine_count += 1
            g = tuple(y ^ offset for y in linear)
            if {(x, y) for x, y in first if g[x] == y} != first_hits:
                continue
            first_candidates.append(g)
            if {(x, y) for x, y in middle if g[x] == y} == middle_hits:
                final_candidates.append(g)
    assert invertible_linear_count == 20160
    assert affine_count == 322560
    assert len(first_candidates) == len(set(first_candidates)) == 96
    assert len(final_candidates) == len(set(final_candidates)) == 3
    # Stable candidate order, independent of generator implementation.
    final_candidates.sort(key=lambda g: g[8])
    assert [g[8] for g in final_candidates] == [7, 10, 14]
    assert all([g[x] for x in (0, 1, 2, 4)] == [5, 8, 0, 1]
               for g in final_candidates)

    prefix_inputs = sorted({x for x, y in first_hits | middle_hits})
    prefix_rank = rank(ROWS[x] for x in prefix_inputs)
    assert prefix_inputs == [0, 1, 2, 7] and prefix_rank == 4
    common = [x for x in range(16)
              if len({g[x] for g in final_candidates}) == 1]
    assert common == list(range(8))
    assert rank(ROWS[x] for x in common) == 7
    for g, h in combinations(final_candidates, 2):
        assert [x for x in range(16) if g[x] == h[x]] == common

    shared_mask = [(x, final_candidates[0][x]) for x in (3, 4, 5)]
    private_masks = [[(x, g[x]) for x in (8, 9, 10, 12)]
                     for g in final_candidates]
    assert [word(q) for q in shared_mask] == ['3d', '41', '5c']
    prefix_queries = sorted(first) + middle
    phase_table = [phase_values(p) for p in range(2048)]
    compatible_phases = [p for p, values in enumerate(phase_table)
                         if not any(values[x] for x in prefix_inputs)]
    assert len(compatible_phases) == 128

    protocols = []
    all_phase_interpolations = 0
    for ids in [tuple(pair) for pair in combinations(range(3), 2)] + [(0, 1, 2)]:
        mask = shared_mask + [address for i in ids for address in private_masks[i]]
        lower = 7 - prefix_rank + 4 * len(ids)
        assert len(mask) == len(set(mask)) == lower
        assert not set(mask).intersection(prefix_queries)
        full_responses = set()
        fixed_prefix_responses = set()
        candidate_details = []
        for i in ids:
            g = final_candidates[i]
            new_inputs = [x for x, y in mask if g[x] == y]
            observed = sorted(set(prefix_inputs + new_inputs))
            assert len(observed) == rank(ROWS[x] for x in observed) == 11
            new_hit_mask = [word((x, y)) for x, y in mask if g[x] == y]
            for phase, values in enumerate(phase_table):
                recovered = interpolate(observed, [values[x] for x in observed])
                assert recovered == phase
                assert phase_values(recovered) == values
                full_responses.add(response_signature(g, values, prefix_queries + mask))
                if phase in compatible_phases:
                    fixed_prefix_responses.add(response_signature(g, values, mask))
                all_phase_interpolations += 1
            candidate_details.append(dict(candidate=i, interpolation_inputs=observed,
                                          new_hit_cells=new_hit_mask, final_rank=11))
        assert len(full_responses) == len(ids) * 2048
        assert len(fixed_prefix_responses) == len(ids) * 128
        protocols.append(dict(candidates=ids, exact_last_cost=lower,
                              matching_lower_bound='7-r+4*j; common hyperplane and disjoint exterior graphs',
                              explicit_optimal_mask=[word(q) for q in mask],
                              candidate_checks=candidate_details,
                              all_phase_response_count=len(full_responses),
                              fixed_plus_prefix_response_count=len(fixed_prefix_responses)))
    assert all_phase_interpolations == 18432
    assert [p['exact_last_cost'] for p in protocols] == [11, 11, 11, 15]
    remaining = 71 - len(first) - len(middle)
    assert remaining == 13
    assert all(p['exact_last_cost'] <= remaining for p in protocols[:3])
    assert protocols[3]['exact_last_cost'] > remaining
    return dict(status='passed', coordinate_convention='hex xy = input x, output y',
                first_mask_size=len(first), first_hit_cells=['05', '18'],
                middle_mask=middle_words, middle_hit_cells=['20', '79'],
                invertible_linear_maps=invertible_linear_count,
                affine_bijections_enumerated=affine_count,
                first_compatible_support_count=len(first_candidates),
                second_compatible_support_count=len(final_candidates),
                candidates=[dict(index=i, frame_inputs=[0, 1, 2, 4, 8],
                                 frame_values=[g[x] for x in (0, 1, 2, 4, 8)],
                                 full_values=g)
                            for i, g in enumerate(final_candidates)],
                prefix_nonzero_inputs=prefix_inputs, prefix_quadratic_rank=prefix_rank,
                common_inputs=common, common_quadratic_rank=7,
                exterior_graphs_pairwise_disjoint=True,
                phases_tested_per_candidate=2048,
                phases_compatible_with_stated_all_plus_prefix=128,
                all_phase_interpolations=all_phase_interpolations,
                exact_final_protocols=protocols,
                remaining_budget_for_total71=remaining,
                minimum_total_for_this_first_and_second_branch=46 + 12 + 15,
                conclusion='Every pair fits the remaining13 queries, but the full observed family requires15. Pairwise feasibility alone is insufficient.',
                scope='This is a concrete prefix counterexample, not a new global lower bound.')


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
