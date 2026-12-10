"""Regression for existential pairwise tests versus one common last batch."""
from itertools import combinations, product
import json
from pathlib import Path
from last_batch import (evaluation_rank, features, final_ranks, screen_family,
                        hyperplane_clusters)


def affine(frame):
    return tuple(frame[0] ^ xor_columns(frame, x) for x in range(16))


def xor_columns(frame, x):
    result = 0
    for i in range(4):
        if x >> i & 1:
            result ^= frame[i + 1] ^ frame[0]
    return result


def words(query):
    return ['%x%x' % tuple(c) for c in query]


def response(g, phase, query):
    return tuple(0 if g[x] != y else
                 (-1 if (features(4)[x] & phase).bit_count() & 1 else 1)
                 for x, y in query)


def run():
    fixture = json.loads((Path(__file__).resolve().parents[1] / 'fixture.json').read_text())
    first = {(x, y) for x in (0, 1, 2, 4) for y in range(4, 16)} - {(0, 4), (1, 4)}
    parse = lambda word: divmod(int(word, 16), 16)
    first_hits = {parse(w) for w in fixture['first_hits']}
    middle = [parse(w) for w in fixture['middle_mask']]
    middle_hits = {parse(w) for w in fixture['middle_hits']}
    known = {x for x, y in first_hits | middle_hits}
    # Independent constrained generation, versus the audit's full GL(4,2).
    first_family = []
    for u, v, z in product(range(4), range(4), range(16)):
        g = affine((5, 8, u, v, z))
        if len(set(g)) == 16:
            assert {(x, y) for x, y in first if g[x] == y} == first_hits
            first_family.append(g)
    assert len(first_family) == 96
    graphs = sorted((g for g in first_family
                     if {(x, y) for x, y in middle if g[x] == y} == middle_hits),
                    key=lambda g: g[8])
    assert len(graphs) == 3
    assert [[g[x] for x in (0, 1, 2, 4, 8)] for g in graphs] == fixture['expected_frames']
    assert known == {0, 1, 2, 7} and evaluation_rank(known) == 4
    budget = 71 - len(first) - len(middle)
    assert budget == 13
    pairs = [screen_family([graphs[i], graphs[j]], known, budget)
             for i, j in combinations(range(3), 2)]
    assert all(item['decision'] == 'accept' and item['exact_cost'] == 11 for item in pairs)
    full = screen_family(graphs, known, budget)
    assert full['decision'] == 'reject' and full['exact_cost'] == 15
    assert final_ranks(graphs, known, full['optimal_mask']) == [11, 11, 11]
    assert screen_family(graphs, known, 15)['decision'] == 'accept'
    # Supplying duplicate supports must not inflate a cluster lower bound.
    deduplicated = screen_family(graphs + [graphs[0]], known, budget)
    assert deduplicated['support_count'] == 3 and deduplicated['exact_cost'] == 15

    pair_mask = pairs[0]['optimal_mask']  # g(8)=7 and10, not14.
    assert final_ranks(graphs, known, pair_mask) == [11, 11, 7]
    padded = pair_mask + [(8, graphs[2][8]), (9, graphs[2][9])]
    assert len(set(padded)) == 13
    assert final_ranks(graphs, known, padded) == [11, 11, 9]
    # A concrete same-support quadratic phase collision after58+13 queries.
    # Coefficient bit9 is x_1*x_3, with bit0 the least significant input bit.
    invisible_phase = 1 << 9
    assert all(((features(4)[x] & invisible_phase).bit_count() & 1)
               == (((x >> 1) & 1) * ((x >> 3) & 1)) for x in range(16))
    observed_query = sorted(first) + middle + padded
    assert response(graphs[2], 0, observed_query) == response(graphs[2], invisible_phase, observed_query)
    assert response(graphs[2], 0, [(10, graphs[2][10])]) != response(graphs[2], invisible_phase, [(10, graphs[2][10])])

    # A proper cluster in a larger family gives only a lower bound.
    partial_known = {0, 1}
    extra = affine((5, 8, 1, 0, 7))
    assert extra in first_family
    assert set(extra[:8]) == set(graphs[0][:8]) and extra[:8] != graphs[0][:8]
    augmented = graphs + [extra]
    clusters = hyperplane_clusters(augmented, partial_known)
    assert any(len(c['candidate_ids']) == 3 and c['lower_bound'] == 17 for c in clusters)
    assert all(len(c['candidate_ids']) < 4 for c in clusters)
    proper_cluster = screen_family(augmented, partial_known, 16)
    assert proper_cluster['decision'] == 'reject' and proper_cluster['exact_cost'] is None
    assert screen_family(augmented, partial_known, 17)['decision'] == 'undetermined'

    # Passing a lower-bound filter without a common mask must stay undecided.
    cube = [tuple(x ^ (8 if ((x & 1) * a + ((x >> 1) & 1) * b) % 2 else 0)
                  for x in range(16)) for a, b in ((0, 0), (1, 0), (0, 1))]
    unknown = screen_family(cube, {0, 4, 8, 12}, 13)
    assert unknown['decision'] == 'undetermined' and unknown['exact_cost'] is None
    assert unknown['lower_bound'] == 12
    return dict(status='passed',first_candidates=96,second_candidates=3,
                prefix_rank=4,budget=13,pair_costs=[11,11,11],
                pairwise_existential_filter_would_pass=True,
                full_family_decision=full['decision'],full_family_exact_cost=15,
                optimal_last_mask=words(full['optimal_mask']),
                optimal_last_ranks=[11,11,11],
                pair_mask_ranks_on_all_candidates=[11,11,7],
                padded_13_mask=words(padded),padded_13_ranks=[11,11,9],
                concrete_collision=dict(support_frame=[5,8,0,1,14],
                    first_phase_coefficients=0,second_phase_coefficients=invisible_phase,
                    second_phase='input_bit_1 * input_bit_3; bit0 is the least significant bit',
                    identical_observations=71,distinguishing_cell='ab'),
                duplicate_support_check='passed',larger_family_cluster_lower_bound_check='passed',
                proper_cluster_lower_bound=17,larger_family_exact_cost=None,
                same_output_hyperplane_not_mistaken_for_same_restriction=True,
                unsupported_acceptance_prevented=unknown['decision'],
                global_three_batch_interval=[71,72],
                scope='73 is the optimum total for this fixed first/second observation branch, not a universal first46 lower bound.')

if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
