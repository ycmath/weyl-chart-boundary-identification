#!/usr/bin/env python3
"""Three batches, 28 entries worst case for a hidden signed AGL(3,2) graph.

All computation uses Python's standard library and exact integers.
The learner below has access only to scalar signed entry queries.
"""
import itertools
import json
from collections import Counter

N = 8
FIRST_INPUTS = (0, 1, 2)
BASIS = (0, 1, 2, 4)
HIDDEN_ROWS = (6, 7)


def plane(images):
    """Affine plane through three distinct points in F2^3."""
    a, b, c = images
    return {a, b, c, a ^ b ^ c}


def complete_affine(images):
    o, e1, e2, e3 = (images[x] for x in BASIS)
    directions = (e1 ^ o, e2 ^ o, e3 ^ o)
    answer = []
    for x in range(N):
        y = o
        for bit, direction in enumerate(directions):
            if (x >> bit) & 1:
                y ^= direction
        answer.append(y)
    return tuple(answer)


def second_plan(images):
    """Return one frozen batch and the candidate fourth-image set.

    The first optional probe tests the first missing basis image against 6.
    Its answer resolves the missing basis images even when two were unseen.
    """
    missing = [x for x in FIRST_INPUTS if x not in images]
    if not missing:
        allowed = set(range(N)) - plane(images[x] for x in FIRST_INPUTS)
        omitted = min(allowed)
        return [(4, y) for y in sorted(allowed - {omitted})], allowed
    middle = [(missing[0], HIDDEN_ROWS[0])]
    if len(missing) == 2:
        allowed = set(range(N)) - plane([*images.values(), *HIDDEN_ROWS])
        omitted = min(allowed)
    else:
        possible = [set(range(N)) - plane([*images.values(), y]) for y in HIDDEN_ROWS]
        allowed = possible[0] | possible[1]
        # A failed test for row 6 forces the fourth image to be among
        # the probes whenever the two candidate affine planes differ.
        omitted = min(possible[0] - possible[1]) if possible[0] != possible[1] else min(allowed)
    middle.extend((4, y) for y in sorted(allowed - {omitted}))
    return middle, allowed


def recover(read_batch):
    """Input addresses use (input x, output y); values are in {-1,0,+1}."""
    first = [(x, y) for x in FIRST_INPUTS for y in range(6)]
    replies = read_batch(first)
    seen_signs = {x: v for (x, _), v in zip(first, replies) if v}
    images = {x: y for (x, y), v in zip(first, replies) if v}
    missing = [x for x in FIRST_INPUTS if x not in images]
    h = len(images)

    middle, possible = second_plan(images)
    responses = read_batch(middle)
    for (x, _), v in zip(middle, responses):
        if v:
            seen_signs[x] = v
    if missing:
        row_flip = not bool(responses[0])
        images[missing[0]] = HIDDEN_ROWS[row_flip]
        if len(missing) == 2:
            images[missing[1]] = HIDDEN_ROWS[not row_flip]
    fourth_hits = [y for (x, y), v in zip(middle, responses) if x == 4 and v]
    if fourth_hits:
        images[4] = fourth_hits[0]
    else:
        queried = {y for x, y in middle if x == 4}
        omitted, = possible - queried
        images[4] = omitted
    graph = complete_affine(images)
    unknown = [x for x in range(N) if x not in seen_signs]
    final = [(x, graph[x]) for x in unknown if x != unknown[-1]]
    last = read_batch(final)
    for (x, _), value in zip(final, last):
        assert value
        seen_signs[x] = value
    parity = 1
    for value in seen_signs.values():
        parity *= value
    seen_signs[unknown[-1]] = parity
    return graph, tuple(seen_signs[x] for x in range(N)), h


def all_affines():
    for o, e1, e2, e3 in itertools.permutations(range(N), 4):
        if e3 == o ^ e1 ^ e2:
            continue
        # Independent construction: each nonbasis input is an odd 3-term sum
        # of distinct points of the affine frame.
        yield (o, e1, e2, o^e1^e2, e3, o^e1^e3, o^e2^e3, e1^e2^e3)


def all_quadratic_signs():
    monomials = tuple(m for m in range(N) if m!=7)
    for coeffs in range(128):
        yield tuple((-1)**(sum((coeffs>>i)&1 for i,m in enumerate(monomials) if x&m==m)%2)
                    for x in range(N))


def verify():
    graphs = list(all_affines())
    signs = list(all_quadratic_signs())
    assert len(set(graphs)) == 1344 and len(set(signs)) == 128
    stats = Counter()
    worst = {}
    first_patterns = set()
    for graph in graphs:
        for s in signs:
            addresses = set()
            sizes = []
            def read_batch(points):
                assert isinstance(points,list) and len(points)==len(set(points))
                assert addresses.isdisjoint(points)
                addresses.update(points)
                sizes.append(len(points))
                return tuple(s[x] if graph[x]==y else 0 for x,y in points)
            recovered_graph, recovered_signs, h = recover(read_batch)
            assert graph==recovered_graph and s==recovered_signs
            assert len(sizes)==3 and sum(sizes)<=28
            first_patterns.add(tuple(y if y<6 else None for y in graph[:3]))
            stats[h,*sizes]+=1
            worst[h] = max(worst.get(h,0),sum(sizes))
    assert len(first_patterns)==228 and max(worst.values())==28
    return dict(affine_maps=len(graphs), quadratic_signs=len(signs),
                signed_charts=len(graphs)*len(signs), first_occupancy_branches=len(first_patterns),
                worst_cost_by_first_hits=worst, max_total=28,
                counts=[dict(first_hits=h,batch_sizes=[a,b,c],charts=count)
                        for (h,a,b,c),count in sorted(stats.items())],
                status="PASS")


if __name__ == "__main__":
    print(json.dumps(verify(),indent=2))
