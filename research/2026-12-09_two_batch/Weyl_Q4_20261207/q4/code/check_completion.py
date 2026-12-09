"""Verify an unsigned first fiber and a proposed simultaneous sign readout.

For an external instance: python check_completion.py input.json
The JSON object contains "maps" (arrays indexed by input x), "first" and "second"
(lists of [x,y] addresses). Supply "target_map" in place of "maps" to construct the full fiber.
Without an argument, run built-in regression cases.
"""
import json
import sys
from itertools import combinations
from erasure_audit import rank


def affine_bijection(g):
    return (len(g) == 16 and set(g) == set(range(16)) and
            all(g[x] ^ g[y] ^ g[0] == g[x ^ y] for x in range(16) for y in range(16)))


def full_first_fiber(target_map, first):
    if not affine_bijection(target_map):
        raise ValueError("target_map must be an affine bijection")
    rows = [set() for _ in range(16)]
    for x,y in first:
        if not (0 <= x < 16 and 0 <= y < 16):
            raise ValueError("invalid first address")
        rows[x].add(y)
    signature = [y if y in rows[x] else -1 for x,y in enumerate(target_map)]
    result = []
    def extend(images):
        size = len(images)
        if size == 16:
            result.append(images)
            return
        origin = images[0]
        for new in range(16):
            if new in images:
                continue
            block = [y ^ origin ^ new for y in images]
            if all((y if y in rows[x] else -1) == signature[x]
                   for x,y in enumerate(block,size)):
                extend(images + block)
    for origin in range(16):
        if (origin if origin in rows[0] else -1) == signature[0]:
            extend([origin])
    return result


def circuits():
    result = []
    for size in (4, 6):
        for xs in combinations(range(16), size):
            value = 0
            for x in xs:
                value ^= x
            if value == 0:
                result.append(xs)
    return result


def verify(maps, first, second):
    if not maps or not all(affine_bijection(g) for g in maps):
        raise ValueError("maps must be nonempty and contain affine bijections on 0..15")
    f = {tuple(cell) for cell in first}
    s = {tuple(cell) for cell in second}
    if any(not (len(cell) == 2 and all(isinstance(v,int) and 0 <= v < 16 for v in cell)) for cell in f | s):
        raise ValueError("invalid first or second query")
    sig = {tuple((x,g[x]) for x in range(16) if (x,g[x]) in f) for g in maps}
    if len(sig) != 1:
        raise ValueError("the maps must have the same unsigned first transcript")
    board = f | s
    for index, g in enumerate(maps):
        unseen = {x for x in range(16) if (x,g[x]) not in board}
        if len(unseen) > rank(16 | x for x in unseen):
            witness = next(c for c in circuits() if set(c) <= unseen)
            return dict(valid=False, map_index=index, unseen=sorted(unseen),
                        invisible_phase_support=witness)
    return dict(valid=True, maps_checked=len(maps))


def demo():
    g = list(range(16))
    bad = verify([g], [], [(x,x) for x in range(5,16)])
    good_inputs = [x for x in range(16) if x not in (0,1,2,4,8)]
    good = verify([g], [], [(x,x) for x in good_inputs])
    six = next(c for c in circuits() if len(c) == 6)
    second_bad = verify([g], [], [(x,x) for x in range(16) if x not in six])
    assert not bad["valid"] and list(bad["invisible_phase_support"]) == [0,1,2,3]
    assert good["valid"] and len(second_bad["invisible_phase_support"]) == 6
    frame = [0,1,2,4,8]
    f = [(x,y) for x in frame for y in range(2,16)]
    pair = full_first_fiber(g,f)
    assert len(pair)==2 and g in pair and pair[0]!=pair[1]
    return dict(five_holes_failure=bad, five_holes_success=good, six_circuit=second_bad,
                reconstructed_pair=len(pair))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        answer = demo()
    else:
        with open(sys.argv[1], encoding="utf-8") as stream:
            instance = json.load(stream)
        if "target_map" in instance:
            if "maps" in instance:
                raise ValueError("supply target_map or maps")
            instance["maps"] = full_first_fiber(instance.pop("target_map"),instance["first"])
        answer = verify(**instance)
    print(json.dumps(answer, indent=2))
