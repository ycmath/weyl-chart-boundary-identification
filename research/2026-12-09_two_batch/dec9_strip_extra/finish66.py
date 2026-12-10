"""Check the 30 degree profiles after both global relaxations, using exact sets."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def parity(x):
    return x.bit_count() % 2


def test_extra_cells(holes):
    """Each bit represents four hidden shifts in a fixed output half with given slope."""
    witness_count = 0
    masks = [0] * (7 * 16)
    for four in combinations(holes, 4):
        for normal in range(1, 16):
            if len({parity(normal & y) for y in four}) != 1:
                continue
            direction = [v for v in range(1, 16) if parity(normal & v) == 0]
            for a, b, c in product(direction, repeat=3):
                if a == b or c in (a, b, a ^ b):
                    continue
                witness_bit = 1 << witness_count
                witness_count += 1
                for x in range(1, 8):
                    offset = (a if x & 1 else 0) ^ (b if x & 2 else 0) ^ (c if x & 4 else 0)
                    for y in four:
                        masks[16 * (x - 1) + (y ^ offset)] |= witness_bit
    target = (1 << witness_count) - 1
    tested = passed = 0
    for i, j, k in combinations(range(112), 3):
        tested += 1
        if (masks[i] | masks[j] | masks[k]) == target:
            passed += 1
    assert passed == 0 and tested == 227920
    return dict(holes=list(holes), hidden_four_witnesses=witness_count,
                extra_triples_tested=tested, passing_triples=passed)


def reject_profiles():
    counts = Counter()
    for line in (ROOT / 'p66_profiles.txt').read_text().splitlines():
        r, c = [[ord(x) - ord('a') for x in axis] for axis in line.split()]
        assert len(r) == len(c) == 16 and sum(r) == sum(c) == 66
        if 66 - sum(r[:4]) <= 12:
            counts['four_rows_and_strip_lower_13'] += 1
        elif r[:5] == [13, 13, 13, 13, 11] and sum(r[5:]) <= 3:
            counts['five_holes_three_extra_cells'] += 1
        elif r[:5] == [13] * 5 and sum(r[5:]) == 1 and sum(c[13:]) <= 1:
            counts['six_permutations_one_extra_query'] += 1
        else:
            raise AssertionError(line)
    assert sorted(counts.values()) == [1, 2, 27]
    return dict(sorted(counts.items()))


if __name__ == '__main__':
    print(json.dumps(dict(degree_profiles=reject_profiles(),
                          five_hole_checks=[test_extra_cells(holes) for holes in
                                            [(0, 1, 2, 4, 8), (0, 1, 2, 3, 4)]]),
                     ensure_ascii=False, indent=2))
