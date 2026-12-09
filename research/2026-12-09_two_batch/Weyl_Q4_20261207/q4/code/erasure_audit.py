"""Two independent descriptions of every degree-two erasure pattern on F_2^4."""
import json
from collections import Counter
from itertools import combinations


def rank(vectors):
    pivots = {}
    for value in vectors:
        while value and value.bit_length() in pivots:
            value ^= pivots[value.bit_length()]
        if value:
            pivots[value.bit_length()] = value
    return len(pivots)


def evaluation(x):
    linear = [(x >> i) & 1 for i in range(4)]
    features = [1] + linear + [linear[i] * linear[j] for i, j in combinations(range(4), 2)]
    return sum(value << i for i, value in enumerate(features))


def audit():
    ev = list(map(evaluation, range(16)))
    poly = [sum(((coef & v).bit_count() % 2) << x for x, v in enumerate(ev)) for coef in range(2048)]
    # Number of phases supported in each erased set via the subset zeta transform.
    subwords = [0] * 65536
    for word in poly:
        subwords[word] += 1
    for bit in range(16):
        for mask in range(65536):
            if mask >> bit & 1:
                subwords[mask] += subwords[mask ^ (1 << bit)]
    minimal = Counter()
    recoverable = Counter()
    histogram = Counter()
    for mask, count in enumerate(subwords):
        holes = [x for x in range(16) if mask >> x & 1]
        nullity = len(holes) - rank(16 | x for x in holes)
        observed_rank = rank(v for x, v in enumerate(ev) if not (mask >> x & 1))
        assert count == (1 << nullity) == (1 << (11 - observed_rank))
        histogram[nullity] += 1
        if not nullity:
            recoverable[len(holes)] += 1
        elif all(subwords[mask ^ (1 << x)] == 1 for x in holes):
            minimal[len(holes)] += 1
    example = 0b11111
    assert subwords[example] == 2
    assert [w for w in poly if w & ~example == 0] == [0, 15]
    return dict(mask_count=65536, phase_count=len(set(poly)),
                recoverable_by_holes=dict(sorted(recoverable.items())),
                minimal_obstructions_by_size=dict(sorted(minimal.items())),
                invisible_phase_dimension=dict(sorted(histogram.items())),
                example_erased_mask=example, example_hidden_word=15)


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
