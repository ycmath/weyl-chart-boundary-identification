"""Verify stabilizer marginals at q=4 using the affine group directly."""
from collections import Counter
from itertools import product
from math import comb
import json


def dim2(T):
    return sum(comb(T, j) for j in range(min(2,T) + 1))


def run():
    result = []
    for t in range(4):
        L = 1 << t
        available = list(range(L, 16))
        # The translation must fix zero; the first t images are identity.
        counts = {x: Counter() for x in available}
        n = 0
        for vars_ in product(available, repeat=4-t):
            columns = [1 << j for j in range(t)] + list(vars_)
            table = [0]
            for a in columns:
                table += [b ^ a for b in table]
            if len(set(table)) < 16:
                continue
            n += 1
            for x in available:
                counts[x][table[x]] += 1
        assert all(set(vals)==set(available) and len(set(vals.values()))==1 for vals in counts.values())
        h=t+1
        result.append(dict(flat_dimension=t, fixed_frame_signs=h, affine_extensions=n,
                           outside_multiplicity=n//len(available),
                           one_batch=dim2(t)-h + len(available)*(11-dim2(t))))
    print(json.dumps(result, indent=2))


if __name__=='__main__':
    run()
