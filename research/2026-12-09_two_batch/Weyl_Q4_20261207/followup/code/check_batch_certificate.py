#!/usr/bin/env python3
"""Verify the 2-round impossibility certificate without running its optimizer.
Also test a simple three-batch optimal learner on every two-wire candidate.
"""
from itertools import combinations, permutations
from pathlib import Path
import json
from small_unknown import make_charts

def positions(bits):
    return [i for i in range(16) if bits >> i & 1]

def verify():
    candidate = make_charts()
    path = Path(__file__).resolve().parents[1]/'results'/'two_batches_small.json'
    data = json.loads(path.read_text())
    tables = [(sum((v==1) << i for i,v in enumerate(chart)),
               sum((v==2) << i for i,v in enumerate(chart))) for chart in candidate]
    checked = 0
    orbit = set()
    perms = list(permutations(range(4)))
    for mask, positive, negative in data['lower_witnesses_first_positive_negative']:
        first = positions(mask)
        for r in perms:
            for c in perms:
                orbit.add(sum(1 << (4*r[i//4]+c[i%4]) for i in first))
                orbit.add(sum(1 << (4*c[i%4]+r[i//4]) for i in first))
        fiber = [(a,b) for a,b in tables if a & mask == positive and b & mask == negative]
        assert fiber
        for choice in combinations(positions(65535 ^ mask), 9-len(first)):
            second = sum(1 << i for i in choice)
            assert len({(a & second,b & second) for a,b in fiber}) < len(fiber)
            checked += 1
    assert orbit == {first for first in range(65536) if 1 <= first.bit_count() <= 8}
    first_mask = sum(1 << i for i in data['first_batch'])
    plan = {(sum(1<<i for i in row['positive']),sum(1<<i for i in row['negative'])):
            sum(1<<i for i in row['query']) for row in data['second_batch_by_transcript']}
    leaves = set()
    for a,b in tables:
        answer = (a & first_mask,b & first_mask)
        second = plan[answer]
        assert not second & first_mask and (second | first_mask).bit_count() <= 10
        leaves.add((*answer,a & second,b & second))
    assert len(leaves) == len(tables)

    # Use only occupancy for the first two batch choices, then extend the
    # already observed independent sign evaluations to a basis on the support.
    history = {}
    for row in candidate:
        first=(0,4,8)
        hits=tuple(row[i]!=0 for i in first)
        # At x=0 membership means a.u=c. Pick u with a.u=1+c.
        missing_u=next(u for u in (0,1,2) if not row[4*u])
        second=(4*missing_u+1,4*missing_u+2)
        prefix=first+second
        mask=sum((row[i]!=0)<<j for j,i in enumerate(prefix))
        if (hits,mask) not in history:
            family=[r for r in candidate if all(bool(row[i])==bool(r[i]) for i in prefix)]
            assert len(family)==64
            support=[i for i in range(16) if row[i]]
            assert all([i for i in range(16) if r[i]]==support for r in family)
            occupied=[i for i in prefix if row[i]]
            assert len({tuple(r[i] for i in occupied) for r in family})==2**len(occupied)
            cost=6-len(occupied)
            for extra in combinations([i for i in support if i not in prefix],cost):
                if len({tuple(r[i] for i in occupied+list(extra)) for r in family})==64:
                    break
            else:
                raise AssertionError('no sign basis')
            history[hits,mask]=(extra, set())
        extra, outputs=history[hits,mask]
        outputs.add(tuple(row[i] for i in prefix+tuple(extra)))
        assert len(prefix)+len(extra)<=9
    assert sum(len(branch[1]) for branch in history.values())==1152
    return dict(status='PASS',first_masks_covered=len(orbit),failed_last_batch_subsets=checked,
                checked_two_batch_leaves=len(leaves),three_batch_leaves=len(candidate),
                three_batch_support_branches=len(history),
                counts={'one_batch':15,'two_batches':10,'three_batches':9,'unrestricted':9})

if __name__ == '__main__':
    print(json.dumps(verify(),indent=2))
