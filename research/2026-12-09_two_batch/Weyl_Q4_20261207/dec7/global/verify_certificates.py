"""Replay nonnegative integer duals on every permitted 16-bit pattern."""
import argparse
import json
from pathlib import Path

import numpy as np
from conditional import cond_rows, rows, structure, feature_rows

ROOT = Path(__file__).resolve().parents[1]
ALL = np.arange(65536, dtype=np.int64)


def dual_min(j, eligible, named_rows, terms, scale):
    assert scale > 0
    score = scale * j.astype(np.int64)
    overflow_bound = 16 * scale
    seen = set()
    for name, weight in terms:
        name = tuple(name)
        assert type(weight) is int and weight > 0 and name not in seen
        seen.add(name)
        row = np.asarray(named_rows[name], dtype=np.int64)
        overflow_bound += weight * int(np.abs(row).max())
        assert overflow_bound < 2**63
        score += weight * row
    return int(score[eligible].min())


def replay():
    simple = json.loads((ROOT/'results/shadow_duals.json').read_text())
    nested = json.loads((ROOT/'results/hierarchy_duals.json').read_text())
    outcome = {}
    for b in range(4,26):
        j, A, names = rows(b, ALL)
        cert = simple[str(b)]
        m = dual_min(j, j+b>=11, dict(zip(names,A)), cert['weights'], cert['scale'])
        assert m == cert['smallest_score']
        simple_lower = -((-16*m)//cert['scale'])
        lower = {(3,k):max(0,8-max(0,min(8,(b-7+min(k,7))//4))) for k in range(9)}
        for d in (2,1,0,-1):
            for delta in range(1+(1<<d) if d>=0 else 1):
                if d<0:
                    outside, caps, tags = j, A, names
                    incidence = feature_rows()[3]
                else:
                    outside, caps, tags = cond_rows(d,delta,b,all_masks=True)
                    incidence = structure(d,delta,all_masks=True)[1]
                count = outside + delta
                named = {('cap',*tag):row for tag,row in zip(tags,caps)}
                for t, shape, cn in incidence:
                    if t>d:
                        need = lower[t,shape[0]]
                        named['size',t,*shape,need] = cn*(need-(16-(1<<t))*(count-shape[0]))
                cert = nested[f'{b},{d},{delta}']
                m = dual_min(outside,count+b>=11,named,cert['terms'],cert['scale'])
                assert m == cert['score']
                factor = 16-(1<<d) if d>=0 else 16
                bound = max(0,-((-factor*m)//cert['scale']))
                assert bound == cert['lower']
                lower[d,delta] = bound
        outcome[b] = {'direct':simple_lower,'nested':lower[-1,0],
                      'point':[lower[0,k] for k in range(2)],'line':[lower[1,k] for k in range(3)]}
    possible = lambda B:[p for p in range(56,75) if p>=outcome[B-p]['nested']]
    assert possible(78)==[] and possible(79)==[64,67,68]
    return dict(bounds_by_terminal_budget=outcome, first_sizes_at_78=possible(78), first_sizes_at_79_before_degrees=possible(79),
                first_sizes_at_81_before_degrees=possible(81), certificates=len(simple)+len(nested),
                patterns_global=len(ALL), arithmetic='integer; bound on every dot product checked before accumulation')


if __name__=='__main__':
    print(json.dumps(replay(),indent=2))
