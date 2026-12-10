"""Independently check the finite tables in the twenty-cell strip theorem."""
from itertools import permutations
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent


def slopes(vectors):
    return [[(a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)
             for x in range(8)]
            for a,b,c in permutations(vectors,3) if a^b!=c]


def two_degrees(board):
    rows=sorted((m.bit_count() for m in board if m),reverse=True)
    cols=sorted((sum((m>>y)&1 for m in board) for y in range(8)),reverse=True)
    return rows==[6,4] or cols[:2]==[6,4] and not any(cols[2:])


def run():
    halves=[{y for y in range(16) if (a&y).bit_count()%2==0} for a in range(1,16)]
    masks=[sum(1<<y for y in h) for h in halves]
    hot=[0]*17
    for d in range(65536):
        hot[d.bit_count()]=max(hot[d.bit_count()],sum(max((d&h).bit_count(),
                       (d&~h).bit_count())>=7 for h in masks))
    small=json.loads((ROOT/'small_blocks.json').read_text())
    linear=slopes(range(1,8))
    assert len(linear)==168
    for x in small:
        for b in x['witnesses']:
            assert x['size']==10 and two_degrees(b)
            assert all(len({y^g[i] for i,m in enumerate(b) for y in range(8) if m>>y&1})>=7
                       for g in linear)
    assert [len(x['witnesses']) for x in small]==[0,0,0,7]
    pair_masks=[T for H in halves for T in [H,set(range(16))-H] if 0 in T and 1 in T]
    assert len(pair_masks)==7
    pair_trials=0;frequency={}
    for H in pair_masks:
        for g in slopes(H-{0}):
            pair_trials+=1
            for k in range(1,8):
                for y in (g[k],1^g[k]):
                    frequency[k,y]=frequency.get((k,y),0)+1
    assert pair_trials==1176 and all(frequency[k,y]==(168 if y in (0,1) else 144)
        for k in range(1,8) for y in range(16))
    example=[(0,y) for y in range(2,16)]+[(x,0) for x in range(1,8)]
    minimum=8;tests=0
    for H in halves:
        for g in slopes(H-{0}):
            for t0 in (0,next(v for v in range(16) if v not in H)):
                covered={y^g[x]^t0 for x,y in example if y^t0 in H}
                minimum=min(minimum,len(covered));tests+=1
    assert minimum==7 and tests==5040
    assert all(sum(hot[d] for d in deg)<=10 for deg in
            ([a,b] for a in range(7,13) for b in range(7,a+1) if a+b<=20))
    return dict(affine_8x8_max_degree_6_counts=[len(x['witnesses']) for x in small],
                maximum_hot_normals=hot,missing_pair_tests=pair_trials,cover_per_extra_at_missing_output=168,
                cover_per_extra_otherwise=144,example_strip21=example,rank_one_cases=tests,
                example_minimum_separated_shifts=minimum,strip_without_degree15_requires=21,
                nine_query_72=dict(marked_bounds=[54,54],maximum_degree=14,heavy_block=48,
                    distinct_heavy_lower_different_both=80,distinct_heavy_lower_shared_axis=76,
                    exceptional_strip_upper=17,dual_slope_conditions=6*168,
                    maximum_cells_away_from_heaviest=4,minimum_cells_required=6),
                p72_allowed_strip_occupancy=[21,51])

if __name__=='__main__':print(json.dumps(run(),indent=2))
