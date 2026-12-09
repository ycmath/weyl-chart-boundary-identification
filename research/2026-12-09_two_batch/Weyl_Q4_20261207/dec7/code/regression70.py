"""Verify both the four-support branch and the true worst cost of the 70-cell board."""
import json
from pathlib import Path
import numpy as np
from rank_oracle import (permutations, board_from_hex, gf2_rank, feat, groups,
                         eval_rank, mask_of, basis_queries, shear_families, check_board)
HERE=Path(__file__).resolve().parents[1]

def solve():
    board=board_from_hex(json.loads((HERE/'results/board70.json').read_text()))
    maps,hit,order,splits=groups(board)
    positive=json.loads((HERE/'results/board70.json').read_text())["positive"].split()
    desired=np.zeros(16,dtype=np.uint8)
    for v in positive:
        x,y=divmod(int(v,16),16)
        desired[x]=y+1
    ids=np.all(np.where(hit,maps+1,0)==desired,axis=1)
    sub=maps[ids]
    first=mask_of(desired!=0)
    second=basis_queries(sub,first)
    assert len(sub)==4 and len(second)==14
    for g in sub:
        positions={x for x in range(16) if first>>x&1 or 16*x+int(g[x]) in second}
        assert gf2_rank(feat(x) for x in positions)==11
    sh=[entry for entry in shear_families(board,np.arange(16)) if entry[1]>=2]
    assert sh==[(1,2,first,14)]
    empty=maps[~hit.any(axis=1)]
    assert len(empty)==1033
    # Integer LP dual. A map needs D-rank(complement) hits in any input subset.
    dual=json.loads((HERE/'results/mask_dual.json').read_text())
    unit=dual['scale']
    assert unit>0
    load=[0]*256; rhs=0
    for j,subset,weight in dual['terms']:
        assert 0<=j<len(empty) and 0<subset<=65535 and weight>0
        g=empty[j]
        rhs+=weight*(11-eval_rank(65535^subset))
        for x,y in enumerate(g):
            if subset>>x&1:
                load[16*x+int(y)]+=weight
    numerator=rhs-sum(max(0,u-unit) for u in load)
    assert numerator==dual['dual_numerator'] and 115*unit<numerator<=116*unit
    info=[0,1,2,3,4,5,7,8,9,10,13]
    assert gf2_rank(feat(x) for x in info)==11
    all_remaining=[16*x+y for x in info for y in range(16) if not board[x,y]]
    assert len(all_remaining)==116
    # An independent, incidence-only bound on the all-zero branch.
    occ=np.bincount((16*np.arange(16)+empty).ravel(),minlength=256)
    raw=int(np.searchsorted(np.sort(occ)[::-1].cumsum(),11*len(empty)))+1
    return dict(first=int(board.sum()),graphs=len(maps),signed_charts=len(maps)*2048,
                signatures=len(splits)-1,four_graphs=sub.tolist(),positive=positive,
                first_rank=eval_rank(first),second_hex=[f"{c:02x}" for c in second],
                specified_branch_second=14,specified_branch_total=84,
                shear_output=1,shear_nullity=2,all_zero_graphs=len(empty),
                incidence_only_lower=raw,dual_terms=len(dual['terms']),
                dual_numerator=numerator,dual_denominator=unit,
                universal_input_basis=info,all_zero_second_optimum=116,
                fixed_board_worst_total=186)

if __name__=='__main__': print(json.dumps(solve(),indent=2))
