"""Exact bounded terminal-batch search on a four-bit first transcript.

Reads JSON with target_map, first, budget. A yes result includes a second batch.
Without arguments, replay two sharp construction boundaries.
"""
import sys
import json
from collections import Counter
from functools import lru_cache
from check_completion import circuits, full_first_fiber, verify
from erasure_audit import evaluation, rank


def solve(target_map, first, budget):
    if budget < 0:
        raise ValueError("negative budget")
    maps = full_first_fiber(target_map, first)
    first = set(map(tuple, first))
    hit = {x for x,y in enumerate(target_map) if (x,y) in first}
    freq = [Counter(g[x] for g in maps) for x in range(16)]
    order = sorted(range(16),key=lambda x: 0 if x in hit else len(freq[x]))
    chosen = []
    for x in order:
        if rank(evaluation(z) for z in chosen+[x]) > len(chosen):
            chosen.append(x)
    witness = sorted((x,y) for x in chosen if x not in hit for y in freq[x])
    if len(witness) <= budget:
        assert verify(maps,first,witness)["valid"]
        return dict(feasible=True, method="basis", maps=len(maps), second=witness)
    # On each map select an evaluation basis. An address can supply at most
    # max(freq[x]) of these bases, whence these integer costs are a lower bound.
    weights = [0 if x in hit else len(maps)//max(f.values()) for x,f in enumerate(freq)]
    basis=[]
    for x in sorted(range(16),key=weights.__getitem__):
        if rank(evaluation(z) for z in basis+[x])>len(basis):
            basis.append(x)
    lower=sum(weights[x] for x in basis)
    if lower > budget:
        return dict(feasible=False,method="weighted_lower",lower=lower,maps=len(maps))
    forbidden = [c for c in circuits() if hit.isdisjoint(c)]
    clauses={sum(1 << (16*x+g[x]) for x in c) for g in maps for c in forbidden}
    # Branch on every way of hitting an uncovered minimal dependence.
    @lru_cache(None)
    def search(remaining, k):
        if not remaining:
            return ()
        pack=used=0
        coverage=Counter()
        for clause in remaining:
            if not clause & used:
                pack+=1
                used|=clause
                if pack>k:
                    return None
            tmp=clause
            while tmp:
                bit=tmp & -tmp
                tmp ^= bit
                coverage[bit]+=1
        clause=min(remaining,key=int.bit_count)
        choices=[]
        while clause:
            bit=clause & -clause
            clause ^= bit
            choices.append(bit)
        for bit in sorted(choices,key=coverage.__getitem__,reverse=True):
            tail=search(tuple(c for c in remaining if not c & bit),k-1)
            if tail is not None:
                return (bit.bit_length()-1,)+tail
        return None
    answer=search(tuple(sorted(clauses,key=lambda c:(c.bit_count(),c))),budget)
    result=dict(feasible=answer is not None,method="exact_search",maps=len(maps),
                clauses=len(clauses),states=search.cache_info().misses)
    if answer is not None:
        witness=sorted(divmod(i,16) for i in answer)
        assert verify(maps,first,witness)["valid"]
        result["second"]=witness
    return result


def demo():
    records=[]
    for holes in (2,3):
        first=[(x,y) for x in (0,1,2,4,8) for y in range(holes,16)]
        optimum={2:12,3:23}[holes]
        for budget in (optimum-1,optimum):
            result=solve(list(range(16)),first,budget)
            assert result["feasible"]==(budget==optimum)
            records.append(dict(holes=holes,budget=budget,**result))
    # Two different transvections leave an unbalanced three-map first fiber.
    # The 14-query negative instance exercises full dependence branching.
    group = [list(range(16)), [x^(1 if x&2 else 0) for x in range(16)],
             [x^(4 if x&8 else 0) for x in range(16)]]
    seen = [{g[x] for g in group} for x in range(16)]
    first = [(x,y) for x in range(16) for y in range(16)
             if y not in seen[x] or len(seen[x]) == 1]
    for budget in (14,15):
        result=solve(group[0],first,budget)
        assert result["maps"]==3 and result["feasible"]==(budget==15)
        records.append(dict(example="three_maps",budget=budget,**result))
    return records


if __name__=="__main__":
    if len(sys.argv)==1:
        answer=demo()
    else:
        with open(sys.argv[1],encoding="utf-8") as stream:
            answer=solve(**json.load(stream))
    print(json.dumps(answer,indent=2))
