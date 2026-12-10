"""Finite certificate for an arbitrary affine frame on a 72+8 board.

Only Python's standard library is needed. Query pairs for one missing frame
coordinate reduce to the graphs of 294 rank-two maps (3 binary bits -> 3).
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json

def value(x, a, b, c):
    return (a if x & 1 else 0) ^ (b if x & 2 else 0) ^ (c if x & 4 else 0)

def linear_maps(rank):
    result = []
    for a,b,c in product(range(8), repeat=3):
        row = tuple(value(x,a,b,c) for x in range(8))
        if len(set(row)) == 1 << rank:
            result.append(row)
    return result

def covers(maps):
    rows = [[8*(x-1)+g[x] for x in range(1,8)] for g in maps]
    columns = [0]*56
    for i, row in enumerate(rows):
        for v in row:
            columns[v] |= 1 << i
    return rows, columns

def minimal_transversals(maps, limit):
    """Branch on a missed graph. Later siblings forbid the earlier chosen cells."""
    rows, columns = covers(maps)
    full = (1 << len(maps))-1
    solutions = set()
    visited = 0
    def visit(missing, chosen, free):
        nonlocal visited
        visited += 1
        if not missing:
            for skip in chosen:
                cov = 0
                for v in chosen:
                    if v != skip:
                        cov |= columns[v]
                if cov == full:
                    return
            solutions.add(tuple(sorted(chosen)))
            return
        slots = limit-len(chosen)
        if slots <= 0:
            return
        counts = {i:(c & missing).bit_count() for i,c in enumerate(columns) if free>>i&1}
        if sum(sorted(counts.values(), reverse=True)[:slots]) < missing.bit_count():
            return
        pending = missing
        best_score = (8,0)
        best = []
        while pending:
            one = pending & -pending
            candidates = [v for v in rows[one.bit_length()-1] if free>>v&1]
            if not candidates:
                return
            score = (len(candidates),sum(counts[v] for v in candidates))
            if score < best_score:
                best_score,best = score,candidates
            pending ^= one
        for v in sorted(best,key=counts.get,reverse=True):
            free ^= 1 << v
            visit(missing & ~columns[v],chosen+(v,),free)
    visit(full,(),(1<<56)-1)
    return solutions, visited

def orbit_representatives(blockers):
    # Images act by GL(3,2) fixing the projected third hole, which is 1.
    gl = linear_maps(3)
    target = [h for h in gl if h[1]==1]
    assert len(gl)==168 and len(target)==24
    unseen = set(blockers)
    reps = []
    while unseen:
        pat = min(unseen)
        orbit = {tuple(sorted((g[j//8+1]-1)*8+h[j%8] for j in pat))
                 for g in gl for h in target}
        assert orbit <= unseen
        unseen.difference_update(orbit)
        reps.append((pat,len(orbit)))
    return reps

def projected(w, direction):
    # In 4-bit physical coordinates, project along 01,02,03 respectively.
    if direction==1:
        return w >> 1
    if direction==2:
        return 2*(w//4)+(w%2)
    if direction==3:
        return 2*(w//4)+((w ^ (w//2))%2)
    raise ValueError(direction)

def complete_lifts(maps, reps):
    # Pair 0,1 is covered by construction. The other two hole pairs are
    # 0,2 and 1,2. Every physical query has a mask of maps hit for each.
    columns, relevant = [], []
    for y,delta in ((0,2),(1,3)):
        hit = [0]*112
        per_graph = []
        for i,g in enumerate(maps):
            row = [16*(x-1)+w for x in range(1,8) for w in range(16)
                   if projected(w^y,delta)==g[x]]
            assert len(row)==14
            for v in row:
                hit[v] |= 1 << i
            per_graph.append(row)
        columns.append(hit)
        relevant.append(per_graph)
    full = (1 << len(maps))-1
    checked = 0
    successes = 0
    for pat,_ in reps:
        assert len(pat) in (12,13)
        def lift(i,h1,h2):
            nonlocal checked,successes
            if i<len(pat):
                for v in (2*pat[i],2*pat[i]+1):
                    lift(i+1,h1|columns[0][v],h2|columns[1][v])
                return
            checked+=1
            a,b=full^h1,full^h2
            if not (a|b):
                successes+=1
            elif len(pat)==12:
                side=int(not a)
                u=a or b
                first=(u & -u).bit_length()-1
                if any((a & ~columns[0][v])==0 and (b & ~columns[1][v])==0
                       for v in relevant[side][first]):
                    successes+=1
        lift(0,0,0)
    return checked,successes

def conditional_bounds(maps):
    # Graph counts at z given a fixed unqueried value at a distinct x.
    counts={}
    for u in range(8):
        fs=[g for g in maps if g[1]==u]
        most=max(max(Counter(g[z] for g in fs).values()) for z in range(2,8))
        counts[u]=(len(fs),most)
    assert counts[0]==(42,6)
    assert all(counts[u]==(36,6) for u in range(1,8))
    return {'zero':counts[0],'nonzero':counts[1]}

def run():
    maps=linear_maps(2)
    assert len(maps)==294
    blocks,nodes=minimal_transversals(maps,13)
    zero=tuple(8*j for j in range(7))
    full_rows={tuple(8*j+k for k in range(8)) for j in range(7)}
    assert {b for b in blocks if len(b)<=11}=={zero}|full_rows
    hist=Counter(map(len,blocks))
    assert hist=={7:1,8:7,12:196,13:5586}
    reps=orbit_representatives([s for s in blocks if len(s)>8])
    number,success=complete_lifts(maps,reps)
    assert len(reps)==35 and number==270336 and success==0
    return {'rank_two_maps':len(maps),'conditional_fiber_and_max_coverage':conditional_bounds(maps),
            'support_maps_per_hole_pair':294*4*8,
            'size_13_search_nodes':nodes,'minimal_blocker_counts':dict(sorted(hist.items())),
            'exceptional_orbit_counts':dict(sorted(Counter(len(s) for s,w in reps).items())),
            'sum_exceptional_orbit_sizes':sum(w for s,w in reps),
            'binary_lifts_tested':number,'successful_lifts_at_most_13_with_optional_cell':success,
            'stack_required_by_three_holes':12,'least_exterior_for_72_query_frame':14,
            'maximum_frame_weight':58,'minimum_deletions_from_standard_75':17}
if __name__=='__main__':
    print(json.dumps(run(),indent=2))
