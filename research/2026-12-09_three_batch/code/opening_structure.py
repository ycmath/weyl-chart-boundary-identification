"""Check the first-hit difference bound and the affine switch used in its proof."""
from collections import Counter
from itertools import combinations
import json
from random import Random
import numpy as np
from opening_bound import maps,support_bound


def first_cells(rows):
    return [(x,y) for x,r in enumerate(rows) for y in range(16) if r>>y&1]

def switch_witness(first,g,x,y):
    """When direction redundancy is zero, find a first-hit reducing switch."""
    a=x^y;v=g[x]^g[y]
    zero=[u for u,z in first if z==g[u]^v]
    candidates=[]
    for form in range(32):
        if (form&a).bit_count()%2 or (form&(16|x)).bit_count()%2!=1:continue
        count=sum((form&(16|u)).bit_count()%2 for u in zero)
        if count<=1:candidates.append(form)
    assert candidates
    form=min(candidates)
    switched=[z^(v if (form&(16|u)).bit_count()%2 else 0) for u,z in enumerate(g)]
    assert sorted(switched)==list(range(16))
    old=sum(g[u]==z for u,z in first);new=sum(switched[u]==z for u,z in first)
    assert new<old
    return form

def run():
    seed=20261209071;rng=Random(seed)
    G=np.array(maps(4),dtype=np.uint8)
    openings=[]
    for holes in ((),(0,),(0,1),(0,1,2),(0,1,2,3)):
        openings.append([sum(1<<y for y in range(16) if y not in holes) if x in (0,1,2,4) else 0 for x in range(16)])
    for n in range(40):
        F={(x,y) for x in (0,1,2,4) for y in range(16)}
        remove=rng.sample(sorted(F),n%17);F.difference_update(remove)
        openings.append([sum(1<<y for xx,y in F if xx==x) for x in range(16)])
    supports=0;hist=Counter()
    for rows in openings:
        hit=((np.array(rows,dtype=np.uint16)[None,:]>>G)&1).sum(axis=1)
        minimum=int(hit.min());ids=np.flatnonzero(hit==minimum)
        take=sorted(set([int(i) for i in ids[:16]]+[int(ids[rng.randrange(len(ids))]) for _ in range(16)]))
        first=first_cells(rows)
        for i in take:
            g=list(map(int,G[i]));Z=[x for x,z in first if g[x]==z]
            delta={x^y for x,y in combinations(Z,2)}
            cert=support_bound(first,g)
            assert cert['excess_over_fully_adaptive']>=len(delta)
            supports+=1;hist[minimum]+=1
    # Test the constructive lemma also on non-minimizing supports, where it
    # really produces a smaller first transcript whenever its rank premise holds.
    switches=0
    for _ in range(600):
        first=rng.sample([(x,y) for x in range(16) for y in range(16)],rng.randrange(15,100))
        g=list(map(int,G[rng.randrange(len(G))]));Z=[x for x,z in first if g[x]==z]
        cert=support_bound(first,g);zero_rank={d['displacement']:d for d in cert['directions']}
        for x,y in combinations(Z,2):
            d=zero_rank[g[x]^g[y]]
            if d['negative_count']==d['rank']:
                switch_witness(first,g,x,y);switches+=1
    return dict(seed=seed,supports_for_minimum_search=len(G),opening_masks=len(openings),
                minimum_supports_checked=supports,first_minimum_histogram=dict(sorted(hist.items())),
                improving_switches_checked=switches,violations=0)
if __name__=='__main__':print(json.dumps(run(),indent=2))
