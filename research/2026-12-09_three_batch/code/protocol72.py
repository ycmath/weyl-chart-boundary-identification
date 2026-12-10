"""Three batches with total at most72 for every signed affine permutation on16 inputs."""
from functools import lru_cache
from itertools import permutations
from collections import Counter
import json
import numpy as np
from protocol import maps,affine,feature,completion,interpolate_signs,FRAME,FIRST_INPUTS

FIRST=tuple((x,y)for x in FIRST_INPUTS for y in range(3,16))
TRIPLE_POLICIES={
 (3,4,8):[(8,0),(8,1),(8,12),(8,13),(8,14),(12,5),(12,6),(12,7),(12,9),(12,10),(12,11),(4,0),(4,1)],
 (4,8,15):[(8,0),(8,1),(8,5),(8,6),(8,7),(8,12),(8,13),(8,14),(12,12),(12,13),(12,14),(4,0),(4,1)]}


@lru_cache(None)
def transformed_policies():
    G=maps()
    stab=G[np.isin(G[:,:3],(0,1,2)).all(axis=1)]
    assert len(stab)==576
    policies={}
    for representative,query in TRIPLE_POLICIES.items():
        for perm in permutations(range(3)):
            inverse=[perm.index(i) for i in range(3)]
            change=affine(dict(zip(FRAME,[*inverse,4,8])))
            for g in stab:
                key=tuple(int(g[representative[i]])for i in perm)
                if key not in policies:policies[key]=tuple((change[x],int(g[y])) for x,y in query)
    assert len(policies)==384
    return policies


def possible_maps(images):
    missing=[x for x in FIRST_INPUTS if x not in images]
    answer=[]
    for values in permutations((0,1,2),len(missing)):
        given={**images,**dict(zip(missing,values))}
        for t in range(16):
            g=affine({**given,8:t})
            if len(set(g))==16:answer.append(g)
    assert answer
    return answer


def plan_second(images):
    G=possible_maps(images)
    missing=[x for x in FIRST_INPUTS if x not in images]
    if not missing:
        return [(8,g[8]) for g in G[:-1]],G
    if len(missing)==1:
        known=sorted(images)
        key=tuple(images[x]for x in known)
        if key in transformed_policies():
            input_change=affine(dict(zip(FRAME,[*known,missing[0],8])))
            return [(input_change[x],y)for x,y in transformed_policies()[key]],G
        unknown=sorted({g[missing[0]]for g in G})
        distinguish=[(missing[0],y)for y in unknown[:-1]]
    else:
        distinguish=[(x,y)for x in missing[:2]for y in (0,1)]
    # A target output outside every candidate image of H identifies the
    # outside preimage in seven frozen probes, for any restriction on H.
    common=set(range(16))
    for g in G:common.difference_update(g[:8])
    assert common,(images,missing)
    target=min(common)
    return distinguish+[(x,target)for x in range(8,15)],G


def recover(read_batch):
    first=read_batch(list(FIRST))
    images={x:y for (x,y),s in zip(FIRST,first)if s}
    signs={x:s for (x,y),s in zip(FIRST,first)if s}
    second,candidates=plan_second(images)
    response=read_batch(second)
    remaining=[g for g in candidates if all(bool(s)==(g[x]==y)for (x,y),s in zip(second,response))]
    assert len(remaining)==1
    g=remaining[0]
    signs.update({x:s for (x,y),s in zip(second,response)if s})
    third=[(x,g[x])for x in completion(signs)]
    answers=read_batch(third)
    assert all(answers)
    signs.update({x:s for (x,y),s in zip(third,answers)})
    return g,interpolate_signs(signs)


def verify_supports():
    G=maps();V=G[:,FIRST_INPUTS].copy();V[V<3]=255
    keys,inverse=np.unique(V,axis=0,return_inverse=True)
    order=np.argsort(inverse,kind='stable');cuts=np.r_[0,np.cumsum(np.bincount(inverse))]
    hist=Counter();case_hist=Counter();first_hist=Counter();ranks=Counter()
    signed_fixtures={}
    worst=None
    for i,key in enumerate(keys):
        images={x:int(y)for x,y in zip(FIRST_INPUTS,key)if y!=255}
        Q,C=plan_second(images)
        assert len(Q)==len(set(Q)) and not set(Q)&set(FIRST)
        assert sorted(C)==sorted(map(tuple,G[order[cuts[i]:cuts[i+1]]]))
        parts=set()
        for g in C:
            response=tuple(g[x]==y for x,y in Q)
            assert response not in parts
            parts.add(response)
            seen=set(images)|{x for (x,y),v in zip(Q,response)if v}
            third=completion(seen)
            total=52+len(Q)+len(third)
            assert total<=72,(images,g,Q,total)
            hist[total]+=1;case_hist[(len(images),len(Q))]+=1;first_hist[len(images)]+=1;ranks[11-len(third)]+=1
            kind=(len(images),len(Q),len(third))
            if kind not in signed_fixtures:signed_fixtures[kind]=g
            if total==72 and worst is None:worst=dict(basis_images=[g[x]for x in FRAME],first_images=images,second=Q,second_hit_inputs=sorted(seen-set(images)),third_inputs=third)
    assert sum(hist.values())==322560 and max(hist)==72
    receipt=dict(supports=len(G),first_signatures=len(keys),cost_histogram=dict(sorted(hist.items())),
                 first_hits=dict(sorted(first_hist.items())),rank_after_second=dict(sorted(ranks.items())),
                 cases=[dict(first_hits=h,second_queries=m,supports=n)for (h,m),n in sorted(case_hist.items())],worst_witness=worst)
    return receipt,signed_fixtures


def verify_signs(fixtures):
    count=0
    for g in fixtures.values():
        for anf in range(2048):
            P=tuple(-1 if (feature(x)&anf).bit_count()%2 else 1 for x in range(16))
            asked=set();batches=[]
            def reader(Q):
                assert len(set(Q))==len(Q) and not set(Q)&asked
                asked.update(Q);batches.append(Q)
                return [P[x] if g[x]==y else 0 for x,y in Q]
            got=recover(reader)
            assert got==(g,P) and len(asked)<=72 and len(batches)==3
            count+=1
    return dict(support_fixtures=len(fixtures),quadratic_phases_per_fixture=2048,full_signed_recoveries=count)


if __name__=='__main__':
    receipt,fixtures=verify_supports()
    print(json.dumps(dict(supports=receipt,phases=verify_signs(fixtures)),indent=2))
