"""Three frozen batches for a signed AGL(4,2) graph; all control arithmetic exact."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json
import numpy as np

FIRST_INPUTS=(0,1,2,4)
FRAME=(0,1,2,4,8)
FIRST=tuple((x,y) for x in FIRST_INPUTS for y in range(2,16))


def feature(x):
    monomials=[1]+[(x>>i)&1 for i in range(4)]
    monomials += [((x>>i)&(x>>j))&1 for i,j in combinations(range(4),2)]
    return sum(b<<i for i,b in enumerate(monomials))


def insert(pivots,word):
    while word:
        k=word.bit_length()-1
        if pivots[k]:word^=pivots[k]
        else:pivots[k]=word;return True
    return False


def affine(images):
    o=images[0]
    return tuple(o ^ ((images[1]^o) if x&1 else 0) ^ ((images[2]^o) if x&2 else 0)
                 ^ ((images[4]^o) if x&4 else 0) ^ ((images[8]^o) if x&8 else 0)
                 for x in range(16))


@lru_cache(None)
def maps():
    table=np.arange(16,dtype=np.uint8).reshape(-1,1)
    for _ in range(4):
        i,y=np.nonzero(~(table[:,:,None]==np.arange(16)).any(axis=1))
        block=table[i]
        table=np.concatenate([block,block ^ block[:,:1] ^ y.astype(np.uint8)[:,None]],axis=1)
    assert table.shape==(322560,16)
    return table


def possible_maps(images):
    missing=[x for x in FIRST_INPUTS if x not in images]
    branches=[{}] if not missing else [dict(zip(missing,[d] if len(missing)==1 else [d,1-d])) for d in range(2)]
    result=[]
    for extra in branches:
        known={**images,**extra}
        for y in range(16):
            g=affine({**known,8:y})
            if len(set(g))==16:result.append(g)
    assert len(result) in (8,16)
    return result


def plan_second(images):
    """One signed first transcript gives images. This function reads no oracle."""
    candidates=possible_maps(images)
    missing=[x for x in FIRST_INPUTS if x not in images]
    if len(candidates)==8:
        return [(8,g[8]) for g in candidates[:-1]],candidates
    pivot=missing[0]
    a=[g for g in candidates if g[pivot]==0]
    b={g[8]:g for g in candidates if g[pivot]==1}
    mates=[]
    for g in a:
        target=g[8] if g[8] in b else g[8]^1
        mate=b[target]
        x=next(x for x in range(8,16) if g[x]==mate[x])
        mates.append((mate[8],(x,g[x])))
    assert len({m[0] for m in mates})==8
    points=[(pivot,0)]+[cell for _,cell in mates[:-1]]
    assert len(points)==8 and len(set(points))==8
    return points,candidates


def completion(seen_inputs):
    pivots=[0]*11
    for x in sorted(seen_inputs):insert(pivots,feature(x))
    ask=[]
    for x in range(16):
        if insert(pivots,feature(x)):ask.append(x)
    assert sum(bool(v) for v in pivots)==11
    return ask


def interpolate_signs(signs):
    pivots=[None]*11
    for x,value in signs.items():
        word=feature(x);right=int(value<0)
        while word:
            j=word.bit_length()-1
            if pivots[j] is None:pivots[j]=(word,right);break
            word^=pivots[j][0];right^=pivots[j][1]
        if not word:assert right==0
    assert all(v is not None for v in pivots)
    answer=[]
    for x in range(16):
        word=feature(x);right=0
        while word:
            j=word.bit_length()-1;word^=pivots[j][0];right^=pivots[j][1]
        answer.append(-1 if right else 1)
    return tuple(answer)


def recover(read_batch):
    first=read_batch(list(FIRST))
    images={x:y for (x,y),s in zip(FIRST,first) if s}
    signs={x:s for (x,y),s in zip(FIRST,first) if s}
    second,candidates=plan_second(images)
    response=read_batch(second)
    candidates=[g for g in candidates if all(bool(s)==(g[x]==y) for (x,y),s in zip(second,response))]
    assert len(candidates)==1
    g=candidates[0]
    signs.update({x:s for (x,y),s in zip(second,response) if s})
    third=[(x,g[x]) for x in completion(signs)]
    values=read_batch(third)
    assert all(values)
    signs.update({x:s for (x,y),s in zip(third,values)})
    return g,interpolate_signs(signs)


def verify_supports():
    G=maps()
    hist=Counter();first_hist=Counter();middle_hist=Counter();rank_hist=Counter()
    # Group by the four visible images. Sign changes cannot alter the queries.
    visible=G[:,FIRST_INPUTS].copy()
    visible[visible<2]=255
    keys,indices,inverse=np.unique(visible,axis=0,return_index=True,return_inverse=True)
    order=np.argsort(inverse,kind="stable")
    sizes=np.bincount(inverse)
    starts=np.r_[0,np.cumsum(sizes)]
    for key,j in zip(keys,range(len(keys))):
        images={x:int(y) for x,y in zip(FIRST_INPUTS,key) if y!=255}
        second,candidates=plan_second(images)
        parts={}
        for g in candidates:
            response=tuple(g[x]==y for x,y in second)
            assert response not in parts
            parts[response]=g
            signs=set(images)|{x for (x,y),s in zip(second,response) if s}
            third=completion(signs)
            total=56+len(second)+len(third)
            assert total<=73
            hist[total]+=1;first_hist[len(images)]+=1
            middle_hist[len(second)]+=1;rank_hist[11-len(third)]+=1
        expected=G[order[starts[j]:starts[j+1]]]
        assert sorted(map(tuple,expected))==sorted(candidates)
    assert sum(hist.values())==322560 and max(hist)==73
    return dict(supports=322560,first_signatures=len(keys),cost_histogram=dict(sorted(hist.items())),
                first_hits=dict(sorted(first_hist.items())),second_sizes=dict(sorted(middle_hist.items())),
                rank_after_second=dict(sorted(rank_hist.items())))


def verify_signs():
    cases=[(1,0,2,4,15),(2,3,4,5,8),(2,3,4,0,8),(2,4,8,0,1),(0,2,4,8,1)]
    cases=[c for c in cases if len(set(affine(dict(zip(FRAME,c)))))==16]
    count=0
    for c in cases:
        g=affine(dict(zip(FRAME,c)))
        for anf in range(2048):
            P=tuple(-1 if (feature(x)&anf).bit_count()%2 else 1 for x in range(16))
            asked=set();batches=[]
            def reader(cells):
                assert not set(cells)&asked and len(cells)==len(set(cells))
                asked.update(cells);batches.append(cells)
                return [P[x] if g[x]==y else 0 for x,y in cells]
            got=recover(reader)
            assert got==(g,P) and len(batches)==3 and len(asked)<=73
            count+=1
    g=affine(dict(zip(FRAME,cases[0])))
    images={x:g[x] for x in FIRST_INPUTS if g[x]>=2}
    second,_=plan_second(images)
    assert second==[(0,0)]+[(8,y) for y in range(8,15)]
    assert all(g[x]!=y for x,y in second)
    third=completion(images)
    assert third==[0,1,3,5,6,8,9,10,12]
    return dict(signed_cases=count,regression_basis_images=list(cases[0]),
                regression_second=second,regression_third_inputs=third,total=73)


if __name__=='__main__':
    print(json.dumps(dict(supports=verify_supports(),phases=verify_signs()),indent=2))
