"""The all-zero first response of a46-cell opening has a71-query completion."""
from itertools import permutations
from collections import Counter
import json
from protocol import FRAME,affine,completion,feature
FIRST=[(x,y)for x in (0,1,2,4)for y in range(4,16)if (x,y)not in [(0,4),(1,4)]]
INNER=[(3,5),(3,6),(5,5),(5,6),(2,0),(2,1),(2,2),(0,4)]
SECOND=INNER+[(8,y)for y in range(8,15)]

def infer(response):
    def read_value(x,values):
        hits=[y for (xx,y),v in response.items()if xx==x and v]
        if hits:return hits[0]
        unseen=[y for y in values if (x,y)not in response]
        assert len(unseen)==1
        return unseen[0]
    a=read_value(3,[5,6,7])^4
    b=read_value(5,[5,6,7])^4
    v=read_value(2,range(4));u=v^a;w=u^b
    pair=[4,u]if response[(0,4)]else[u,4]
    last=read_value(8,range(8,16))
    return affine(dict(zip(FRAME,pair+[v,w,last])))

def run():
    costs=Counter();rank=Counter();all_signs=0
    signatures=set();Gs=[]
    for pos in (0,1):
        for seq in permutations(range(4),3):
            images=list(seq);images.insert(pos,4)
            for t in range(8,16):
                g=affine(dict(zip(FRAME,images+[t])))
                assert all(g[x]!=y for x,y in FIRST)
                response=tuple(g[x]==y for x,y in SECOND)
                assert response not in signatures;signatures.add(response)
                assert infer(dict(zip(SECOND,response)))==g
                seen={x for (x,y),v in zip(SECOND,response)if v}
                third=completion(seen)
                cost=46+len(SECOND)+len(third)
                assert cost<=71
                costs[cost]+=1;rank[11-len(third)]+=1
                Gs.append(g)
    assert len(Gs)==384
    # Every quadratic coefficient word is compatible with the first all-zero
    # branch. Verify all later replies preserve support inference.
    for g in Gs:
        for coefficients in range(2048):
            r={(x,y):(-1 if (feature(x)&coefficients).bit_count()%2 else 1)if g[x]==y else 0 for x,y in SECOND}
            assert infer(r)==g
            all_signs+=1
    return dict(first=46,second=len(SECOND),supports=len(Gs),all_signed_support_inferences=all_signs,
                middle=SECOND,cost_histogram=dict(sorted(costs.items())),rank_after_second=dict(sorted(rank.items())))
if __name__=='__main__':print(json.dumps(run(),indent=2))
