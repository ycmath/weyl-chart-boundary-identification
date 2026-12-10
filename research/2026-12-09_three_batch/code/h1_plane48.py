"""The 192-map first48 branch with three missing basis images: 48+14+9."""
from itertools import permutations,product
from collections import Counter
import json
from verify_fixed56 import feature,rank

B=(0,1,2,4,8)

def affine(images,x):
    b=images[0]
    for i in range(4):
        if x>>i&1:b^=images[i+1]^images[0]
    return b

def infer(first_response,second_response):
    a=first_response[4]
    def find(x,allowed):
        hits=[y for (xx,y),v in second_response.items() if xx==x and v]
        if hits:return hits[0]
        remaining=[y for y in allowed if (x,y) not in second_response]
        assert len(remaining)==1
        return remaining[0]
    z=find(0,range(4))
    image5=find(5,[a^1,a^2,a^3]);image6=find(6,[a^1,a^2,a^3])
    t=find(8,range(8,16))
    return (z,z^a^image5,z^a^image6,a,t)

def run():
    first=tuple((x,y) for x in (0,1,2,4) for y in range(4,16))
    second=tuple([(0,y) for y in range(3)]+[(x,y) for x in (5,6) for y in (5,6)]+[(8,y) for y in range(8,15)])
    assert len(second)==14 and not set(first)&set(second)
    hist=Counter();worst=[]
    for z,w,v in permutations(range(4),3):
        for t in range(8,16):
            params=(z,w,v,4,t);g=[affine(params,x) for x in range(16)]
            assert len(set(g))==16
            first_hit={(x,y) for x,y in first if g[x]==y};assert first_hit=={(4,4)}
            responses={(x,y):g[x]==y for x,y in second}
            assert infer({4:4},responses)==params
            observed=sorted({x for x,y in (*first,*second) if g[x]==y})
            r=rank(feature(x) for x in observed)
            assert r>=2 and r==len(observed)
            third=[];vec=[feature(x) for x in observed]
            for x in range(16):
                if rank(vec+[feature(x)])>len(vec):
                    vec.append(feature(x));third.append(x)
            assert len(vec)==11 and len(third)==11-r
            assert all((x,g[x]) not in (*first,*second) for x in third)
            total=48+14+len(third);hist[total]+=1
            if total==71:worst.append(dict(basis_images=params,second_hits=[list(k) for k,vv in responses.items() if vv],third_inputs=third))
    assert sum(hist.values())==192 and max(hist)==71
    return dict(first=48,second=14,branch='exactly one first hit, normalized at input4/output4',
                maps_checked=sum(hist.values()),total_histogram=dict(sorted(hist.items())),worst=worst)
if __name__=='__main__':print(json.dumps(run(),indent=2))
