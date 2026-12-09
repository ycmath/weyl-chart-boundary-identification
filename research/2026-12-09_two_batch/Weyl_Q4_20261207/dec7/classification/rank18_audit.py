"""Rank-18 templates and a saturated three-map noncommon-plane fiber."""
from itertools import permutations
from collections import Counter
import json
from rank17 import erank,rank
from rank18 import classify18
from plane_counts import plane_optimum


def graph(labels):
    return tuple(x^(0,*labels)[x>>2] for x in range(16))


def extend(images):
    n=len(images)
    if n==16:
        yield tuple(images)
        return
    for y in range(16):
        if y not in images:
            yield from extend(images+[z^images[0]^y for z in images])


def all_fiber(G,hits):
    allowed=[{g[x] for g in G} for x in range(16)]
    # Read all addresses outside that union plus the common hit points.
    return [f for y in allowed[0] for f in extend([y])
            if all(f[x] in allowed[x] for x in range(16))]


def run():
    A=(0,0,0);B=(1,2,3)
    bridges=[tuple(0 if t==i else B[j] for t in range(3)) for i,j in permutations(range(3),2)]
    candidates=list(map(graph,[A,B,*bridges]))
    counts=Counter()
    for subset in range(64):
        gs=candidates[:2]+[g for k,g in enumerate(candidates[2:]) if subset>>k&1]
        optimum,_=plane_optimum(gs,range(4),range(4))
        for r in range(5):
            result=classify18(gs,range(r))
            assert result['accepted']==(optimum+4-r<=18)
            if result['accepted']:assert result['minimum']==optimum+4-r
            counts['bridge_comparisons']+=1
    extra=[graph(t) for t in ((0,0,0),(1,2,3),(0,1,1),(1,0,1),(1,1,0))]
    for mask in range(4):
        gs=extra[:3]+[x for i,x in enumerate(extra[3:]) if mask>>i&1]
        result=classify18(gs,range(4)); opt,_=plane_optimum(gs,range(4),range(4))
        assert result['minimum']==opt==18
        counts['one_overlap_comparisons']+=1
    A=tuple(range(16));B=tuple(x^(8 if x&1 else 0)^(4 if x&2 else 0) for x in range(16))
    C=tuple(x^(8 if x&4 else 0) for x in range(16))
    family=all_fiber((A,B,C),[0,8])
    assert set(family)=={A,B,C}
    assert classify18(family,[0,8])['minimum']==18
    counts['true_hinge_fiber']=len(family)
    # The pair-wise agreement lower capacity for the hinge depends on rank
    # 10 requiring two hyperplanes, rank 9 requiring a plane+hyperplane.
    agree=[erank([x for x in range(16) if g[x]==h[x]]) for g,h in ((A,B),(A,C),(B,C))]
    return dict(tests=counts,hinge_pair_ranks=agree)


if __name__=="__main__":
    print(json.dumps(run(),indent=2))
