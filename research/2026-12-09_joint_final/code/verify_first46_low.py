"""Necessary exterior batch-two size for a hard response of the first46 mask."""
from itertools import product,combinations
import json
from audit import affine

def run():
    first=[(x,y) for x in (0,1,2,4) for y in range(4,16) if (x,y) not in ((0,4),(1,4))]
    families=[]
    for u,v,w in product(range(5),range(5),range(4)):
        group=[affine((u,v,8,w,t)) for t in range(16)]
        group=[g for g in group if len(set(g))==16]
        if group:families.append(group)
    assert len(families)==48 and all(len(f)==8 for f in families)
    graphs=[g for f in families for g in f]
    assert len(set(graphs))==384
    assert all({(x,y) for x,y in first if g[x]==y}=={(2,8)} for g in graphs)
    inside=[(x,y) for x in range(8) for y in range(16) if (x,y) not in first and any(g[x]==y for g in graphs)]
    masks=[sum(1<<i for i,f in enumerate(families) if f[0][x]==y) for x,y in inside]
    assert len(inside)==42 and max(m.bit_count() for m in masks)==12
    max_pair=max((a&b).bit_count() for a,b in combinations(masks,2))
    assert max_pair==4
    outside=[(x,y) for x in range(8,16) for y in range(16)]
    max_outer=max(sum(g[x]==y for g in graphs) for x,y in outside)
    assert max_outer==40
    # The universal inequalities give b>=6; b=6 permits only a<=1,
    # while b=7 permits only a<=4.
    cases={b:[a for a in range(43) if 36*a+43*b<=720 and 28*b>=156+9*a] for b in (6,7)}
    assert cases=={6:[0,1],7:[0,1,2,3,4]}
    b6=[]
    for a in cases[6]:
        residual=3*(48-12*a);last=25-a-6
        assert 10*residual>40*last
        b6.append(dict(inside=a,residual_at_least=residual,needed=10*residual,capacity=40*last))
    assert 10*104>40*18 # a=0,b=7
    b7a1=[]
    for d in range(8,13):
        n=104-3*d;maximum=max(24,min(40,48-d))
        assert 10*n>17*maximum
        b7a1.append(dict(inside_hit_families=d,residual_at_least=n,needed=10*n,capacity=17*maximum))
    assert 96+max_pair<104 # a=2,3,4,b=7
    return dict(first=46,first_hit=[2,8],supports=384,restrictions=48,
                inside_addresses=42,max_inside_families=12,max_two_inside_intersection=4,
                maximum_outer_incidence=40,b6=b6,b7_a0=dict(needed=1040,capacity=720),
                b7_a1=b7a1,b7_a234=dict(unhit_upper=100,unhit_lower=104),
                conclusion='Any total-71 three-batch protocol with this first mask must use at least eight exterior queries in batch two on this first response.',
                final_joint_support_phase='allowed',global_first46_status='not excluded')
if __name__=='__main__':print(json.dumps(run(),indent=2))
