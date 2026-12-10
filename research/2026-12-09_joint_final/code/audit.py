"""Independent exact geometry audit for joint-final first48/first50 bounds."""
from collections import Counter
from itertools import combinations
import json

def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            k=v.bit_length()-1
            if k in pivots:v^=pivots[k]
            else:pivots[k]=v;break
    return len(pivots)

def feature(x):
    bits=[1]+[(x>>i)&1 for i in range(4)]
    bits += [((x>>i)&(x>>j)&1) for i,j in combinations(range(4),2)]
    return sum(bit<<i for i,bit in enumerate(bits))

def affine(images):
    base=images[0];directions=[base^y for y in images[1:]];answer=[]
    for x in range(16):
        y=base
        for i,d in enumerate(directions):
            if x>>i&1:y^=d
        answer.append(y)
    return tuple(answer)

def make_families(which):
    if which==48:
        assignments=[(u,v)for u in range(4)for v in range(4)if u!=v]
        known={0:4,1:8}
        first=[(x,y)for x in (0,1,2,4)for y in range(4,16)]
        frame=lambda u,v,t:(4,8,u,v,t)
    else:
        assignments=[(u,v)for u in range(5)for v in range(3)if u!=v]
        known={1:5,2:8}
        first=[(x,y)for x in (0,1,2,4)for y in range(3,16)
               if (x,y)not in ((0,3),(0,4))]
        frame=lambda u,v,t:(u,5,8,v,t)
    families=[]
    for u,v in assignments:
        family=[affine(frame(u,v,t))for t in range(16)]
        family=[g for g in family if len(set(g))==16]
        assert len(family)==8
        assert all({x:y for x,y in first if g[x]==y}==known for g in family)
        families.append(family)
    return assignments,families,known,first

def component_sizes(left,right):
    neighbors=[set()for _ in range(16)]
    for i,g in enumerate(left):
        for j,h in enumerate(right):
            if any(g[x]==h[x]for x in range(8,16)):
                neighbors[i].add(8+j);neighbors[8+j].add(i)
    remaining=set(range(16));sizes=[]
    while remaining:
        reached=set();todo=[min(remaining)]
        while todo:
            x=todo.pop()
            if x not in reached:reached.add(x);todo.extend(neighbors[x]-reached)
        remaining-=reached;sizes.append(len(reached))
    return tuple(sorted(sizes))

def audit_geometry(which):
    assignments,families,known,first=make_families(which)
    graphs=[g for family in families for g in family]
    assert len(graphs)==len(set(graphs))==96
    inside=[(x,y)for x in range(8)for y in range(16)
            if (x,y)not in first and any(g[x]==y for g in graphs)]
    outside=[(x,y)for x in range(8,16)for y in range(16)
             if any(g[x]==y for g in graphs)]
    incidence=lambda cell:sum(g[cell[0]]==cell[1]for g in graphs)
    maxima=[max(map(incidence,inside)),max(map(incidence,outside))]
    assert maxima==[32,8 if which==48 else 9]
    for family in families:
        for g,h in combinations(family,2):
            agreement=[x for x in range(16)if g[x]==h[x]]
            assert agreement==list(range(8)) and rank(map(feature,agreement))==7
    comps=Counter();complete=Counter();shared_unread=Counter()
    for i,j in combinations(range(12),2):
        left,right=families[i],families[j]
        shared=[x for x in range(8)if left[0][x]==right[0][x]]
        assert len(shared)<=4
        unread=len(set(shared)-known.keys());assert unread<=2
        shared_unread[unread]+=1
        sizes=component_sizes(left,right);comps[sizes]+=1
        for g in left:
            for h in right:
                c=rank(feature(x)for x in range(16)if g[x]==h[x])
                assert c<=7
                complete[sizes,c]+=1
    if which==48:
        assert comps=={(2,)*8:36,(4,)*4:30}
        fourfold={}
        for a in (1,2):
            found=[]
            for cells in combinations(inside,a):
                active=[i for i,fam in enumerate(families)
                        if all(fam[0][x]==y for x,y in cells)]
                if len(active)>=4:
                    assert len(active)==4
                    assert len({assignments[i][0]^assignments[i][1]for i in active})==1
                    assert all(sum(fam[0][x]==y for x,y in cells)in (0,a)
                               for fam in families)
                    found.append(cells)
            fourfold[a]=len(found)
        assert fourfold=={1:6,2:3}
    else:
        assert comps=={(2,)*8:29,(4,)*4:35,(8,8):2}
        fourfold=None
    return dict(first=which,supports=96,families=12,inside_addresses=len(inside),
                outside_addresses=len(outside),incidence_maxima=maxima,
                shared_unread_inside_histogram=dict(sorted(shared_unread.items())),
                component_histogram={' '.join(map(str,k)):v for k,v in sorted(comps.items())},
                agreement_rank_histogram=[dict(components=sizes,rank=c,pairs=n)
                                          for (sizes,c),n in sorted(complete.items())],
                fourfold_all_inside_hit_patterns=fourfold)

def audit_integer_cases():
    case48=[(a,b)for a in range(23)for b in range(113)
            if b>=11 and a+b>=12 and 8*a+11*b<=168 and 33*a+9*b>=190]
    case50=[(a,b)for a in range(29)for b in range(113)
            if b>=10 and 64*a+87*b<=1152 and 33*a+10*b>=190]
    assert case48==[(3,11),(3,12),(3,13),(4,11),(4,12),(5,11)]
    assert case50==[(3,10),(3,11),(4,10)]
    margins48=[10-(23-a-b)for a,b in case48]
    margins50=[10-(21-a-b)for a,b in case50]
    assert min(margins48)>=1 and min(margins50)>=2
    return dict(first48=case48,first50=case50,
                forbidden_exterior_weight01_margin_first48=margins48,
                forbidden_exterior_weight01_margin_first50=margins50)

def audit_components():
    result=[]
    for n in (2,4,8):
        lower=(2*n+2)//3
        for q in range(lower):assert 2*n-q>2*q
        onezero=(2*(n-1)+2)//3
        assert lower-onezero<=1
        result.append(dict(vertices=n,nonzero_lower=lower,one_zero_lower=onezero))
    return result

def main():
    return dict(status='passed',geometry=[audit_geometry(48),audit_geometry(50)],
                integer_cases=audit_integer_cases(),lowweight_component_bounds=audit_components(),
                important_correction='Matching components can have agreement rank 7. Only c<=7 is used.',
                scope='Fixed first48 and first50 masks, allowing final joint support and phase recovery.')

if __name__=='__main__':print(json.dumps(main(),indent=2))
