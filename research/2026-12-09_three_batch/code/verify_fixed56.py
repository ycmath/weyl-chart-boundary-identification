"""Integer replay of the normalized 16-support obstruction for fixed first 56."""
from collections import Counter
from itertools import combinations,product
import json

def parity(x):
    return x.bit_count()&1

def rank(rows):
    basis={}
    for row in rows:
        while row:
            i=row.bit_length()-1
            if i in basis:row^=basis[i]
            else:basis[i]=row;break
    return len(basis)

def feature(x):
    mon=[1]+[(x>>i)&1 for i in range(4)]
    mon += [((x>>i)&1)*((x>>j)&1) for i,j in combinations(range(4),2)]
    return sum(a<<i for i,a in enumerate(mon))

def phi(points):
    return rank(feature(x) for x in points)

def affine(a,t,x):
    z=x&7
    return z ^ (a if (1 ^ parity(z&6)) else 0) if x<8 else t ^ z ^ (a if parity(z&6) else 0)

def run():
    first={(x,y) for x in (0,1,2,4) for y in range(2,16)}
    maps=[[affine(a,t,x) for x in range(16)] for a in range(2) for t in range(8,16)]
    for g in maps:
        assert sorted(g)==list(range(16))
        assert all((g[x]^g[y]^g[0])==g[x^y] for x in range(16) for y in range(16))
        assert {(x,y) for x,y in first if g[x]==y}=={(2,2),(4,4)}
    common=[x for x in range(16) if len({g[x] for g in maps})==1]
    assert common==[2,3,4,5] and phi(common)==4 and phi(range(8))==7 and phi([2,4])==2
    kinds=Counter()
    for x,y in product(range(16),repeat=2):
        if (x,y) in first:continue
        hits=tuple(i for i,g in enumerate(maps) if g[x]==y)
        if not hits:continue
        if x<8:
            if len(hits)==16:kinds['shared_internal']+=1
            elif hits==tuple(range(8)):kinds['only_assignment_0']+=1
            elif hits==tuple(range(8,16)):kinds['only_assignment_1']+=1
            else:raise AssertionError((x,y,hits))
        else:
            assert len(hits)==2 and hits[0]<8<=hits[1]
            kinds['external']+=1
    assert kinds==dict(shared_internal=2,only_assignment_0=4,only_assignment_1=4,external=64)
    agreements=Counter()
    for g,f in combinations(maps,2):
        c=phi(x for x in range(16) if g[x]==f[x]);assert c<=7;agreements[c]+=1
    patterns=Counter();minimum=100
    for h,u0,u1,t in product(range(3),range(5),range(5),range(17)):
        s=h+u0+u1+t
        if s>16:continue
        if t<=6:
            bound=37+max(u0,u1)-3*t;tag='at_most_six_external'
        elif t==7:
            bound=16+max(u0,u1) if u0+u1 else 20;tag='seven_external'
        elif t==8 and not u0+u1:
            # Either some candidate misses all eight, or every second
            # response matches a pair with exactly one exterior hit.
            bound=min(17,20);tag='eight_external_no_exclusive'
        else:
            assert max(7*t+8*u0,7*t+8*u1)>56
            bound=17;tag='averaged_eight_misses'
        assert bound>=17
        patterns[tag]+=1;minimum=min(minimum,bound)
    return dict(first_queries=56,initial_supports=16,initial_rank=2,
                relevant_new_cells=dict(kinds),pair_agreement_rank=dict(sorted(agreements.items())),
                count_patterns_checked=sum(patterns.values()),pattern_classes=dict(patterns),
                second_and_third_lower=minimum,total_lower=56+minimum)
if __name__=='__main__':print(json.dumps(run(),ensure_ascii=False,indent=2))
