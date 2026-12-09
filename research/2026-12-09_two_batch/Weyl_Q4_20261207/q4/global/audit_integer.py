"""Independent interval and separating-hyperplane replay at budget 74."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, floor, ceil
import json
from pathlib import Path
from functools import cache

M = 322560
N = 16


def profiles():
    states = set()
    for n in range(4):
        for types in combinations_with_replacement([(3,3), (5,1), (6,2), (7,3)], n):
            if sum(cost for _,cost in types) > 3:
                continue
            edges = 4*(15-n) + sum(e for e,_ in types)
            for h in range(5):
                if 15*h <= edges and any(len({a^b for a,b in combinations(pts,2)}) <= n
                                          for pts in combinations(range(16),h)):
                    states.add((edges+h,h))
    return sorted(states)


@cache
def cap(j, v):
    if v < 15:
        return int(v >= 11)
    if v == 15:
        return 2
    if j == 0 or (j < 5 and (v > 18 or (v == 18 and j < 3))):
        return M
    # Realize common-image candidates as maps on all sixteen original inputs.
    allowed = (v-7)//4
    for size in range(1,9):
        possible = False
        for forms in combinations(range(1,8),size-1):
            maps = [tuple(range(16))]
            for a in forms:
                maps.append(tuple(x ^ (8*((a & x).bit_count()%2)) for x in range(16)))
            same = sum(len({g[x] for g in maps}) == 1 for x in range(16))
            if same < j:
                continue
            freqs = [sum(g[x]==y for g in maps) for x in range(16) for y in (x,x^8)]
            if sum(sorted(freqs,reverse=True)[:v]) >= 11*size:
                possible=True
                break
        if possible:
            allowed=max(allowed,size)
    return allowed


def audit():
    weight_lists=json.loads(Path(__file__).with_name('separators74.json').read_text())
    cases=0
    minimum_gap=None
    for p,h in profiles():
        coeff=70-p
        top_hit=min(16,(p+15*coeff)//16)
        q,r=divmod(p,16)
        base_degrees=(16-r)*q*q+r*(q+1)**2
        max_pairs=floor(comb(p,2)+p-max(Fraction(p*p+256*p-225*coeff**2,32),base_degrees))
        min_pairs=ceil(Fraction((16-r)*comb(q,2)+r*comb(q+1,2),16)*M/1344)
        weights=weight_lists[f"{p},{h}"]
        assert all(len(w)==9 and max(w[3:])<=0 for w in weights)
        for pairs in range(min_pairs,max_pairs+1):
            cases+=1
            ratio=Fraction(16*pairs,120*p)
            upper_match=[1,p]+[floor(comb(16,i)*Fraction(p,16)*ratio**(i-1)) for i in range(2,17)]
            bounds=[min(M,cap(j,j+74-p)*upper_match[j]) if h<=j<=top_hit else 0 for j in range(17)]
            lower_triples=max(0,comb(p,3)-(comb(p,2)-pairs)*(p-2))
            right=[M,p*20160,pairs*1344,upper_match[3]*96,-lower_triples*96,0,0,0,0]
            extensions=[20160,1344,96,8]
            columns=[]
            for j in range(17):
                coefficients=[1,j,comb(j,2),comb(j,3),-comb(j,3)]
                for t,e in enumerate(extensions,1):
                    c=cap(t,t+74-p)
                    if c>100:
                        c=M
                    coefficients.append((e if j==t else 0)-c*comb(j,t))
                columns.append(coefficients)
            def gap(w):
                lhs=sum(a*b for a,b in zip(w,right))
                rhs=sum(m*max(0,sum(a*b for a,b in zip(w,col))) for m,col in zip(bounds,columns))
                return lhs-rhs
            best=max(map(gap,weights))
            assert best>0,(p,h,pairs,best)
            minimum_gap=best if minimum_gap is None else min(best,minimum_gap)
    assert len(profiles())==len(weight_lists)==16 and cases==4638
    return dict(strata=len(profiles()),cases=cases,strictly_separated=cases,
                distinct_vectors=len({tuple(w) for ws in weight_lists.values() for w in ws}),
                catalog_entries=sum(map(len,weight_lists.values())), minimum_best_gap=minimum_gap)


if __name__=='__main__':
    print(json.dumps(audit(),indent=2))
