"""Exhaustive bridge patterns and independent per-map rank checks."""
import json
from collections import Counter
from itertools import combinations, permutations, product
from rank17 import classify, erank, weighted_policy
from plane_counts import plane_optimum


def run():
    pivot=(1,2,3)
    shifts=[(0,0,0),pivot]+[tuple(0 if k==i else pivot[j] for k in range(3))
                             for i,j in permutations(range(3),2)]
    group=[tuple(x^(0,*triple)[x>>2] for x in range(16)) for triple in shifts]
    assert len(set(group))==8 and all(len(set(g))==16 for g in group)
    accepted=Counter()
    full_costs=Counter()
    tested=0
    for mask in range(64):
        G=group[:2]+[group[i+2] for i in range(6) if mask>>i&1]
        full_cost, policy=plane_optimum(G,range(4),range(4))
        full_costs[full_cost]+=1
        for r in range(5):
            hits=set(range(r))
            for b in range(12,18):
                out=classify(G,hits,b)
                assert out['accepted']==(full_cost+4-r<=b),(mask,r,b,out,full_cost)
                if out['accepted']:
                    assert out['minimum']==full_cost+4-r
                    second=set(out['second'])
                    assert all(erank(x for x in range(16) if x in hits or (x,g[x]) in second)==11 for g in G)
                tested+=1
        if full_cost<=17:accepted[len(G)]+=1
    # Verify the 3-coset simultaneous rank construction for every allowed count triple.
    templates=0
    for origin in range(4):
        for perm in permutations([1,2,3]):
            for ns in product(range(1,4),repeat=3):
                if sum(ns)<7:continue
                xs=list(range(4))
                for i,n in enumerate(ns):
                    first=(4*(i+1))^origin
                    sec=first^perm[i]
                    third=next(t for t in range(4*(i+1),4*(i+2)) if t not in (first,sec))
                    xs.extend([first,sec,third][:n])
                assert erank(xs)==11
                templates+=1
    # Cubes of shears: normalize v to 8 and let independent affine constraints
    # be coordinate bits on the quotient of dimension three.
    shear=[]
    for a in range(1,4):
        gs=[tuple(x ^ (8*((f & x).bit_count()%2)) for x in range(16)) for f in range(1<<a)]
        H=[x for x in range(16) if all(g[x]==x for g in gs)]
        r=erank(H)
        second=weighted_policy(gs,H)
        assert len(second)==22-r-r
        assert all(erank(x for x in range(16) if x in H or (x,g[x]) in second)==11 for g in gs)
        shear.append(dict(shear_rank=a,maps=1<<a,common_inputs=len(H),common_rank=r,terminal=len(second)))
    return dict(bridge_subfamilies=64,tests_across_r_and_budget=tested,
                accepted_with_all_four_known=dict(sorted(accepted.items())),
                exact_cost_histogram_full_K=dict(sorted(full_costs.items())),
                template_rank_checks=templates,common_output=shear)


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
