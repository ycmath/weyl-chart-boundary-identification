"""Exact certificate for the fixed first46 obstruction; no optimization solver."""
from collections import Counter
from itertools import product,combinations
from math import comb
import json

def affine(images):
    out=[]
    for x in range(16):
        y=images[0]
        for k in range(4):
            if x>>k&1:y^=images[k+1]^images[0]
        out.append(y)
    return tuple(out)

def hamming_mass(m,n=384):
    remaining=n;mass=0;distribution=[]
    for weight in range(m+1):
        if weight<m-15:multiple=0
        elif weight<m-11:multiple=1
        elif weight<m-8:multiple=2
        else:multiple=n
        take=min(remaining,multiple*comb(m,weight))
        if take:distribution.append([weight,take])
        remaining-=take;mass+=weight*take
        if remaining==0:return mass,distribution
    return None,distribution

def run():
    first=[(x,y) for x in (0,1,2,4) for y in range(4,16) if (x,y) not in ((0,4),(1,4))]
    families=[]
    for u,v,w in product(range(5),range(5),range(4)):
        group=[affine((u,v,8,w,t)) for t in range(16)]
        group=[g for g in group if len(set(g))==16]
        if group:families.append(group)
    assert len(families)==48 and all(len(g)==8 for g in families)
    graphs=[g for family in families for g in family]
    assert len(graphs)==len(set(graphs))==384
    assert all({(x,y) for x,y in first if g[x]==y}=={(2,8)} for g in graphs)
    inside=[(x,y) for x in range(8) for y in range(16) if (x,y) not in first and any(g[x]==y for g in graphs)]
    outside=[(x,y) for x in range(8,16) for y in range(16) if any(g[x]==y for g in graphs)]
    masks=[sum(1<<i for i,f in enumerate(families) if f[0][x]==y) for x,y in inside]
    assert len(inside)==42 and len(outside)==120
    assert max(mask.bit_count() for mask in masks)==12
    assert max((p&q).bit_count() for p,q in combinations(masks,2))==4
    assert max(sum(g[x]==y for g in graphs) for x,y in outside)==40
    assert len({x for x,y in inside})==7
    assert len({x for x,y in inside+outside})==15
    low_cases={b:[a for a in range(26) if 36*a+43*b<=720 and 28*b>=156+9*a] for b in (6,7)}
    assert low_cases=={6:[0,1],7:[0,1,2,3,4]}
    for a in (0,1):assert 10*3*(48-12*a)>40*(25-a-6)
    assert 10*104>40*18
    for d in range(8,13):assert 10*(104-3*d)>17*max(24,min(40,48-d))
    assert 96+4<104
    assert 12*64>40*17
    assert min(384-9*40,384-8*40-12*2)>2
    masses={m:hamming_mass(m) for m in range(10,19)}
    assert [masses[m][0] for m in range(10,19)]==[744,992,969,967,1030,1014,1000,1016,1152]
    preliminary=[(a,b) for a in range(26) for b in range(26)
                 if a+b<=25 and b>=8 and 36*a+43*b<=720 and 28*b>=156+9*a]
    assert max(a+b for a,b in preliminary)==18
    surviving=[(a,b) for a,b in preliminary if a+b>=10 and 96*a+40*b>=masses[a+b][0]]
    assert surviving==[(6,11),(7,9),(7,10),(8,9),(8,10),(9,9)]
    assert masses[17]==(1016,[[2,136],[3,248]])
    assert 96*6+40*11==1016 and 17>15
    H=sorted({tuple(sorted(f[0][:8])) for f in families})
    assert len(H)==7
    group_receipts=[]
    for k,h in enumerate(H):
        ids=[i for i,f in enumerate(families) if tuple(sorted(f[0][:8]))==h]
        if len(ids)==24:continue
        assert len(ids)==4
        degrees=Counter(sum(mask>>i&1 for i in ids) for mask in masks)
        assert degrees=={0:25,1:8,2:8,4:1}
        group_receipts.append(dict(index=k,output_hyperplane=h,inside_degree_histogram=dict(sorted(degrees.items()))))
    assert len(group_receipts)==6
    selected=[2,4,6]
    assert set().union(*(set(H[i]) for i in selected))==set(range(16))
    assert max(sum(y not in H[i] for i in selected) for y in range(16))==2
    assert 3*6>2*8 # Independent m=8 exclusion using the same covering triple.
    final_rejections=[]
    for a,b in surviving:
        if (a,b)==(6,11):continue
        m=a+b;R=25-m
        if m==18:
            assert R==7
            reason='pair_final_minimum_eight';bound=None
        else:
            bound=(a+1)//2
            assert 14-bound>R
            reason='small_output_hyperplane_low_inside_hit'
        assert 3*7>2*b
        final_rejections.append(dict(inside=a,outside=b,middle=m,last_budget=R,
                                     low_inside_hit_at_most=bound,required_extension_hits=21,
                                     exterior_hit_capacity=2*b,reason=reason))
    return dict(status='passed',first=46,hard_first_response={'2':8},supports=384,restrictions=48,
                query_incidence_maxima={'inside':96,'outside':40},low_b_cases=low_cases,
                hamming_mass={str(m):dict(minimum=v[0],extremal_distribution=v[1]) for m,v in masses.items()},
                middle_cases_before_final_cut=surviving,
                eliminated_6_11='Equality needs all 136 weight-two words; 17 queries have only 15 useful input coordinates.',
                small_output_hyperplanes=group_receipts,
                covering_hyperplanes=[H[i] for i in selected],remaining_rejections=final_rejections,
                triple_lemma_scope='The candidate family is closed under the actual observations. Arbitrary sets of three supports are not covered by that lemma.',
                conclusion='No deterministic three-batch protocol using this first46 mask has worst-case total 71, including final joint support and phase recovery.',
                fixed_first46_upper='not established here',global_three_batch_interval=[71,72])
if __name__=='__main__':print(json.dumps(run(),indent=2))
