"""Finite checks of a second 32-query design and dimension-dependent endpoints."""
import json
from collections import Counter
from itertools import permutations, combinations
from math import comb, prod
from frame_validation import as_map, span

def graph_mask(g):
    return sum(1 << (len(g)*x+y) for x,y in enumerate(g))

def q2():
    graphs=[graph_mask(p) for p in permutations(range(4))]
    optimum=16; witness=None
    for first in range(1<<16):
        if first.bit_count()>=optimum:continue
        groups={}
        for g in graphs:
            hit=g&first
            groups[hit]=groups.get(hit,0)|(g&~first)
        # All four signs independent; every surviving occupied address is compulsory.
        cost=first.bit_count()+max(union.bit_count() for union in groups.values())
        if cost<optimum:
            optimum=cost;witness=first
    assert optimum==11
    return dict(two_batch_optimum=optimum,first_mask=witness,all_masks_covered=65536)

def alternative():
    gs=[as_map(3,t,c) for c in permutations(range(1,8),3) if len(span(c))==8 for t in range(8)]
    F=sum(1<<(8*x+y) for x in (0,1,2,4) for y in range(6))
    sets={}
    for g in gs:
        gm=graph_mask(g)
        sets.setdefault(gm&F,[]).append(gm)
    hist=Counter(); total_signed=0
    phases=[x for x in range(256) if x.bit_count()%2==0]
    for key,maps in sets.items():
        assert len(maps) in (1,2)
        if len(maps)==1:
            g=maps[0]
            not_yet=g&~F
            second=not_yet^(not_yet&-not_yet)
        else:
            a,b=maps
            assert (a&b).bit_count()==4
            private_a=a&~b
            private_b=b&~a
            second=(a|b)&~F&~(private_a&-private_a)&~(private_b&-private_b)
        hist[24+second.bit_count()]+=len(maps)
        leaves=set()
        for g in maps:
            points=[i for i in range(64) if (1<<i)&g]
            assert ((F|second)&g).bit_count()==7
            for ph in phases:
                neg=sum(1<<i for i in points if ph>>(i//8)&1)
                leaves.add((key,neg&F,second&g,neg&second))
        assert len(leaves)==128*len(maps)
        total_signed+=len(leaves)
    assert max(hist)==32 and total_signed==172032
    return dict(first=24,second_max=8,total_signed=total_signed,
                graphs_per_total_cost=dict(sorted(hist.items())))

def general_gap():
    output=[]
    for q in range(2,13):
        n=1<<q;p=q*(n-1)+1;gl=prod(n-(1<<j) for j in range(q))
        lhs=(q-1)*gl
        rhs=sum((q-i)*comb(p,i) for i in range(q))
        output.append(dict(q=q,lower_side=lhs,upper_side=rhs,strict_gap_proved=lhs>rhs))
    assert [z['q'] for z in output if z['strict_gap_proved']]==list(range(3,10))
    return output

if __name__=='__main__':
    print(json.dumps(dict(q2=q2(),alternative_q3=alternative(),gap_counting_test=general_gap()),indent=2))
