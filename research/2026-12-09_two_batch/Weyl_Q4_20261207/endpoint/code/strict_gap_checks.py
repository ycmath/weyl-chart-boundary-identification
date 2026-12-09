#!/usr/bin/env python3
"""Exact small-q arithmetic and the q=2 endpoint round count."""
import itertools
import json
import math

def graph_two_wires():
    graphs = [sum(1 << (4*x+y) for x,y in enumerate(g))
              for g in itertools.permutations(range(4))]
    best = 17
    witness = None
    optimum_designs = 0
    for mask in range(1 << 16):
        fibers = {}
        for graph in graphs:
            key = graph & mask
            fibers[key] = fibers.get(key,0) | graph
        cost = mask.bit_count() + max((union & ~mask).bit_count() for union in fibers.values())
        if cost < best:
            best = cost
            witness = mask
            optimum_designs = 0
        optimum_designs += cost == best
    assert best == 11
    return {'first_sets_tested':65536,'optimum':best,'first_witness':hex(witness),
            'number_of_optimal_first_sets':optimum_designs}

def small_q():
    rows=[]
    for q in range(3,10):
        n=1 << q
        gl=math.prod(n-(1<<i) for i in range(q))
        p=q*(n-1)+1
        upper=sum((q-i)*math.comb(p,i) for i in range(q))
        lower=(q-1)*gl
        assert lower > upper
        rows.append({'q':q,'deficit_lower':lower,'singleton_capacity_upper':upper})
    return rows

if __name__=='__main__':
    print(json.dumps({'q2':graph_two_wires(),'q3_through_9':small_q()},indent=2))
